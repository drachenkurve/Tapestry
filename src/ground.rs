use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use crate::diagnostic::Diagnostic;
use crate::index::Index;
use crate::lexer::{INT, INT_NOTE};
use crate::load::Loaded;
use crate::model::{
    Assert, Change, Check, Checkpoint, Claim, Code, Ending, Fired, Links, Model, Op, Part, Pick,
    Places, Reason, Rule, Schema, Stage, State, ValueKind, Variable, bound, combine, run,
};
use crate::names::{Names, Space, SymbolKind, duplicate};
use crate::propagate::{Functions, propagate, prune};
use crate::syntax::{
    Arithmetic, Bounded, Brackets, ConstDeclaration, Entry, ExpressionKind, Fold,
    FunctionDeclaration, Item, ItemKind, Name, Operator, Parameter, Path, Piece, Reference,
    Rule as WrittenRule, Span, Statement, Tree, TypeName, VariableDeclaration, VariableKind,
    values_of,
};

mod compile;
mod declare;
mod find;
mod rules;
mod steps;
mod tasks;
mod types;

use find::*;
use steps::*;
use tasks::*;

// About how many bytes a step of an expression, and a rule instance or variable with its names and lists, take.
const STEP: usize = 32;
const INSTANCE: usize = 512;
// Stands for a value that is only known where a function is called, while the function is looked through on its own.
const UNKNOWN: u32 = u32::MAX;

// How many instances without a value an error names.
const MISSING_SHOWN: usize = 5;

// Grounded asserts plus the state conditions their `invariably` and `possibly` refer to.
#[derive(Default)]
struct Assertions {
    asserts: Vec<Assert>,
    invariably: Vec<Code>,
    possibly: Vec<Code>,
}

// What a name stands for where a value is expected.
#[derive(Clone)]
enum Found<'a> {
    // The enum, and the position of its constant.
    Constant(usize, usize),
    Variable(usize, ValueKind),
    Bool(bool),
    // A value worked out before the search, as the number it is: a bool as 0 or 1, an enum value as its position.
    Value(i64, ValueKind),
    // A const, or a function with its parameters bound to the arguments, and the type it gives.
    Definition(usize, Definition<'a>, Bindings<'a>, ValueKind),
    Written(usize, ValueKind, Bindings<'a>),

    Kept(u32, ValueKind),
    // A variable of a block by its position, worked out in the state: the first one, how many there are, and what the position is made of.
    Indexed(usize, usize, ValueKind, Bindings<'a>, Position),
    // The same for an entry of a const table, by its symbol.
    Tabled(usize, ValueKind, Bindings<'a>, Position),
    // A call of a function, by its symbol: its arguments with the names in scope where they are written, and the type it gives.
    Call(usize, &'a [usize], Bindings<'a>, ValueKind),
}

// The position in a block: each index, how many places one step of it moves, and how many constants it has.
type Position = Vec<(Chosen, i64, i64)>;

// What stands where a constant of an enum is wanted: one, or an expression that gives one in each state.
#[derive(Clone, Copy)]
enum Chosen {
    Constant(usize),
    Follows(usize),
}

// What a name with a value of its own stands for.
// The part of a table some indices that follow the state read, a value for each way they can be.
type Slice = Arc<[i64]>;

// The values of a const table: the ones written for constants, and the one for every other constant, if any is left.
struct Entries {
    written: HashMap<Vec<usize>, i64>,
    otherwise: Option<i64>,
}

// A function compiled once: its code, the types of its parameters, and whether it reads the state, itself or in a function it calls.
#[derive(Clone)]
struct Compiled {
    code: Arc<Code>,
    types: Vec<ValueKind>,
    reads: bool,
}

#[derive(Clone, Copy)]
enum Definition<'a> {
    Const(&'a ConstDeclaration),
    Function(&'a FunctionDeclaration),
}

impl<'a> Definition<'a> {
    fn of(item: &'a ItemKind) -> Option<Self> {
        match item {
            ItemKind::Const(declaration) => Some(Definition::Const(declaration)),
            ItemKind::Function(declaration) => Some(Definition::Function(declaration)),
            _ => None,
        }
    }

    fn name(self) -> &'a Name {
        match self {
            Definition::Const(declaration) => &declaration.name,
            Definition::Function(declaration) => &declaration.name,
        }
    }

    fn parameters(self) -> &'a [Parameter] {
        match self {
            Definition::Const(_) => &[],
            Definition::Function(declaration) => &declaration.parameters,
        }
    }

    fn type_name(self) -> &'a TypeName {
        match self {
            Definition::Const(declaration) => &declaration.type_name,
            Definition::Function(declaration) => &declaration.type_name,
        }
    }

    fn body(self) -> &'a Span {
        match self {
            Definition::Const(declaration) => &declaration.whole,
            Definition::Function(declaration) => &declaration.block,
        }
    }
}

impl Found<'_> {
    fn kind(&self) -> ValueKind {
        match self {
            Found::Constant(enumeration, _) => ValueKind::Enum(*enumeration),
            Found::Variable(_, kind) | Found::Written(_, kind, _) => *kind,
            Found::Bool(_) => ValueKind::Bool,
            Found::Value(_, kind) => *kind,
            Found::Definition(.., kind) => *kind,
            Found::Kept(_, kind)
            | Found::Indexed(_, _, kind, ..)
            | Found::Tabled(_, kind, ..)
            | Found::Call(.., kind) => *kind,
        }
    }
}

// What is left to do for one grounded expression, the next thing last. Every part inside another waits here, not in a call.
#[derive(Clone)]
enum Task<'a> {
    // Adds the steps of a condition; the flag says that `!` stands right in front.
    Condition(usize, Bindings<'a>, bool),
    // Adds the steps that add an int expression to the running number, or take it away if this is -1.
    Number(usize, Bindings<'a>, i64),
    // The same for a value of any type but bool.
    Value(usize, Bindings<'a>, i64),
    Emit(Op),
    // A number between these two is worked out on its own and added this many times.
    Begin,
    Join(i64),
    // Makes one number of the last two that were begun, or of the last three.
    // The flag says that a mistake with constants is certain, whatever the parameters are.
    Combine(Arithmetic, &'a Span, bool),
    // Keeps the number worked out since the last `Begin` in a place of the steps; where it may not fit in 64 bits, this is where it fails.
    Store(u32, &'a Span),
    Clamp(Bounded, &'a Span, bool),
    // The number between these two is compared with 0.
    Open,
    Close(Operator),
    // Goes to the place `Land` marks if the answer so far is this.
    SkipIf(bool, usize),
    // Goes there whatever the answer is.
    Skip(usize),
    Land(usize),
    // The steps that give true only if every one of these expressions is at its position.
    // The steps of a const or a function that gives this type.
    Body(Definition<'a>, Bindings<'a>, ValueKind),
    // What is left of a block of a function that gives this type and ends at this place; the flag says that the function ends with it.
    Block(&'a [usize], Bindings<'a>, ValueKind, usize, bool),
    // The end of a const's value in a function: it is only kept here if it can fail.
    Attempt,
    // Reads the running number as a position in this table.
    Table(Arc<[i64]>),
    // Calls a compiled function, with its values kept from this place on, this many.
    Call(Arc<Code>, u32, u32),
    // Gives back the kept places from this one on.
    Release(u32),
    // Reads a claim that can fail, which is reported where it is written.
    ClaimRead(u32, &'a Span),
    // Starts the steps of the condition of a claim, on top of those it is read in.
    ClaimOpen,
    // Ends them, and reads the claim in the steps below: what kind it is, and where it is written.
    ClaimClose(Shape, &'a Span),
    // The end of a const or a function, with whether it gives a bool and the constants it was called with.
    Leave(usize, bool, Option<Vec<usize>>),
}

// The same for the statements of one rule, checkpoint or ending.
enum Step<'a> {
    // What is left of a block, the names in scope, and how many of them are local consts.
    Block(&'a [usize], Bindings<'a>, usize),
    // The end of a `then`, whose `Change::Unless` is at this place.
    Else(usize, &'a [usize], Bindings<'a>, usize),
    Land(usize),
}

struct Constant {
    name: String,
    enumeration: usize,
    position: usize,
}

struct Enumeration {
    name: String,
    constants: Vec<usize>,
}

// One variable declaration; an indexed declaration owns a block of variables.
struct Declaration {
    base: usize,
    indices: Vec<usize>,
    kind: ValueKind,
}

// A const with a value for each constant: the enums of its indices, and the instances whose value is written on its own.
struct Table {
    indices: Vec<usize>,
    entries: HashMap<Vec<usize>, usize>,
}

struct SchemaEntry<'a> {
    stage: usize,
    written: &'a WrittenRule,
    types: Vec<usize>,
    // How often each grounded instance fired, for its `limit`.
    counters: HashMap<Vec<usize>, usize>,
    // Whether an optional rule instance was accepted or declined.
    decided: HashMap<Vec<usize>, usize>,
    // How often its instances fired together, for its `total`.
    total: Option<usize>,
    // The grounded rule of each instance.
    instances: HashMap<Vec<usize>, usize>,
}

// Everything declared is found by its symbol.
// What names with arguments were found to stand for, by the name and the bindings, with the bindings kept alive.
type Remembered<'a> = HashMap<(usize, usize), (Bindings<'a>, Option<Found<'a>>)>;

struct Grounder<'a> {
    tree: &'a Tree,
    names: &'a Names,
    index: &'a Index,
    // Each function compiled, by its symbol, and whether each code of one reads the state, by its address.
    functions: HashMap<usize, Compiled>,
    function_reads: HashMap<usize, bool>,
    // How many steps calling each compiled function runs at most, by its code.
    function_costs: HashMap<usize, usize>,
    // The consts and functions whose turn to be compiled came already.
    visited: HashSet<usize>,
    // While variables are declared, a function that names one not declared yet is left for later.
    declaring: bool,
    enumerations: Vec<Enumeration>,
    enumeration_index: HashMap<usize, usize>,
    constants: Vec<Constant>,
    constant_index: HashMap<usize, usize>,
    declarations: HashMap<usize, Declaration>,
    definitions: HashMap<usize, Definition<'a>>,
    tables: HashMap<usize, Table>,
    // Those without parameters that came out as one constant, a bool as 0 or 1.
    constant_values: HashMap<(usize, Vec<usize>), i64>,
    variables: Vec<Variable>,
    // The largest absolute value of each local const in scope.
    locals: Vec<u128>,
    // The largest number each compiled function can give, by its code, or None if working it out can fail.
    function_bounds: HashMap<usize, Option<u128>>,
    // The values written in each const table, by its symbol, worked out once before anything reads one; None if one cannot be worked out.
    entries: HashMap<usize, Option<Entries>>,
    // The part of a table read by the indices that follow the state, by the table and the constants of the other indices.
    slices: HashMap<(usize, Vec<Option<usize>>), Option<Slice>>,
    // The largest absolute value in each such part, by its address.
    slice_bounds: HashMap<usize, u128>,
    // While a function is compiled, the largest absolute value each of its parameters can have.
    parameter_bounds: Vec<u128>,
    stages: Vec<Stage>,
    stage_index: HashMap<usize, usize>,
    schemas: Vec<SchemaEntry<'a>>,
    schema_index: HashMap<usize, usize>,
    // While every const is looked through once on its own, the consts it uses are not.
    checking: bool,
    // The expression whose value has to be known before the search: no variable can be read in it.
    fixed: Option<Span>,
    errors: Vec<Diagnostic>,
    // The declaration being grounded, about how many bytes the story takes so far, and how many it may take.
    // Every parameter and index multiplies them, so a few words could ask for more than there is.
    at: Span,
    bytes: usize,
    room: usize,
    stop: &'a AtomicBool,
    // The place of each ending, by its symbol, and the claims inside conditions in asserts.
    ending_index: HashMap<usize, usize>,
    claims: Interned<Claim>,
    // The conditions that `inevitably` names, each once.
    nested: Interned<Code>,
    picks: Vec<Pick>,
    // Set once there is no more room; from then on nothing more is grounded, and this is the one error reported.
    too_large: Option<Diagnostic>,
    // While one expression is compiled, what each name with arguments was found to stand for, by the name and the bindings.
    // The bindings are kept with it, so that no other bindings can take their address meanwhile.
    found: Option<Remembered<'a>>,
    // Arguments whose insides are still to be checked, and whether that is going on.
    unchecked: Vec<(usize, ValueKind, Bindings<'a>)>,
    checking_arguments: bool,
    // Whether the arguments of each call were of the right types, by where the call is written.
    checked_calls: HashMap<usize, bool>,
    // Whether each variable can only be 0 or 1, made again when variables are added.
    binary: Rc<Vec<bool>>,
    // The places that the values of functions take in the steps of the outermost compile.
    kept: u32,
}

// None for a file without `start`: its names and types are checked, but there is no story to search.
// `room` is about how many bytes the story may take.
// Once `stop` is set the rest is skipped, and what comes back means nothing.
pub fn ground(
    loaded: &Loaded,
    index: &Index,
    room: usize,
    stop: &AtomicBool,
) -> Result<Option<Model>, Vec<Diagnostic>> {
    // A rule or function with parameters is grounded once per instance, so one mistake can be found many times.
    build(loaded, index, room, stop).map_err(|mut errors| {
        let mut seen = HashSet::new();
        errors.retain(|e| seen.insert((e.message.clone(), e.span.clone())));
        errors
    })
}

fn build(
    loaded: &Loaded,
    index: &Index,
    room: usize,
    stop: &AtomicBool,
) -> Result<Option<Model>, Vec<Diagnostic>> {
    let names = &index.names;
    let mut g = Grounder {
        tree: &loaded.tree,
        names,
        index,
        functions: HashMap::new(),
        function_reads: HashMap::new(),
        function_costs: HashMap::new(),
        visited: HashSet::new(),
        declaring: true,
        enumerations: Vec::new(),
        enumeration_index: HashMap::new(),
        constants: Vec::new(),
        constant_index: HashMap::new(),
        declarations: HashMap::new(),
        definitions: HashMap::new(),
        tables: HashMap::new(),
        constant_values: HashMap::new(),
        variables: Vec::new(),
        locals: Vec::new(),
        function_bounds: HashMap::new(),
        entries: HashMap::new(),
        slices: HashMap::new(),
        slice_bounds: HashMap::new(),
        parameter_bounds: Vec::new(),
        stages: Vec::new(),
        stage_index: HashMap::new(),
        schemas: Vec::new(),
        schema_index: HashMap::new(),
        checking: false,
        fixed: None,
        errors: names.errors.clone(),
        at: 0..0,
        bytes: 0,
        room,
        stop,
        ending_index: HashMap::new(),
        claims: Interned::default(),
        nested: Interned::default(),
        picks: Vec::new(),
        too_large: None,
        found: None,
        unchecked: Vec::new(),
        checking_arguments: false,
        checked_calls: HashMap::new(),
        binary: Rc::default(),
        kept: 0,
    };

    for item in loaded.items() {
        if let ItemKind::Enum(name, constants) = &item.kind {
            g.declare_enum(name, constants);
        }
    }

    for item in loaded.items() {
        if let Some(definition) = Definition::of(&item.kind)
            && let Some(symbol) = names.declared(definition.name())
        {
            g.definitions.insert(symbol, definition);
        }
    }

    for item in loaded.items() {
        if let ItemKind::Const(declaration) = &item.kind
            && !declaration.indices.is_empty()
        {
            g.declare_table(declaration);
        }
    }

    g.drop_circles(loaded, index);
    // The stages come first: the value of a variable can call a function that compares the stage.
    for item in loaded.items() {
        if let ItemKind::Stage(name, _) = &item.kind
            && let Some(symbol) = names.declared(name)
        {
            g.stage_index.insert(symbol, g.stages.len());
            g.stages.push(Stage {
                name: names.label(symbol),
                span: name.span.clone(),
                rules: Vec::new(),
                fallback: Vec::new(),
            });
        }
    }

    for item in loaded.items() {
        if let ItemKind::Variable(declaration) = &item.kind {
            g.declare_variable(declaration);
        }
    }

    // Every function the rest can call, callees first.
    g.declaring = false;
    let definitions: Vec<usize> = loaded
        .items()
        .filter_map(|item| Definition::of(&item.kind))
        .filter_map(|definition| names.declared(definition.name()))
        .collect();
    g.compile_definitions(definitions);

    let mut start = None;
    for (module, item) in loaded
        .modules
        .iter()
        .enumerate()
        .flat_map(|(i, module)| module.items.iter().map(move |item| (i, item)))
    {
        if let ItemKind::Start(path) = &item.kind {
            if module != 0 {
                g.errors.push(
                    Diagnostic::error(
                        "`start` is only allowed in the file that is checked",
                        path.span(),
                        "in a used file",
                    )
                    .note("move it to the file that uses this one"),
                );
            } else if start.is_some() {
                g.errors.push(Diagnostic::error(
                    "`start` is declared twice",
                    path.span(),
                    "second `start`",
                ));
            } else {
                start = Some(g.stage(path));
            }
        }
    }

    let schemas = g.declare_schemas(loaded);
    g.check_definitions(loaded);
    let rules = g.ground_rules();
    let endings = g.endings(loaded);
    let mut assertions = Assertions::default();
    for item in loaded.items() {
        if let ItemKind::Assert(name, claim) = &item.kind
            && let Some(symbol) = names.declared(name)
        {
            g.at = name.span.clone();
            let checks = g.checks(*claim, &mut assertions);
            assertions.asserts.push(Assert {
                name: names.label(symbol),
                span: name.span.clone(),
                checks,
            });
        }
    }

    let mut checkpoint_changes = Vec::new();
    for item in loaded.items() {
        if let ItemKind::Checkpoint(name, statements) = &item.kind
            && let Some(symbol) = names.declared(name)
        {
            g.at = name.span.clone();
            let label = names.label(symbol);
            if label == "start" {
                g.errors.push(duplicate("checkpoint", name));
            }

            let changes = g.statements(statements, &Bindings::default(), false);
            checkpoint_changes.push((label, changes));
        }
    }

    // Whatever is missing because of it would only show up as more errors.
    if let Some(error) = g.too_large {
        return Err(vec![error]);
    }

    if !g.errors.is_empty() {
        return Err(g.errors);
    }

    let Some(Some(start)) = start else {
        return Ok(None);
    };

    let mut state: State = vec![start as i64];
    state.extend(g.variables.iter().map(|v| v.initial));
    let enums = g
        .enumerations
        .iter()
        .map(|e| {
            e.constants
                .iter()
                .map(|&c| g.constants[c].name.clone())
                .collect()
        })
        .collect();
    let mut model = Model {
        enums,
        variables: g.variables,
        stages: g.stages,
        schemas,
        rules,
        endings,
        asserts: assertions.asserts,
        invariably: assertions.invariably,
        possibly: assertions.possibly,
        claims: g.claims.items,
        nested: g.nested.items,
        picks: g.picks,
        checkpoints: vec![Checkpoint {
            name: "start".to_string(),
            state: state.clone(),
            printed: Vec::new(),
        }],
    };

    // A checkpoint starts from the `start` state and applies its effects once.
    let mut errors = Vec::new();
    for (name, changes) in checkpoint_changes {
        let mut next = state.clone();
        match model.apply_into(&changes, &mut next, &mut |_, _, _| Ok(())) {
            Ok(()) => model.checkpoints.push(Checkpoint {
                name,
                state: next,
                printed: model.printed(&changes, &state),
            }),
            Err(fault) => errors.push(fault.diagnostic(Some(&model))),
        }
    }

    if !errors.is_empty() {
        return Err(errors);
    }

    Ok(Some(model))
}

// Where an item is in a list of different ones, after putting it there if it is new.
// A list in the order things are added, each once, with the place of each found by hashing.
struct Interned<T> {
    items: Vec<T>,
    places: HashMap<T, usize>,
}

impl<T> Default for Interned<T> {
    fn default() -> Self {
        Interned {
            items: Vec::new(),
            places: HashMap::new(),
        }
    }
}

impl<T: Clone + Eq + std::hash::Hash> Interned<T> {
    fn place(&mut self, item: T) -> usize {
        if let Some(&place) = self.places.get(&item) {
            return place;
        }

        self.places.insert(item.clone(), self.items.len());
        self.items.push(item);
        self.items.len() - 1
    }
}
