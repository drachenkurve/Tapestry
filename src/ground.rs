use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use crate::diagnostic::Diagnostic;
use crate::index::Index;
use crate::lexer::{INT, INT_NOTE};
use crate::load::Loaded;
use crate::model::{Assert, Change, Check, Checkpoint, Code, Ending, Fired, Links, Pick, Claim, Model, Op, Part, Places, Reason, Rule, Schema, Stage, State, ValueKind, Variable, bound, combine, run};
use crate::names::{Names, Space, SymbolKind, duplicate};
use crate::propagate::{Functions, propagate, prune};
use crate::syntax::{
    Arithmetic, Bounded, Brackets, ConstDeclaration, Entry, ExpressionKind, Fold, FunctionDeclaration, Item, ItemKind, Name, Operator, Parameter, Path, Piece, Reference, Rule as WrittenRule, Span,
    Statement, Tree, TypeName, VariableDeclaration, VariableKind, values_of,
};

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

// Parameters and local consts, shared by every part inside them.
// The innermost is the first, and each shares the ones around it, so an instance costs one entry however many there are.
#[derive(Clone, Default)]
struct Bindings<'a>(Option<Rc<Binding<'a>>>);

struct Binding<'a> {
    name: &'a str,
    bound: Bound<'a>,
    around: Bindings<'a>,
    // How many bindings the chain has, this one included.
    depth: u32,
    // Whether this binding or one around it is a const written in where it is read.
    written: bool,
    // At every `INDEXED`th binding, every name of the chain up to here and what it stands for.
    index: Option<Rc<Trie<'a>>>,
}

// A binding is found by walking at most this many bindings, then the index of the last one.
const INDEXED: u32 = 32;
// The levels of an index, each choosing one of 16 by four bits of the hash of a name.
const TRIE_LEVELS: u32 = 4;

// A map from names to what they stand for, of which adding a name copies only the nodes on its path.
#[derive(Clone, Default)]
struct Trie<'a> {
    below: [Option<Rc<Trie<'a>>>; 16],
    // At the last level: the names whose hashes lead here.
    names: Vec<(&'a str, Bound<'a>)>,
}

impl<'a> Trie<'a> {
    fn hash(name: &str) -> u64 {
        use std::hash::Hasher;
        let mut hasher = crate::store::FxHasher::default();
        hasher.write(name.as_bytes());
        hasher.finish()
    }

    fn slot(hash: u64, level: u32) -> usize {
        ((hash >> (60 - 4 * level)) & 15) as usize
    }

    // A new root with the name standing for this, over what `root` holds.
    fn with(root: Option<&Rc<Trie<'a>>>, name: &'a str, bound: Bound<'a>) -> Rc<Trie<'a>> {
        let hash = Self::hash(name);
        let mut path: Vec<Trie<'a>> = Vec::with_capacity(TRIE_LEVELS as usize);
        let mut at = root.cloned();
        for level in 0..TRIE_LEVELS {
            let node = at.as_deref().cloned().unwrap_or_default();
            at = node.below[Self::slot(hash, level)].clone();
            path.push(node);
        }

        let mut last = at.as_deref().cloned().unwrap_or_default();
        match last.names.iter_mut().find(|(known, _)| *known == name) {
            Some((_, known)) => *known = bound,
            None => last.names.push((name, bound)),
        }

        let mut built = Rc::new(last);
        for level in (0..TRIE_LEVELS).rev() {
            let mut node = path.pop().unwrap_or_default();
            node.below[Self::slot(hash, level)] = Some(built);
            built = Rc::new(node);
        }

        built
    }

    fn get(&self, name: &str) -> Option<&Bound<'a>> {
        let hash = Self::hash(name);
        let mut at = self;
        for level in 0..TRIE_LEVELS {
            at = at.below[Self::slot(hash, level)].as_deref()?;
        }

        at.names.iter().find(|(known, _)| *known == name).map(|(_, bound)| bound)
    }
}

// What a parameter or a local const stands for.
#[derive(Clone)]
enum Bound<'a> {
    Constant(usize),
    // The value of a const in a function, with the names in scope where it is written.
    Written(usize, ValueKind, Bindings<'a>),
    // A parameter of a function, in its place among the values the function gets.
    Parameter(u32, ValueKind),
    // A place after the variables, and whether statements may change it.
    Local(usize, ValueKind, bool),
    // A value of a function in a place of the steps, and whether statements may change it.
    Kept(u32, ValueKind, bool),
}

impl<'a> Bindings<'a> {
    fn new(parameters: &'a [Parameter], bounds: impl IntoIterator<Item = Bound<'a>>) -> Self {
        parameters.iter().zip(bounds).fold(Bindings::default(), |around, (parameter, bound)| around.with(&parameter.name.text, bound))
    }

    fn constants(parameters: &'a [Parameter], constants: &[usize]) -> Self {
        Bindings::new(parameters, constants.iter().map(|&constant| Bound::Constant(constant)))
    }

    fn with(self, name: &'a str, bound: Bound<'a>) -> Self {
        let depth = self.0.as_ref().map_or(0, |binding| binding.depth) + 1;
        let written = matches!(bound, Bound::Written(..)) || self.written();
        // The index of the nearest binding below that has one, with the names since then added, this one last.
        let index = depth.is_multiple_of(INDEXED).then(|| {
            let mut since = vec![(name, bound.clone())];
            let mut root = None;
            for binding in self.iter() {
                if let Some(index) = &binding.index {
                    root = Some(index.clone());
                    break;
                }

                since.push((binding.name, binding.bound.clone()));
            }

            since.into_iter().rev().fold(root, |root, (name, bound)| Some(Trie::with(root.as_ref(), name, bound))).unwrap_or_default()
        });
        Bindings(Some(Rc::new(Binding { name, bound, around: self, depth, written, index })))
    }

    fn written(&self) -> bool {
        self.0.as_ref().is_some_and(|binding| binding.written)
    }

    fn iter(&self) -> impl Iterator<Item = &Binding<'a>> {
        std::iter::successors(self.0.as_deref(), |binding| binding.around.0.as_deref())
    }

    fn get(&self, name: &str) -> Option<&Bound<'a>> {
        for binding in self.iter() {
            if binding.name == name {
                return Some(&binding.bound);
            }

            if let Some(index) = &binding.index {
                return index.get(name);
            }
        }

        None
    }
}

// One after another: dropping each inside the one before would overflow the stack in a deep story.
impl Drop for Bindings<'_> {
    fn drop(&mut self) {
        let (mut next, mut more) = (self.0.take(), Vec::new());
        while let Some(binding) = next.take().or_else(|| more.pop()) {
            if let Some(mut binding) = Rc::into_inner(binding) {
                next = binding.around.0.take();
                if let Bound::Written(.., inside) = &mut binding.bound {
                    more.extend(inside.0.take());
                }
            }
        }
    }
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
            Found::Kept(_, kind) | Found::Indexed(_, _, kind, ..) | Found::Tabled(_, kind, ..) | Found::Call(.., kind) => *kind,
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
pub fn ground(loaded: &Loaded, index: &Index, room: usize, stop: &AtomicBool) -> Result<Option<Model>, Vec<Diagnostic>> {
    // A rule or function with parameters is grounded once per instance, so one mistake can be found many times.
    build(loaded, index, room, stop).map_err(|mut errors| {
        let mut seen = HashSet::new();
        errors.retain(|e| seen.insert((e.message.clone(), e.span.clone())));
        errors
    })
}

fn build(loaded: &Loaded, index: &Index, room: usize, stop: &AtomicBool) -> Result<Option<Model>, Vec<Diagnostic>> {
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
            g.stages.push(Stage { name: names.label(symbol), span: name.span.clone(), rules: Vec::new(), fallback: Vec::new() });
        }
    }

    for item in loaded.items() {
        if let ItemKind::Variable(declaration) = &item.kind {
            g.declare_variable(declaration);
        }
    }

    // Every function the rest can call, callees first.
    g.declaring = false;
    let definitions: Vec<usize> = loaded.items().filter_map(|item| Definition::of(&item.kind)).filter_map(|definition| names.declared(definition.name())).collect();
    g.compile_definitions(definitions);

    let mut start = None;
    for (module, item) in loaded.modules.iter().enumerate().flat_map(|(i, module)| module.items.iter().map(move |item| (i, item))) {
        if let ItemKind::Start(path) = &item.kind {
            if module != 0 {
                g.errors.push(Diagnostic::error("`start` is only allowed in the file that is checked", path.span(), "in a used file").note("move it to the file that uses this one"));
            } else if start.is_some() {
                g.errors.push(Diagnostic::error("`start` is declared twice", path.span(), "second `start`"));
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
            assertions.asserts.push(Assert { name: names.label(symbol), span: name.span.clone(), checks });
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
    let enums = g.enumerations.iter().map(|e| e.constants.iter().map(|&c| g.constants[c].name.clone()).collect()).collect();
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
        checkpoints: vec![Checkpoint { name: "start".to_string(), state: state.clone(), printed: Vec::new() }],
    };

    // A checkpoint starts from the `start` state and applies its effects once.
    let mut errors = Vec::new();
    for (name, changes) in checkpoint_changes {
        let mut next = state.clone();
        match model.apply_into(&changes, &mut next, &mut |_, _, _| Ok(())) {
            Ok(()) => model.checkpoints.push(Checkpoint { name, state: next, printed: model.printed(&changes, &state) }),
            Err(fault) => errors.push(fault.diagnostic(Some(&model))),
        }
    }

    if !errors.is_empty() {
        return Err(errors);
    }

    Ok(Some(model))
}

impl<'a> Grounder<'a> {
    // Asks for room before it is used; false when the story is too large.
    fn grow(&mut self, bytes: usize) -> bool {
        self.bytes = self.bytes.saturating_add(bytes);
        if self.stop.load(Ordering::Relaxed) {
            self.room = 0;
        }

        if self.bytes > self.room && self.too_large.is_none() {
            let label = format!("would take more than {} MB", self.room >> 20);
            let error = Diagnostic::error("the story is too large", self.at.clone(), label);
            self.too_large = Some(error.note("every parameter, index and fold multiplies the instances; use fewer, or smaller enums"));
        }

        self.too_large.is_none()
    }

    // What a lookup found; a mistake in it is reported.
    fn known<T>(&mut self, found: Result<T, Diagnostic>) -> Option<T> {
        found.map_err(|error| self.errors.push(error)).ok()
    }

    fn declare_enum(&mut self, name: &Name, constants: &[Name]) {
        let Some(symbol) = self.names.declared(name) else {
            return;
        };

        let enumeration = self.enumerations.len();
        let mut members = Vec::new();
        for constant in constants {
            if let Some(symbol) = self.names.declared(constant) {
                self.constant_index.insert(symbol, self.constants.len());
            }

            // A duplicate still belongs to its enum, so that no enum is ever empty.
            members.push(self.constants.len());
            self.constants.push(Constant { name: constant.text.clone(), enumeration, position: members.len() - 1 });
        }

        self.enumeration_index.insert(symbol, enumeration);
        self.enumerations.push(Enumeration { name: name.text.clone(), constants: members });
    }

    // Reports each const or function that needs its own value, and forgets it, so that nothing goes around in a circle.
    fn drop_circles(&mut self, loaded: &'a Loaded, index: &Index) {
        let uses = |definition: Definition<'a>| index.within(definition.body()).iter().filter(|o| self.definitions.contains_key(&o.symbol));
        // Whether each one met so far is still on the way from the first one.
        let mut open: HashMap<usize, bool> = HashMap::new();
        let mut circles = Vec::new();
        for item in loaded.items() {
            let Some(definition) = Definition::of(&item.kind) else {
                continue;
            };

            let Some(first) = self.names.declared(definition.name()).filter(|first| !open.contains_key(first)) else {
                continue;
            };

            open.insert(first, true);
            let mut way = vec![(first, uses(definition))];
            while let Some((symbol, left)) = way.last_mut() {
                let Some(next) = left.next() else {
                    open.insert(*symbol, false);
                    way.pop();
                    continue;
                };

                match open.get(&next.symbol) {
                    Some(true) => circles.push((next.symbol, next.span.clone())),
                    Some(false) => {}
                    None => {
                        open.insert(next.symbol, true);
                        way.push((next.symbol, uses(self.definitions[&next.symbol])));
                    }
                }
            }
        }

        for (symbol, span) in circles {
            if let Some(definition) = self.definitions.remove(&symbol) {
                let what = if let Definition::Const(_) = definition { "const" } else { "function" };
                self.errors.push(Diagnostic::error(format!("{what} `{}` refers to itself", definition.name().text), span, "recursive use"));
            }
        }
    }

    fn declare_variable(&mut self, declaration: &'a VariableDeclaration) {
        let name = &declaration.name;
        self.at = name.span.clone();
        let Some(symbol) = self.names.declared(name) else {
            return;
        };

        let indices: Vec<usize> = declaration.indices.iter().filter_map(|t| self.enumeration_of(t)).collect();
        // A wrong range or start value is reported, but the variable is still declared so its uses are not reported as unknown.
        let (kind, min, max, clamp) = match &declaration.kind {
            VariableKind::Bool => (ValueKind::Bool, 0, 1, false),
            VariableKind::Int { min, max, clamp } => {
                let bounds = [min, max].map(|&bound| self.constant(bound, ValueKind::Int));
                if let [Some(min), Some(max)] = bounds
                    && min > max
                {
                    self.errors.push(Diagnostic::error(format!("range of `{}` is empty", name.text), name.span.clone(), "min is above max"));
                }

                (ValueKind::Int, bounds[0].unwrap_or(INT.start().to_owned()), bounds[1].unwrap_or(INT.end().to_owned()), *clamp)
            }
            VariableKind::Enum(type_name) => {
                let Some(enumeration) = self.enumeration_of(type_name) else {
                    return;
                };

                (ValueKind::Enum(enumeration), 0, self.enumerations[enumeration].constants.len() as i64 - 1, false)
            }
        };

        let start = |g: &mut Self, value: usize| {
            let initial = g.constant(value, kind).unwrap_or(min);
            if (initial < min || initial > max) && min <= max {
                let span = g.tree.expressions[value].span.clone();
                g.errors.push(Diagnostic::error(format!("start value of `{}` is outside [{min}, {max}]", name.text), span, "out of range"));
            }

            initial
        };
        let initial = if declaration.entries.is_empty() { start(self, declaration.initial) } else { min };
        // An index of an unknown enum was reported, and its entries mean nothing.
        let written = if indices.len() == declaration.indices.len() { self.entries(&declaration.entries, &indices, name) } else { HashMap::new() };
        let own: HashMap<Vec<usize>, i64> = written.into_iter().map(|(constants, value)| (constants, start(self, value))).collect();
        self.declarations.insert(symbol, Declaration { base: self.variables.len(), indices: indices.clone(), kind });
        let label = self.names.label(symbol);
        for arguments in self.combinations(&indices) {
            let instance = self.instance_name(&label, &arguments, "[]");
            let initial = own.get(&arguments).copied().unwrap_or(initial);
            self.variables.push(Variable { name: instance, kind, hidden: false, min, max, initial, clamp, declaration: name.span.clone() });
        }
    }

    // The entries of a const with an index, by the constants they name.
    fn declare_table(&mut self, declaration: &'a ConstDeclaration) {
        let name = &declaration.name;
        self.at = name.span.clone();
        let Some(symbol) = self.names.declared(name) else {
            return;
        };

        let indices: Vec<usize> = declaration.indices.iter().filter_map(|path| self.enumeration_of(path)).collect();
        if indices.len() == declaration.indices.len() {
            let entries = self.entries(&declaration.entries, &indices, name);
            self.tables.insert(symbol, Table { indices, entries });
        }
    }

    // The constants each entry names, with its value; a mistake in an entry is reported and the entry left out.
    // Entries have to name every instance.
    fn entries(&mut self, written: &[Entry], indices: &[usize], name: &Name) -> HashMap<Vec<usize>, usize> {
        let (mistakes, declared) = (self.errors.len(), name);
        let name = &declared.text;
        let mut entries = HashMap::new();
        for entry in written {
            if entry.indices.len() != indices.len() {
                let message = format!("an entry of `{name}` takes {} constant(s), got {}", indices.len(), entry.indices.len());
                self.errors.push(Diagnostic::error(message, entry.span.clone(), "wrong number of constants"));
                continue;
            }

            let constants: Option<Vec<usize>> = entry.indices.iter().zip(indices).map(|(path, &enumeration)| self.constant_of(path, enumeration)).collect();
            if let Some(constants) = constants
                && entries.insert(constants, entry.value).is_some()
            {
                self.errors.push(Diagnostic::error(format!("an entry of `{name}` is given twice"), entry.span.clone(), "second entry"));
            }
        }

        let all = indices.iter().fold(1usize, |all, &e| all.saturating_mul(self.enumerations[e].constants.len()));
        if !written.is_empty() && self.errors.len() == mistakes && entries.len() < all {
            let missing: Vec<Vec<usize>> = self.combinations(indices).into_iter().filter(|constants| !entries.contains_key(constants)).collect();
            let mut shown: Vec<String> = missing.iter().take(MISSING_SHOWN).map(|constants| format!("`{}`", self.instance_name("", constants, "[]"))).collect();
            if missing.len() > MISSING_SHOWN {
                shown.push(format!("{} more", missing.len() - MISSING_SHOWN));
            }

            let message = format!("`{name}` has no value for {}", shown.join(", "));
            self.errors.push(Diagnostic::error(message, declared.span.clone(), "not every constant has a value").note("`{ }` gives each constant a value; one value for all of them is written without it, as in `= 0`"));
        }

        entries
    }

    // The constant of this enum that a path names.
    fn constant_of(&mut self, path: &Path, enumeration: usize) -> Option<usize> {
        let symbol = self.known(self.names.find(path, &[Space::Constant], "constant"))?;
        let constant = *self.constant_index.get(&symbol)?;
        if self.constants[constant].enumeration != enumeration {
            self.errors.push(self.not_a(&path.name.text, &path.name.span, enumeration));
            return None;
        }

        Some(constant)
    }

    fn enumeration_of(&mut self, path: &Path) -> Option<usize> {
        let symbol = self.known(self.names.find(path, &[Space::Type], "enum"))?;
        self.enumeration_index.get(&symbol).copied()
    }

    // The type of each parameter; None in all if one of them names no enum.
    fn parameter_types(&mut self, parameters: &[Parameter]) -> Option<Vec<ValueKind>> {
        for (i, parameter) in parameters.iter().enumerate() {
            if parameters[..i].iter().any(|p| p.name.text == parameter.name.text) {
                self.errors.push(duplicate("parameter", &parameter.name));
            }
        }

        let types: Vec<Option<ValueKind>> = parameters.iter().map(|parameter| self.result_kind(&parameter.type_name)).collect();
        types.into_iter().collect()
    }

    // The same where each value makes an instance of its own, so only an enum can stand there.
    fn enum_types(&mut self, parameters: &[Parameter]) -> Option<Vec<usize>> {
        let types = self.parameter_types(parameters)?;
        let enumerations: Vec<Option<usize>> = types.iter().map(|kind| if let ValueKind::Enum(enumeration) = kind { Some(*enumeration) } else { None }).collect();
        for (parameter, _) in parameters.iter().zip(&enumerations).filter(|(_, enumeration)| enumeration.is_none()) {
            self.errors.push(Diagnostic::error("only a function takes a `bool` or an `int` parameter", parameter.name.span.clone(), "here").note("name an enum: there is one instance for each of its constants"));
        }

        enumerations.into_iter().collect()
    }

    fn stage(&mut self, path: &Path) -> Option<usize> {
        let symbol = self.known(self.names.find(path, &[Space::Stage], "stage"))?;
        self.stage_index.get(&symbol).copied()
    }

    // Every combination of constants for the given enums, first enum slowest; none when that is too many.
    // Each one costs an instance and its own arguments, and they are counted out one by one, like the digits of a number.
    fn combinations(&mut self, enumerations: &[usize]) -> Vec<Vec<usize>> {
        let sizes: Vec<usize> = enumerations.iter().map(|&e| self.enumerations[e].constants.len()).collect();
        let count = sizes.iter().fold(1usize, |n, &size| n.saturating_mul(size));
        let each = INSTANCE.saturating_add(enumerations.len().saturating_mul(std::mem::size_of::<usize>()));
        if !self.grow(count.saturating_mul(each)) {
            return Vec::new();
        }

        let mut out = Vec::with_capacity(count);
        let mut digits = vec![0; enumerations.len()];
        for _ in 0..count {
            out.push(digits.iter().zip(enumerations).map(|(&digit, &e)| self.enumerations[e].constants[digit]).collect());
            for (digit, &size) in digits.iter_mut().zip(&sizes).rev() {
                *digit += 1;
                if *digit < size {
                    break;
                }

                *digit = 0;
            }
        }

        out
    }

    // `호감[도그미트]` for a variable, `다툼(도그미트)` for a rule, as each is written.
    fn instance_name(&self, name: &str, arguments: &[usize], brackets: &str) -> String {
        if arguments.is_empty() {
            return name.to_string();
        }

        let arguments: Vec<&str> = arguments.iter().map(|&c| self.constants[c].name.as_str()).collect();
        let (open, close) = brackets.split_at(1);
        format!("{name}{open}{}{close}", arguments.join(", "))
    }

    // "a bool", "an int" or "a `동료`".
    fn describe(&self, kind: ValueKind) -> String {
        match kind {
            ValueKind::Bool => "a bool".to_string(),
            ValueKind::Int => "an int".to_string(),
            ValueKind::Enum(enumeration) => format!("a `{}`", self.enumerations[enumeration].name),
            ValueKind::Stage => "a stage".to_string(),
        }
    }

    fn not_a(&self, name: &str, span: &Span, enumeration: usize) -> Diagnostic {
        Diagnostic::error(format!("`{name}` is not a `{}`", self.enumerations[enumeration].name), span.clone(), "wrong type")
    }

    // The name an expression is made of, if it is nothing else.
    fn name_of(&self, expression: usize) -> Option<&'a Reference> {
        let tree = self.tree;
        if let ExpressionKind::Name(reference) = &tree.expressions[expression].kind { Some(reference) } else { None }
    }

    fn count_arguments(&mut self, reference: &Reference, wanted: usize) -> bool {
        let got = reference.arguments.len();
        if got != wanted {
            self.errors.push(Diagnostic::error(format!("`{}` takes {wanted} argument(s), got {got}", reference.path.name.text), reference.span.clone(), "wrong number of arguments"));
        }

        got == wanted
    }

    // What the arguments stand for, checked against the expected enums.
    fn arguments(&mut self, reference: &Reference, enumerations: &[usize], bindings: &Bindings<'a>) -> Option<Vec<Chosen>> {
        if !self.count_arguments(reference, enumerations.len()) {
            return None;
        }

        reference.arguments.iter().zip(enumerations).map(|(&argument, &enumeration)| self.argument(argument, enumeration, bindings)).collect()
    }

    // One argument for an index or a parameter of an enum.
    fn argument(&mut self, argument: usize, enumeration: usize, bindings: &Bindings<'a>) -> Option<Chosen> {
        // Most are a constant by its name, or a parameter that stands for one.
        let named = self.name_of(argument).filter(|name| name.brackets == Brackets::None && !name.is_stage());
        let constant = match named.map(|name| (&name.path, name.path.alone().and_then(|alone| bindings.get(alone)))) {
            Some((_, Some(Bound::Constant(constant)))) => Some(*constant),
            Some((path, None)) => match self.names.look(path, &[Space::Value, Space::Constant]) {
                Ok(Some(symbol)) if self.names.symbols[symbol].kind == SymbolKind::Constant => self.constant_index.get(&symbol).copied(),
                _ => None,
            },
            _ => None,
        };

        if let (Some(constant), Some(name)) = (constant, named) {
            if self.constants[constant].enumeration != enumeration {
                self.errors.push(self.not_a(&name.path.name.text, &name.span, enumeration));
                return None;
            }

            return Some(Chosen::Constant(constant));
        }

        // Anything else by its type: a variable, or what a const or a function gives.
        let wanted = ValueKind::Enum(enumeration);
        let found = self.kind(argument, bindings)?;
        if found != wanted {
            self.mismatch(found, wanted, argument);
            return None;
        }

        Some(Chosen::Follows(argument))
    }

    // The position in a block of these enums, one index after another, the last one moving one place.
    // None when the block has more places than a number holds.
    fn position(&self, chosen: &[Chosen], enumerations: &[usize]) -> Option<Position> {
        let mut times: i64 = 1;
        let mut position: Position = Vec::with_capacity(chosen.len());
        for (&chosen, &enumeration) in chosen.iter().zip(enumerations).rev() {
            let size = self.enumerations[enumeration].constants.len() as i64;
            position.push((chosen, times, size));
            times = times.checked_mul(size)?;
        }

        position.reverse();
        Some(position)
    }

    // The steps that add a position to the running number.
    fn position_tasks(&mut self, position: &Position, bindings: &Bindings<'a>) -> Vec<Task<'a>> {
        position.iter().map(|&(chosen, times, _)| match chosen {
            Chosen::Constant(constant) => Task::Emit(Op::AddConstant(times * self.constants[constant].position as i64)),
            Chosen::Follows(expression) => Task::Value(expression, bindings.clone(), times),
        }).collect()
    }

    // Every position a block can be at, the ones of the indices that follow the state counted out like the digits of a number.
    fn positions(&self, position: &Position) -> Vec<i64> {
        let mut positions = vec![0];
        for &(chosen, times, size) in position {
            positions = match chosen {
                Chosen::Constant(constant) => positions.into_iter().map(|at| at + times * self.constants[constant].position as i64).collect(),
                Chosen::Follows(_) => positions.into_iter().flat_map(|at| (0..size).map(move |digit| at + times * digit)).collect(),
            };
        }

        positions
    }

    // The values written in a const table, worked out once, after every const and function they use; a table that uses another one finds it worked out already.
    fn work_out_entries(&mut self, symbol: usize, declaration: &'a ConstDeclaration) {
        let (Some(kind), Some(table)) = (self.result_kind(&declaration.type_name), self.tables.get(&symbol)) else {
            return;
        };

        let written: Vec<(Vec<usize>, usize)> = table.entries.iter().map(|(constants, &value)| (constants.clone(), value)).collect();
        let count = table.indices.iter().try_fold(1usize, |count, &enumeration| count.checked_mul(self.enumerations[enumeration].constants.len()));
        let checking = std::mem::replace(&mut self.checking, false);
        let mut values = HashMap::new();
        let mut fine = true;
        for (constants, value) in written {
            match self.constant(value, kind) {
                Some(value) => {
                    values.insert(constants, value);
                }
                None => fine = false,
            }
        }

        let otherwise = if count.is_some_and(|count| count <= values.len()) { None } else { self.constant(declaration.body, kind) };
        fine &= count.is_some_and(|count| count <= values.len()) || otherwise.is_some();
        self.checking = checking;
        self.entries.insert(symbol, fine.then_some(Entries { written: values, otherwise }));
    }

    // The part of a table that the indices that follow the state read, with the position in it; the other indices are constants, and pick the part.
    // It has an entry for each way the indices that follow the state can be, as many as the alternatives of reading it would be.
    fn table_slice(&mut self, symbol: usize, position: &Position) -> Option<(Arc<[i64]>, Position)> {
        let pattern: Vec<Option<usize>> = position.iter().map(|&(chosen, ..)| if let Chosen::Constant(constant) = chosen { Some(constant) } else { None }).collect();
        let indices = self.tables.get(&symbol)?.indices.clone();
        let varying: Vec<(usize, usize, i64)> = position.iter().zip(&indices).enumerate().filter_map(|(i, (&(chosen, _, size), &enumeration))| if let Chosen::Follows(_) = chosen { Some((i, enumeration, size)) } else { None }).collect();
        let mut times: i64 = 1;
        let mut inner: Position = Vec::new();
        for &(chosen, _, size) in position.iter().rev().filter(|(chosen, ..)| matches!(chosen, Chosen::Follows(_))) {
            inner.push((chosen, times, size));
            times = times.checked_mul(size)?;
        }

        inner.reverse();
        if let Some(slice) = self.slices.get(&(symbol, pattern.clone())) {
            return slice.clone().map(|slice| (slice, inner));
        }

        let count = usize::try_from(times).ok()?;
        let slice = if self.grow(count.saturating_mul(std::mem::size_of::<i64>())) { self.slice_of(symbol, &pattern, &varying, count) } else { None };
        if let Some(slice) = &slice {
            let largest = slice.iter().map(|n| u128::from(n.unsigned_abs())).max().unwrap_or(0);
            self.slice_bounds.insert(Arc::as_ptr(slice).cast::<i64>() as usize, largest);
        }

        self.slices.insert((symbol, pattern), slice.clone());
        slice.map(|slice| (slice, inner))
    }

    // The entries of a part of a table, counted out like the digits of a number over the indices that vary.
    fn slice_of(&self, symbol: usize, pattern: &[Option<usize>], varying: &[(usize, usize, i64)], count: usize) -> Option<Arc<[i64]>> {
        let entries = self.entries.get(&symbol)?.as_ref()?;
        let mut constants: Vec<usize> = pattern.iter().map(|constant| constant.unwrap_or(0)).collect();
        let mut values = Vec::with_capacity(count);
        for at in 0..count {
            let mut rest = at;
            for &(i, enumeration, size) in varying.iter().rev() {
                constants[i] = self.enumerations[enumeration].constants[rest % size as usize];
                rest /= size as usize;
            }

            values.push(entries.written.get(&constants).copied().or(entries.otherwise)?);
        }

        Some(values.into())
    }

    // What a name means where a value is expected: a parameter, a variable, a const, a function, an enum constant, or `true` and `false`, the first that fits.
    // A parameter hides everything declared outside, as in C#.
    // One with arguments is found after the names with arguments nested in them, from the innermost out, and each is remembered:
    // finding the outer one then only looks them up, so a deep nesting costs a loop and not the stack.
    fn find(&mut self, reference: &'a Reference, bindings: &Bindings<'a>) -> Option<Found<'a>> {
        if reference.arguments.is_empty() {
            return self.find_now(reference, bindings);
        }

        let opened = self.open_scope();
        let found = self.find_remembered(reference, bindings);
        if opened {
            self.close_scope();
        }

        found
    }

    // What names with arguments and enum arguments stand for is remembered while the outermost expression is worked on.
    fn open_scope(&mut self) -> bool {
        let opened = self.found.is_none();
        if opened {
            self.found = Some(HashMap::new());
        }

        opened
    }

    fn close_scope(&mut self) {
        self.found = None;
    }

    fn find_remembered(&mut self, reference: &'a Reference, bindings: &Bindings<'a>) -> Option<Found<'a>> {
        let key = |reference: &Reference| (std::ptr::from_ref(reference) as usize, bindings.0.as_ref().map_or(0, |b| Rc::as_ptr(b) as usize));
        let remembered = |g: &Self, reference: &Reference| g.found.as_ref().is_some_and(|found| found.contains_key(&key(reference)));
        if let Some((_, found)) = self.found.as_ref().and_then(|found| found.get(&key(reference))) {
            return found.clone();
        }

        // The ones nested in it that are not remembered yet, innermost last, so they are found innermost first.
        let tree = self.tree;
        let (mut nested, mut left) = (Vec::new(), reference.arguments.clone());
        while let Some(expression) = left.pop() {
            if let ExpressionKind::Name(inner) = &tree.expressions[expression].kind
                && !inner.arguments.is_empty()
                && !remembered(self, inner)
            {
                nested.push(expression);
                left.extend(inner.arguments.iter().copied());
            }
        }

        for &expression in nested.iter().rev() {
            let _ = self.kind(expression, bindings);
        }

        let found = self.find_now(reference, bindings);
        if let Some(memory) = &mut self.found {
            memory.insert(key(reference), (bindings.clone(), found.clone()));
        }

        found
    }

    // What a name bound in a block is, for a message.
    fn bound_kind(&self, bound: &Bound<'a>) -> &'static str {
        match bound {
            Bound::Local(.., true) | Bound::Kept(.., true) => "value of its block",
            Bound::Local(..) | Bound::Kept(..) => "const",
            // A const of a function before any value of it changes is written where it is read, as an argument is.
            Bound::Written(body, ..) if self.tree.statements.iter().any(|statement| matches!(statement, Statement::Local(declaration) if declaration.body == *body)) => "const",
            _ => "parameter",
        }
    }

    fn find_now(&mut self, reference: &'a Reference, bindings: &Bindings<'a>) -> Option<Found<'a>> {
        let (path, span) = (&reference.path, &reference.span);
        if reference.is_stage() {
            self.errors.push(Diagnostic::error("`stage` is not a value of its own", span.clone(), "the current stage").note("compare it, as in `stage == <name>`"));
            return None;
        }

        let n = path.name.text.as_str();
        if let Some(bound) = path.alone().and_then(|name| bindings.get(name)) {
            if reference.brackets != Brackets::None {
                let what = self.bound_kind(bound);
                self.errors.push(Diagnostic::error(format!("`{n}` is a {what} and takes no arguments"), span.clone(), "here"));
                return None;
            }

            return Some(match bound {
                Bound::Constant(constant) => {
                    let c = &self.constants[*constant];
                    Found::Constant(c.enumeration, c.position)
                }
                Bound::Written(value, kind, around) => Found::Written(*value, *kind, around.clone()),
                Bound::Local(place, kind, _) => Found::Variable(*place, *kind),
                Bound::Kept(place, kind, _) | Bound::Parameter(place, kind) => Found::Kept(*place, *kind),
            });
        }

        let spaces = [Space::Value, Space::Constant];
        let Some(symbol) = self.known(self.names.look(path, &spaces))? else {
            if let (Some("true" | "false"), true) = (path.alone(), reference.brackets == Brackets::None) {
                return Some(Found::Bool(n == "true"));
            }

            let beside: Vec<&str> = bindings.iter().map(|binding| binding.name).collect();
            let error = self.names.unknown_beside(path, &spaces, "name", &beside);
            self.errors.push(match n {
                "min" | "max" | "clamp" => error.note(format!("the function is `math.{n}(...)`")),
                "all" | "any" | "count" | "sum" => error.note(format!("the fold is `fold.{n}(T x, ...)`")),
                _ => error,
            });
            return None;
        };

        match self.names.symbols[symbol].kind {
            kind @ (SymbolKind::Const | SymbolKind::Function) => {
                // One that refers to itself was reported.
                let definition = *self.definitions.get(&symbol)?;
                let table = if let Definition::Const(declaration) = definition { Some(declaration).filter(|declaration| !declaration.indices.is_empty()) } else { None };
                let (what, wanted, how) = match (kind, table) {
                    (SymbolKind::Function, _) => ("function", Brackets::Round, "call it with `( )`"),
                    (_, Some(_)) => ("const", Brackets::Square, "index it with `[ ]`"),
                    _ => ("const", Brackets::None, "write it without brackets"),
                };
                if reference.brackets != wanted {
                    self.errors.push(Diagnostic::error(format!("`{n}` is a {what}; {how}"), span.clone(), what));
                    return None;
                }

                let gives = self.result_kind(definition.type_name())?;
                if let Some(declaration) = table {
                    // The value that is written for these constants, or the one for all of them; by a position where an index follows the state.
                    let indices = self.tables.get(&symbol)?.indices.clone();
                    let chosen = self.arguments(reference, &indices, bindings)?;
                    let constants: Option<Vec<usize>> = chosen.iter().map(|chosen| if let Chosen::Constant(constant) = chosen { Some(*constant) } else { None }).collect();
                    let Some(constants) = constants else {
                        // A table with more entries than a number holds is too large.
                        let Some(position) = self.position(&chosen, &indices) else {
                            self.grow(usize::MAX);
                            return None;
                        };

                        return Some(Found::Tabled(symbol, gives, bindings.clone(), position));
                    };

                    // An entry worked out already is its value; written in again, a table that reads another one twice would double at every step.
                    if let Some(Some(entries)) = self.entries.get(&symbol)
                        && let Some(value) = entries.written.get(&constants).copied().or(entries.otherwise)
                    {
                        return Some(Found::Value(value, gives));
                    }

                    let entry = self.tables.get(&symbol)?.entries.get(&constants).copied().unwrap_or(declaration.body);
                    return Some(Found::Written(entry, gives, Bindings::default()));
                }

                let types = self.parameter_types(definition.parameters())?;
                if !self.count_arguments(reference, types.len()) {
                    return None;
                }

                // Every argument is checked, all through, also one the function never reads: its own type here, what is inside it from a list,
                // so calls nested in sums nested in calls, however deep, take no more stack.
                // Types follow the names in scope and not their values, so each call is checked once, whichever constants a fold or a rule gives it.
                // One of a wrong type was reported, and a function given it would work out nothing that means anything.
                let call = std::ptr::from_ref(reference) as usize;
                let fine = match self.checked_calls.get(&call) {
                    Some(&fine) => fine,
                    None => {
                        let errors = self.errors.len();
                        for (&argument, &wanted) in reference.arguments.iter().zip(&types) {
                            if let Some(found) = self.kind(argument, bindings)
                                && found != wanted
                            {
                                self.mismatch(found, wanted, argument);
                            }

                            self.unchecked.push((argument, wanted, bindings.clone()));
                        }

                        let fine = self.errors.len() == errors;
                        self.checked_calls.insert(call, fine);
                        self.check_unchecked();
                        fine
                    }
                };
                if !fine {
                    return None;
                }

                Some(match definition {
                    Definition::Const(_) => Found::Definition(symbol, definition, Bindings::default(), gives),
                    Definition::Function(_) => Found::Call(symbol, &reference.arguments, bindings.clone(), gives),
                })
            }
            SymbolKind::Constant => {
                if reference.brackets != Brackets::None {
                    self.errors.push(Diagnostic::error(format!("`{n}` is a constant and takes no arguments"), span.clone(), "here"));
                    return None;
                }

                let c = &self.constants[*self.constant_index.get(&symbol)?];
                Some(Found::Constant(c.enumeration, c.position))
            }
            kind => {
                if self.not_fixed(if kind == SymbolKind::Bool { "bool" } else { "number" }, span) {
                    return None;
                }

                if reference.brackets == Brackets::Round && reference.arguments.is_empty() {
                    self.errors.push(Diagnostic::error(format!("`{n}` is a variable; write it without `( )`"), span.clone(), "drop the `( )`"));
                    return None;
                }

                if reference.brackets == Brackets::Round {
                    let written = |&argument: &usize| self.name_of(argument).map_or("...", |name| name.path.name.text.as_str());
                    let arguments: Vec<&str> = reference.arguments.iter().map(written).collect();
                    self.errors.push(Diagnostic::error(format!("`{n}` is a variable; index it with `[ ]`"), span.clone(), "use `[ ]`").note(format!("write `{n}[{}]`", arguments.join(", "))));
                    return None;
                }

                // A variable whose type is unknown was reported.
                let Declaration { base, indices, kind } = self.declarations.get(&symbol)?;
                let (base, indices, kind) = (*base, indices.clone(), *kind);
                let chosen = self.arguments(reference, &indices, bindings)?;
                let position = self.position(&chosen, &indices)?;
                let count = indices.iter().map(|&enumeration| self.enumerations[enumeration].constants.len()).product();
                let fixed: Option<i64> = position.iter().map(|&(chosen, times, _)| if let Chosen::Constant(constant) = chosen { Some(times * self.constants[constant].position as i64) } else { None }).sum();
                Some(match fixed {
                    Some(offset) => Found::Variable(base + offset as usize, kind),
                    None => Found::Indexed(base, count, kind, bindings.clone(), position),
                })
            }
        }
    }

    // Reports something that changes in a play where the value has to be known before the search.
    fn not_fixed(&mut self, wanted: &str, span: &Span) -> bool {
        let Some(fixed) = &self.fixed else {
            return false;
        };

        let error = if fixed.start <= span.start && span.end <= fixed.end {
            Diagnostic::error(format!("expected a constant {wanted}"), span.clone(), "not constant")
        } else {
            Diagnostic::error(format!("expected a constant {wanted}"), fixed.clone(), "calls a function that reads the state")
        };
        self.errors.push(error.note("this value is worked out once, before the story starts; for one that follows the state, write a function: `int name() { return ...; }`"));
        true
    }

    // The type of an expression, from its outermost part alone.
    fn kind(&mut self, expression: usize, bindings: &Bindings<'a>) -> Option<ValueKind> {
        let tree = self.tree;
        Some(match &tree.expressions[expression].kind {
            ExpressionKind::Name(reference) => self.find(reference, bindings)?.kind(),
            ExpressionKind::Integer(_) | ExpressionKind::Negate(_) | ExpressionKind::Arithmetic(..) | ExpressionKind::Clamp(..) => ValueKind::Int,
            ExpressionKind::Fold(Fold::Count | Fold::Sum | Fold::Min | Fold::Max, ..) => ValueKind::Int,
            _ => ValueKind::Bool,
        })
    }

    fn wrong_type(&mut self, found: ValueKind, wanted: ValueKind, expression: usize) -> Diagnostic {
        let name = self.name_of(expression).map(|name| name.path.name.text.as_str());
        let subject = name.map_or_else(|| "this expression".to_string(), |n| format!("`{n}`"));
        let span = self.tree.expressions[expression].span.clone();
        let mut error = Diagnostic::error(format!("{subject} is {}, not {}", self.describe(found), self.describe(wanted)), span, "wrong type");
        if let (ValueKind::Bool, Some(name)) = (wanted, name) {
            let example = match found {
                ValueKind::Enum(enumeration) => format!("{name} == {}", self.constants[self.enumerations[enumeration].constants[0]].name),
                _ => format!("{name} >= 1"),
            };

            error = error.note(format!("compare it, for example `{example}`"));
        }

        error
    }

    // The bindings with the parameter bound, once per constant of its enum; none when that is too many.
    fn each(&mut self, parameter: &'a Parameter, bindings: &Bindings<'a>) -> Vec<Bindings<'a>> {
        if bindings.get(&parameter.name.text).is_some() {
            self.errors.push(duplicate("name", &parameter.name));
        }

        let Some(&[enumeration]) = self.enum_types(std::slice::from_ref(parameter)).as_deref() else {
            return Vec::new();
        };

        if !self.grow(self.enumerations[enumeration].constants.len().saturating_mul(STEP)) {
            return Vec::new();
        }

        self.enumerations[enumeration].constants.iter().map(|&constant| bindings.clone().with(&parameter.name.text, Bound::Constant(constant))).collect()
    }

    fn condition(&mut self, expression: usize, bindings: &Bindings<'a>) -> Code {
        self.code(self.span(expression), vec![Task::Condition(expression, bindings.clone(), false)])
    }

    // An expression of this type as a number; a bool is 0 or 1: how many of this one condition hold.
    fn value(&mut self, expression: usize, kind: ValueKind, bindings: &Bindings<'a>) -> Code {
        self.code(self.span(expression), value_tasks(expression, kind, bindings))
    }

    // The same if the type is what is wanted; the mistake is reported otherwise.
    fn typed(&mut self, expression: usize, wanted: ValueKind, bindings: &Bindings<'a>) -> Option<Code> {
        let found = self.kind(expression, bindings)?;
        if found != wanted {
            self.mismatch(found, wanted, expression);
        }

        // Going on finds the mistakes inside too.
        let code = self.value(expression, found, bindings);
        (found == wanted).then_some(code)
    }

    // Reports an expression of another type than the one that is wanted.
    // Checks the types all through an expression without compiling it, so a nested call is not compiled again for each level.
    // The parts wait in a list, not in calls, so any depth fits.
    fn check_types(&mut self, expression: usize, wanted: ValueKind, bindings: &Bindings<'a>) {
        let tree = self.tree;
        let mut left = vec![(expression, Some(wanted), bindings.clone())];
        while let Some((expression, wanted, bindings)) = left.pop() {
            let found = match &tree.expressions[expression].kind {
                ExpressionKind::Integer(_) => ValueKind::Int,
                ExpressionKind::Name(_) => match self.kind(expression, &bindings) {
                    Some(found) => found,
                    None => continue,
                },
                ExpressionKind::Negate(inner) => {
                    left.push((*inner, Some(ValueKind::Int), bindings.clone()));
                    ValueKind::Int
                }
                ExpressionKind::Arithmetic(_, a, b) => {
                    left.extend([(*a, Some(ValueKind::Int), bindings.clone()), (*b, Some(ValueKind::Int), bindings.clone())]);
                    ValueKind::Int
                }
                ExpressionKind::Clamp(_, parts) => {
                    left.extend(parts.iter().map(|&part| (part, Some(ValueKind::Int), bindings.clone())));
                    ValueKind::Int
                }
                ExpressionKind::Not(inner) => {
                    left.push((*inner, Some(ValueKind::Bool), bindings.clone()));
                    ValueKind::Bool
                }
                ExpressionKind::And(parts) | ExpressionKind::Or(parts) => {
                    left.extend(parts.iter().map(|&part| (part, Some(ValueKind::Bool), bindings.clone())));
                    ValueKind::Bool
                }
                ExpressionKind::Compare(operator, a, b) => {
                    // Both sides have the type of the left one; `stage == <name>` is checked where it is compiled.
                    if tree.stage_test(*operator, *a, *b).is_none()
                        && let Some(side) = self.kind(*a, &bindings)
                    {
                        left.extend([(*a, None, bindings.clone()), (*b, Some(side), bindings.clone())]);
                    }

                    ValueKind::Bool
                }
                ExpressionKind::Fold(fold, parameter, body) => {
                    let (gives, body_kind) = match fold {
                        Fold::All | Fold::Any => (ValueKind::Bool, ValueKind::Bool),
                        Fold::Count => (ValueKind::Int, ValueKind::Bool),
                        Fold::Sum | Fold::Min | Fold::Max => (ValueKind::Int, ValueKind::Int),
                    };
                    // The body is the same for each constant, so the first one stands for all.
                    if let Some(inner) = self.each(parameter, &bindings).into_iter().next() {
                        left.push((*body, Some(body_kind), inner));
                    }

                    gives
                }
                ExpressionKind::Invariably(_) | ExpressionKind::Possibly(_) | ExpressionKind::Inevitably(_) | ExpressionKind::Ends(_) | ExpressionKind::Fires(..) => ValueKind::Bool,
            };

            if let Some(wanted) = wanted
                && found != wanted
            {
                self.mismatch(found, wanted, expression);
            }
        }
    }

    // Checks the arguments waiting to be checked all through, from a list; one met while it is at work only joins the list.
    fn check_unchecked(&mut self) {
        if self.checking_arguments {
            return;
        }

        self.checking_arguments = true;
        while let Some((argument, wanted, bindings)) = self.unchecked.pop() {
            self.check_types(argument, wanted, &bindings);
        }

        self.checking_arguments = false;
    }

    fn mismatch(&mut self, found: ValueKind, wanted: ValueKind, expression: usize) {
        let error = match (found, wanted, self.name_of(expression)) {
            (ValueKind::Enum(_), ValueKind::Enum(enumeration), Some(name)) => self.not_a(&name.path.name.text, &name.span, enumeration),
            _ => self.wrong_type(found, wanted, expression),
        };
        self.errors.push(error);
    }

    // Reports a value where a constant of an enum is wanted and it is none; the steps of a bool or an int report their own mistakes.
    fn expect(&mut self, expression: usize, wanted: ValueKind, bindings: &Bindings<'a>) {
        if let ValueKind::Enum(_) = wanted
            && let Some(found) = self.kind(expression, bindings)
            && found != wanted
        {
            self.mismatch(found, wanted, expression);
        }
    }

    // The type that a const or a function gives; an unknown enum is reported.
    fn result_kind(&mut self, type_name: &TypeName) -> Option<ValueKind> {
        Some(match type_name {
            TypeName::Bool => ValueKind::Bool,
            TypeName::Int => ValueKind::Int,
            TypeName::Enum(path) => ValueKind::Enum(self.enumeration_of(path)?),
        })
    }

    // A value that has to be known before the search, such as the bound of a range.
    fn constant(&mut self, expression: usize, wanted: ValueKind) -> Option<i64> {
        let uses: Vec<usize> = self.index.within(self.span(expression)).iter().map(|o| o.symbol).filter(|symbol| self.definitions.contains_key(symbol)).collect();
        self.compile_definitions(uses);
        let before = self.errors.len();
        self.fixed = Some(self.span(expression).clone());
        let code = self.typed(expression, wanted, &Bindings::default());
        self.fixed = None;
        if self.errors.len() > before || self.too_large.is_some() {
            return None;
        }

        match code?.value(&[]) {
            Ok(value) if wanted != ValueKind::Int || INT.contains(&value) => return Some(value),
            Ok(value) => {
                let span = self.tree.expressions[expression].span.clone();
                self.errors.push(Diagnostic::error("number does not fit in an `int`", span, format!("this is {value}")).note(INT_NOTE));
            }
            Err(fault) => self.errors.push(fault.diagnostic(None)),
        }

        None
    }

    fn span(&self, expression: usize) -> &'a Span {
        &self.tree.expressions[expression].span
    }

    // Grounds one expression, written there. After a mistake the steps mean nothing, but going on finds the mistakes in the rest too.
    fn code(&mut self, whole: &Span, first: Vec<Task<'a>>) -> Code {
        self.code_from(whole, first, 0)
    }

    // The same with the kept values that are given taking the first places.
    // Every code works in its own kept values, so one compiled inside another gives the places it took back.
    fn code_from(&mut self, whole: &Span, first: Vec<Task<'a>>, given: u32) -> Code {
        let opened = self.open_scope();
        let kept = std::mem::replace(&mut self.kept, given);
        let code = self.code_once(whole, first);
        self.kept = kept;
        if opened {
            self.close_scope();
        }

        code
    }

    fn code_once(&mut self, whole: &Span, first: Vec<Task<'a>>) -> Code {
        // Only the variables added since are looked at; the steps that held it last are done with it, so it is not copied either.
        if self.binary.len() != self.variables.len() {
            let known = self.binary.len().min(self.variables.len());
            let binary = Rc::make_mut(&mut self.binary);
            binary.truncate(known);
            binary.extend(self.variables[known..].iter().map(|v| v.min >= 0 && v.max <= 1));
        }

        let mut out = Steps { binary: self.binary.clone(), ..Steps::default() };
        // The skips that wait for each landing place.
        let mut skips: Vec<Vec<usize>> = Vec::new();
        // The steps and skips below the condition of each claim being compiled.
        let mut below: Vec<(Steps, Vec<Vec<usize>>)> = Vec::new();
        let mut inside = first;
        let mut left: Vec<Task> = Vec::new();
        loop {
            left.extend(inside.drain(..).rev());
            let Some(task) = left.pop() else {
                break;
            };

            if !self.grow(STEP) {
                break;
            }

            match task {
                Task::Condition(expression, bindings, operand) => self.condition_tasks(expression, bindings, operand, &mut skips, &mut inside),
                Task::Number(expression, bindings, times) => self.number_tasks(expression, bindings, times, &mut inside),
                Task::Value(expression, bindings, times) => match self.name_of(expression) {
                    Some(reference) => {
                        if let Some(found) = self.find(reference, &bindings) {
                            self.found_tasks(found, times, &mut inside);
                        }
                    }
                    None => self.number_tasks(expression, bindings, times, &mut inside),
                },
                Task::Emit(op) => out.emit(op),
                Task::Begin => out.begin(),
                Task::Join(times) => out.join(times),
                Task::Store(place, span) => out.store(place, span, &|steps, links| self.largest(steps, links).is_some()),
                Task::Combine(arithmetic, span, certain) => {
                    let mistake = out.combine(arithmetic, span, &|steps, links| self.largest(steps, links).is_some());
                    self.certain(mistake, span, certain);
                }
                Task::Clamp(bounded, span, certain) => self.certain(out.clamp(bounded, span), span, certain),
                Task::Open => out.starts.push(out.steps.len()),
                Task::Close(operator) => out.close(operator),
                Task::SkipIf(when, landing) => {
                    skips[landing].push(out.steps.len());
                    out.steps.push(Op::SkipIf(when, 0));
                }
                Task::Skip(landing) => {
                    for when in [true, false] {
                        skips[landing].push(out.steps.len());
                        out.steps.push(Op::SkipIf(when, 0));
                    }
                }
                Task::Land(landing) => {
                    for skip in std::mem::take(&mut skips[landing]) {
                        if let Op::SkipIf(when, _) = out.steps[skip] {
                            out.steps[skip] = Op::SkipIf(when, out.steps.len() as u32);
                        }
                    }
                }
                Task::Body(Definition::Const(declaration), bindings, kind) => {
                    self.expect(declaration.body, kind, &bindings);
                    inside.push(written(declaration.body, kind, bindings));
                }
                Task::Body(Definition::Function(declaration), bindings, kind) => {
                    let end = landing(&mut skips);
                    inside.extend([Task::Block(&declaration.statements, bindings, kind, end, true), Task::Land(end)]);
                }
                Task::Block(statements, bindings, kind, end, last) => self.block_tasks(statements, bindings, (kind, end, last), &mut skips, &mut inside),
                Task::Attempt => out.attempt(),
                // A small function is written in: its steps are copied, with its values moved to the places of this call.
                // Its own small functions are written in it already, so what is copied stays small.
                Task::Call(code, first, _) if code.steps.len() <= INLINE_STEPS => {
                    let slots = code.steps.iter().map(|op| match *op {
                        Op::Load(_, place) | Op::Store(place) => place + 1,
                        Op::Call(_, from, count) => from + count,
                        _ => 0,
                    });
                    self.kept = self.kept.max(first + slots.max().unwrap_or(0));
                    // A function starts with the answer true, and gives it back if it decides none; what decides one right away leaves this out later.
                    out.steps.push(Op::Constant(true));

                    let offset = out.steps.len();
                    out.places.extend(code.places.iter().flat_map(|places| &places.steps).map(|(at, span)| (offset + at, span.clone())));
                    let returns = self.function_bounds.get(&(Arc::as_ptr(&code) as usize)).copied().flatten().is_none().then(|| code.places.as_ref().map(|places| places.whole.clone()));
                    for &op in &code.steps {
                        let op = match op {
                            Op::Load(times, place) => Op::Load(times, place + first),
                            Op::Store(place) => Op::Store(place + first),
                            Op::SkipIf(when, to) => Op::SkipIf(when, to + offset as u32),
                            Op::Call(function, from, count) => Op::Call(out.call(&code.calls[function as usize]), from + first, count),
                            Op::Table(table) => Op::Table(out.table(&code.tables[table as usize])),
                            op => op,
                        };
                        out.steps.push(op);
                    }

                    // What it gives has to fit in 64 bits where it leaves it, as a call checks: kept for a moment and read back.
                    if let Some(whole) = returns {
                        let place = self.kept;
                        self.kept += 1;
                        out.places.extend(whole.map(|whole| (out.steps.len(), whole)));
                        out.steps.extend([Op::Store(place), Op::Load(1, place)]);
                    }
                }
                Task::Release(first) => self.kept = first,
                Task::Call(code, first, count) => {
                    let function = out.call(&code);
                    out.steps.push(Op::Call(function, first, count));
                }
                Task::Table(table) => {
                    let place = out.table(&table);
                    out.steps.push(Op::Table(place));
                }
                Task::ClaimRead(place, span) => {
                    out.places.push((out.steps.len(), span.clone()));
                    out.steps.push(Op::Claim(place));
                }
                Task::ClaimOpen => {
                    let fresh = Steps { binary: self.binary.clone(), ..Steps::default() };
                    below.push((std::mem::replace(&mut out, fresh), std::mem::take(&mut skips)));
                }
                Task::ClaimClose(shape, span) => {
                    let Some((outer, outer_skips)) = below.pop() else {
                        continue;
                    };

                    let code = self.finish(std::mem::replace(&mut out, outer), span);
                    skips = outer_skips;
                    let condition = self.nested.place(code);
                    let claim = match shape {
                        Shape::Invariably => Claim::Invariably(condition),
                        Shape::Possibly => Claim::Possibly(condition),
                        Shape::Inevitably => Claim::Inevitably(condition),
                        Shape::FiresThen(fired) => Claim::FiresThen(fired, condition),
                    };
                    // Reading it can fail where its condition failed, and that is reported where the claim is written.
                    let place = self.variables.len() + self.claims.place(claim);
                    out.places.push((out.steps.len(), span.clone()));
                    out.steps.push(Op::Claim(place as u32));
                }
                Task::Leave(symbol, is_bool, arguments) => {
                    let reads = |code: &Arc<Code>| self.function_reads.get(&(Arc::as_ptr(code) as usize)).copied().unwrap_or(true);
                    if let Some(value) = out.settle(is_bool, &reads)
                        && let Some(arguments) = arguments
                    {
                        self.constant_values.insert((symbol, arguments), value);
                    }
                }
            }
        }

        self.finish(out, whole)
    }

    // The code of finished steps, with where it is written if working it out can fail.
    fn finish(&self, out: Steps, whole: &Span) -> Code {
        let Steps { steps, places, calls, tables, .. } = out;
        let reads = |code: &Arc<Code>| self.function_reads.get(&(Arc::as_ptr(code) as usize)).copied().unwrap_or(true);
        let (mut more_calls, mut more_tables) = (calls.clone(), tables.clone());
        let written = Code { steps, places: Some(Box::new(Places { whole: whole.clone(), steps: places })), calls, tables };
        let cost = |code: &Arc<Code>| self.function_costs.get(&(Arc::as_ptr(code) as usize)).copied().unwrap_or(usize::MAX);
        let fits = |code: &Arc<Code>| self.function_bounds.get(&(Arc::as_ptr(code) as usize)).copied().flatten().is_some();
        let (mut steps, places, mut calls, mut tables) = match propagate(&written, &mut more_calls, &mut more_tables, &Functions { reads: &reads, cost: &cost, fits: &fits }) {
            Some((steps, places)) => (steps, places, more_calls, more_tables),
            None => {
                let mut written = written;
                let places = written.places.take().map(|places| places.steps).unwrap_or_default();
                (std::mem::take(&mut written.steps), places, std::mem::take(&mut written.calls), std::mem::take(&mut written.tables))
            }
        };
        steps.shrink_to_fit();
        prune(&mut steps, &mut calls, &mut tables);
        let fails = self.largest(&steps, Links { calls: &calls, tables: &tables }).is_none();
        Code { steps, places: fails.then(|| Box::new(Places { whole: whole.clone(), steps: places })), calls, tables }
    }

    // Reports a mistake with constants, unless it depends on an argument: then the play may never get there.
    fn certain(&mut self, reason: Option<Reason>, span: &Span, certain: bool) {
        if let (Some(reason), true) = (reason, certain) {
            self.errors.push(crate::model::Fault { reason, span: span.clone() }.diagnostic(None));
        }
    }

    // The largest absolute value the steps can end with, or None if working them out can fail.
    fn largest(&self, steps: &[Op], links: Links) -> Option<u128> {
        let bound = |variable: u32| match self.variables.get(variable as usize) {
            Some(Variable { min, max, .. }) => u128::from(min.unsigned_abs().max(max.unsigned_abs())),
            None => (variable as usize).checked_sub(self.variables.len()).and_then(|place| self.locals.get(place)).copied().unwrap_or(0),
        };
        let size = |n: i64| u128::from(n.unsigned_abs());
        let (mut number, mut saved): (u128, Vec<u128>) = (0, Vec::new());
        // What a skip can bring to the step it goes to.
        let mut landing: HashMap<usize, u128> = HashMap::new();
        // By place: the places of a part of the steps can be far apart, so no row up to the highest one is made.
        let mut kept: HashMap<u32, u128> = HashMap::new();
        for (at, op) in steps.iter().enumerate() {
            number = number.max(landing.remove(&at).unwrap_or(0));
            match op {
                Op::Store(place) => {
                    let largest = kept.entry(*place).or_default();
                    *largest = (*largest).max(std::mem::take(&mut number));
                }
                Op::Load(times, place) => {
                    let value = kept.get(place).copied().unwrap_or_else(|| self.parameter_bounds.get(*place as usize).copied().unwrap_or(0));
                    number = number.saturating_add(size(*times).saturating_mul(value));
                }
                Op::Add(times, variable) => number = number.saturating_add(size(*times).saturating_mul(bound(*variable))),
                Op::AddConstant(n) => number = number.saturating_add(size(*n)),
                Op::Test(..) => number = 0,
                Op::Save => saved.push(std::mem::take(&mut number)),
                Op::Count(times) => number = saved.pop()?.saturating_add(size(*times)),
                Op::Join(times) => number = saved.pop()?.saturating_add(size(*times).saturating_mul(number)),
                Op::Combine(arithmetic) => {
                    let first = saved.pop()?;
                    number = match arithmetic {
                        Arithmetic::Add | Arithmetic::Subtract => first.saturating_add(number),
                        Arithmetic::Multiply => first.saturating_mul(number),
                        Arithmetic::Divide | Arithmetic::Remainder | Arithmetic::DivideUp | Arithmetic::DivideDown | Arithmetic::DivideNearest => match steps[..at] {
                            [.., Op::Save, Op::AddConstant(n)] if n != 0 => first,
                            _ => return None,
                        },
                        Arithmetic::Min | Arithmetic::Max => first.max(number),
                        Arithmetic::Abs => first,
                    };
                }
                Op::Clamp(_) => match steps[..at] {
                    [.., Op::Save, Op::AddConstant(low), Op::Save, Op::AddConstant(high)] if low <= high => {
                        saved.truncate(saved.len().saturating_sub(2));
                        number = size(low).max(size(high));
                    }
                    _ => return None,
                },
                Op::SkipIf(when, to) => {
                    let brought = landing.entry(*to as usize).or_default();
                    *brought = number.max(*brought);
                    // The step after both skips is only reached by another skip.
                    if at > 0 && steps[at - 1] == Op::SkipIf(!when, *to) {
                        number = 0;
                    }
                }
                // Reading a claim fails where its condition failed.
                Op::Claim(_) => return None,
                // A function gives at most what it was found to give when it was compiled; one that can fail makes this fail.
                Op::Call(function, ..) => {
                    let callee = links.calls.get(*function as usize)?;
                    number = number.saturating_add(self.function_bounds.get(&(Arc::as_ptr(callee) as usize)).copied().flatten()?);
                }
                // Every variable of a block has the range of its declaration.
                Op::Index(first, _) => number = bound(*first),
                Op::Table(table) => {
                    let largest = |table: &Arc<[i64]>| self.slice_bounds.get(&(Arc::as_ptr(table).cast::<i64>() as usize)).copied();
                    number = links.tables.get(*table as usize).map_or(0, |table| largest(table).unwrap_or_else(|| table.iter().map(|&n| size(n)).max().unwrap_or(0)));
                }
                Op::TestVariable(..) | Op::Stage(..) | Op::Constant(_) | Op::Flip => {}
            }

            if number > i64::MAX as u128 {
                return None;
            }
        }

        Some(landing.into_values().fold(number, u128::max))
    }

    // What `find` found, as a condition when it is a bool, otherwise added to the running number.
    fn found_tasks(&mut self, found: Found<'a>, times: i64, tasks: &mut Vec<Task<'a>>) {
        let unknown = |kind: ValueKind| Task::Emit(if kind == ValueKind::Bool { Op::TestVariable(UNKNOWN, Operator::Equal, 1) } else { Op::Add(1, UNKNOWN) });
        match found {
            Found::Bool(on) => tasks.push(Task::Emit(Op::Constant(on))),
            Found::Value(value, ValueKind::Bool) => tasks.push(Task::Emit(Op::Constant(value == 1))),
            Found::Value(value, _) => match times.checked_mul(value) {
                Some(value) => tasks.push(Task::Emit(Op::AddConstant(value))),
                None => tasks.extend([Task::Begin, Task::Emit(Op::AddConstant(value)), Task::Join(times)]),
            },
            Found::Constant(_, position) => tasks.push(Task::Emit(Op::AddConstant(times * position as i64))),
            Found::Variable(variable, ValueKind::Bool) => tasks.push(Task::Emit(Op::TestVariable(variable as u32, Operator::Equal, 1))),
            Found::Variable(variable, _) => tasks.push(Task::Emit(Op::Add(times, variable as u32))),
            Found::Written(value, ValueKind::Bool, bindings) => tasks.push(Task::Condition(value, bindings, false)),
            Found::Written(value, ValueKind::Int, bindings) => tasks.push(Task::Number(value, bindings, times)),
            Found::Written(value, _, bindings) => tasks.push(Task::Value(value, bindings, times)),
            // A bool kept as 0 or 1 is read into the answer, and the running number is left as it was.
            Found::Kept(place, ValueKind::Bool) => tasks.extend([Op::Save, Op::Load(1, place), Op::Test(Operator::Equal, 1), Op::Count(0)].map(Task::Emit)),
            Found::Kept(place, _) => tasks.push(Task::Emit(Op::Load(times, place))),
            // A bool is read into the answer, and the running number is left as it was.
            Found::Indexed(base, count, kind, bindings, position) => {
                let read = Task::Emit(Op::Index(base as u32, count as u32));
                let position = self.position_tasks(&position, &bindings);
                read_tasks(kind, position, read, times, tasks);
            }
            Found::Tabled(symbol, kind, bindings, position) => {
                let Some((table, position)) = self.table_slice(symbol, &position) else {
                    return tasks.push(unknown(kind));
                };

                let position = self.position_tasks(&position, &bindings);
                read_tasks(kind, position, Task::Table(table), times, tasks);
            }
            Found::Call(symbol, arguments, bindings, kind) => self.call_tasks(symbol, arguments, &bindings, kind, times, tasks),
            // While consts are checked on their own, the ones they use are not written in.
            Found::Definition(.., kind) if self.checking => tasks.push(unknown(kind)),
            // A const is worked out once, the first time it is read, and its value is remembered.
            Found::Definition(symbol, definition, bindings, kind) => {
                let known = self.constant_values.get(&(symbol, Vec::new())).copied();
                let leave = Task::Leave(symbol, kind == ValueKind::Bool, Some(Vec::new()));
                match (kind == ValueKind::Bool, known) {
                    (true, Some(value)) => tasks.push(Task::Emit(Op::Constant(value == 1))),
                    (true, None) => tasks.extend([Task::Open, Task::Body(definition, bindings, kind), leave]),
                    (false, Some(value)) => tasks.extend([Task::Begin, Task::Emit(Op::AddConstant(value)), Task::Join(times)]),
                    (false, None) => tasks.extend([Task::Begin, Task::Body(definition, bindings, kind), leave, Task::Join(times)]),
                }
            }
        }
    }

    // A call: every argument is worked out once, at the call, as in C#, and kept in a place of its own; the function gets them in that order.
    // One whose arguments are all known and that reads nothing of the state is worked out now, and its value stands there.
    fn call_tasks(&mut self, symbol: usize, arguments: &'a [usize], bindings: &Bindings<'a>, kind: ValueKind, times: i64, tasks: &mut Vec<Task<'a>>) {
        let unknown = Task::Emit(if kind == ValueKind::Bool { Op::TestVariable(UNKNOWN, Operator::Equal, 1) } else { Op::Add(1, UNKNOWN) });
        let reads = self.functions.get(&symbol).map(|compiled| compiled.reads);
        if let Some(fixed) = self.fixed.clone()
            && (reads == Some(true) || reads.is_none() && self.names_a_variable(symbol))
        {
            let wanted = if kind == ValueKind::Bool { "bool" } else { "number" };
            self.errors.push(Diagnostic::error(format!("expected a constant {wanted}"), fixed, "calls a function that reads the state"));
            return tasks.push(unknown);
        }

        // One with a mistake of its own was reported.
        let Some(Compiled { code, types, .. }) = self.functions.get(&symbol).cloned() else {
            return tasks.push(unknown);
        };

        let tree = self.tree;
        let (first, count) = (self.kept, types.len() as u32);
        self.kept += count;
        let is_bool = kind == ValueKind::Bool;
        tasks.push(if is_bool { Task::Open } else { Task::Begin });
        for (place, (&argument, &kind)) in (first..).zip(arguments.iter().zip(&types)) {
            tasks.push(Task::Begin);
            tasks.extend(kept_tasks(argument, kind, bindings));
            tasks.extend([Task::Store(place, &tree.expressions[argument].span), Task::Join(0)]);
        }

        // What a condition gives is its answer; the running number is put back as it was.
        if is_bool {
            tasks.extend([Task::Emit(Op::Save), Task::Call(code, first, count), Task::Emit(Op::Count(0)), Task::Leave(symbol, true, None)]);
        } else {
            tasks.extend([Task::Call(code, first, count), Task::Leave(symbol, false, None), Task::Join(times)]);
        }

        // Once the function has its values, their places are free for what comes after.
        tasks.push(Task::Release(first));
    }

    // Whether a function names a variable, itself or in a const or a function it uses.
    fn names_a_variable(&self, symbol: usize) -> bool {
        let mut seen = HashSet::from([symbol]);
        let mut left = vec![symbol];
        while let Some(symbol) = left.pop() {
            let Some(definition) = self.definitions.get(&symbol) else {
                continue;
            };

            for occurrence in self.index.within(definition.body()) {
                if matches!(self.names.symbols[occurrence.symbol].kind, SymbolKind::Bool | SymbolKind::Variable) {
                    return true;
                }

                if seen.insert(occurrence.symbol) {
                    left.push(occurrence.symbol);
                }
            }
        }

        false
    }

    // Compiles the functions these consts and functions use and then them, each after the ones it uses, from a list and not by calls.
    // Each is compiled once; while variables are declared, one that names a variable not declared yet waits.
    fn compile_definitions(&mut self, roots: Vec<usize>) {
        let mut left: Vec<(usize, bool)> = roots.into_iter().rev().map(|symbol| (symbol, false)).collect();
        while let Some((symbol, used_first)) = left.pop() {
            let Some(definition) = self.definitions.get(&symbol).copied() else {
                continue;
            };

            if !used_first {
                if self.visited.insert(symbol) {
                    left.push((symbol, true));
                    let uses = self.index.within(definition.body()).iter().filter(|o| o.symbol != symbol && self.definitions.contains_key(&o.symbol));
                    left.extend(uses.map(|o| (o.symbol, false)).collect::<Vec<_>>());
                }

                continue;
            }

            let Definition::Function(declaration) = definition else {
                if let Definition::Const(declaration) = definition
                    && !declaration.indices.is_empty()
                {
                    self.work_out_entries(symbol, declaration);
                }

                continue;
            };

            let waits = self.declaring && self.index.within(definition.body()).iter().any(|o| match self.names.symbols[o.symbol].kind {
                SymbolKind::Bool | SymbolKind::Variable => !self.declarations.contains_key(&o.symbol),
                SymbolKind::Function => !self.functions.contains_key(&o.symbol),
                _ => false,
            });
            if waits {
                self.visited.remove(&symbol);
                continue;
            }

            self.compile_function(symbol, declaration);
        }
    }

    // Compiles a function on its own: its parameters are the first kept values, in order.
    fn compile_function(&mut self, symbol: usize, declaration: &'a FunctionDeclaration) {
        let (Some(types), Some(kind)) = (self.parameter_types(&declaration.parameters), self.result_kind(&declaration.type_name)) else {
            return;
        };

        let at = std::mem::replace(&mut self.at, declaration.name.span.clone());
        let bounds: Vec<Bound> = (0..).zip(&types).map(|(place, &kind)| Bound::Parameter(place, kind)).collect();
        let bindings = Bindings::new(&declaration.parameters, bounds);
        // A parameter can be any value of its type, so what the function works out is bounded by that.
        self.parameter_bounds = types.iter().map(|&kind| match kind {
            ValueKind::Bool => 1,
            ValueKind::Enum(enumeration) => self.enumerations[enumeration].constants.len().saturating_sub(1) as u128,
            ValueKind::Int | ValueKind::Stage => 1 << 63,
        }).collect();
        let code = self.code_from(&declaration.block, vec![Task::Body(Definition::Function(declaration), bindings, kind)], types.len() as u32);
        let bound = self.largest(&code.steps, code.links());
        self.parameter_bounds.clear();
        self.at = at;
        let reads = code.steps.iter().any(|op| matches!(op, Op::Add(..) | Op::TestVariable(..) | Op::Claim(_) | Op::Stage(..) | Op::Index(..)))
            || code.calls.iter().any(|callee| self.function_reads.get(&(Arc::as_ptr(callee) as usize)).copied().unwrap_or(true));
        let code = Arc::new(code);
        self.function_reads.insert(Arc::as_ptr(&code) as usize, reads);
        self.function_bounds.insert(Arc::as_ptr(&code) as usize, bound);
        // Each function it calls is worked out once in a run, so it counts once.
        let mut callees: Vec<usize> = code.calls.iter().map(|callee| Arc::as_ptr(callee) as usize).collect();
        callees.sort_unstable();
        callees.dedup();
        let cost = callees.iter().fold(code.steps.len(), |cost, callee| cost.saturating_add(self.function_costs.get(callee).copied().unwrap_or(usize::MAX)));
        self.function_costs.insert(Arc::as_ptr(&code) as usize, cost);
        self.functions.insert(symbol, Compiled { code, types, reads });
    }

    // The first statement of a block of a function, then the rest of it.
    fn block_tasks(&mut self, statements: &'a [usize], bindings: Bindings<'a>, function: (ValueKind, usize, bool), skips: &mut Vec<Vec<usize>>, tasks: &mut Vec<Task<'a>>) {
        let [first, rest @ ..] = statements else {
            return;
        };

        let (kind, end, last) = function;
        let mut inner = bindings.clone();
        match &self.tree.statements[*first] {
            Statement::Return(value, _) => {
                self.expect(*value, kind, &bindings);
                tasks.push(written(*value, kind, bindings));
                if !last || !rest.is_empty() {
                    tasks.push(Task::Skip(end));
                }
            }
            Statement::Local(declaration) => {
                let name = &declaration.name;
                if bindings.get(&name.text).is_some() {
                    self.errors.push(duplicate("name", name));
                }

                // A const of an unknown enum was reported, and so is every use of it.
                if let Some(kind) = self.result_kind(&declaration.type_name) {
                    self.expect(declaration.body, kind, &bindings);
                    // Once a value can change, a const is kept as it is at its line, not worked out again where it is read.
                    // So is one that is more than a number or a name: written in where it is read, a chain of them that read each other would grow at every link.
                    let tree = self.tree;
                    let single = matches!(&tree.expressions[declaration.body].kind, ExpressionKind::Integer(_) | ExpressionKind::Name(Reference { brackets: Brackets::None, .. }));
                    if declaration.changes || self.kept > 0 || !single {
                        let place = self.kept;
                        self.kept += 1;
                        let span = &self.tree.expressions[declaration.body].span;
                        tasks.push(Task::Begin);
                        tasks.extend(kept_tasks(declaration.body, kind, &bindings));
                        tasks.extend([Task::Store(place, span), Task::Join(0)]);
                        inner = inner.with(&name.text, Bound::Kept(place, kind, declaration.changes));
                    } else {
                        // A const that only names another const of its type stands for what that one stands for, so a chain of them is not followed again at every link.
                        let alias = match &tree.expressions[declaration.body].kind {
                            ExpressionKind::Name(reference) => reference.path.alone().and_then(|alone| bindings.get(alone)).filter(|bound| matches!(bound, Bound::Written(_, named, _) if *named == kind)).cloned(),
                            _ => None,
                        };
                        tasks.extend([Task::Begin, written(declaration.body, kind, bindings.clone()), Task::Attempt]);
                        inner = inner.with(&name.text, alias.unwrap_or(Bound::Written(declaration.body, kind, bindings)));
                    }
                }
            }
            Statement::If(condition, then, otherwise) => {
                let (no, after) = (landing(skips), landing(skips));
                tasks.extend([Task::Condition(*condition, bindings.clone(), false), Task::SkipIf(false, no), Task::Block(then, bindings.clone(), kind, end, false)]);
                if !otherwise.is_empty() {
                    tasks.push(Task::Skip(after));
                }

                tasks.extend([Task::Land(no), Task::Block(otherwise, bindings, kind, end, false), Task::Land(after)]);
            }
            Statement::Foreach(parameter, body) => {
                tasks.extend(self.each(parameter, &bindings).into_iter().map(|inner| Task::Block(body, inner, kind, end, false)));
            }
            // A value of its own can change; the story cannot.
            Statement::Assign(reference, arithmetic, value, span)
                if let Some(&Bound::Kept(place, kind, true)) = reference.path.alone().and_then(|name| bindings.get(name)).filter(|_| reference.brackets == Brackets::None) =>
            {
                tasks.push(Task::Begin);
                match arithmetic {
                    None => {
                        self.expect(*value, kind, &bindings);
                        tasks.extend(kept_tasks(*value, kind, &bindings));
                    }
                    Some(_) if kind != ValueKind::Int => {
                        self.errors.push(Diagnostic::error(format!("`+=` and the like take an int, and this value is {}", self.describe(kind)), span.clone(), "not an int"));
                    }
                    Some(arithmetic) => {
                        self.expect(*value, ValueKind::Int, &bindings);
                        tasks.extend([Task::Begin, Task::Emit(Op::Load(1, place)), Task::Begin, Task::Number(*value, bindings.clone(), 1), Task::Combine(*arithmetic, span, false), Task::Join(1)]);
                    }
                }

                tasks.extend([Task::Store(place, span), Task::Join(0)]);
            }
            // A const and a parameter of the function stay as they are.
            Statement::Assign(reference, ..) if let Some(bound) = reference.path.alone().and_then(|name| bindings.get(name)) => {
                let (n, what) = (&reference.path.name.text, self.bound_kind(bound));
                let message = if reference.brackets == Brackets::None { format!("`{n}` is a {what} and cannot be changed") } else { format!("`{n}` is a {what} and takes no arguments") };
                self.errors.push(Diagnostic::error(message, reference.span.clone(), what));
            }
            Statement::Move(Path { name: Name { span, .. }, .. }) | Statement::Assign(.., span) => {
                self.errors.push(Diagnostic::error("a function cannot change the story", span.clone(), "a change").note("it works out a value: use `return`, `if`, `foreach` and values of its own"));
            }
            Statement::Print(..) => {
                self.errors.push(Diagnostic::error("a function cannot print", self.at.clone(), "prints").note("use `print` in a rule, a checkpoint or an ending"));
            }
        }

        tasks.push(Task::Block(rest, inner, kind, end, last));
    }

    fn condition_tasks(&mut self, expression: usize, bindings: Bindings<'a>, operand: bool, skips: &mut Vec<Vec<usize>>, tasks: &mut Vec<Task<'a>>) {
        // `&&` stops at the first part that fails, `||` at the first that holds.
        let mut join = |all: bool, parts: Vec<Task<'a>>| {
            let landing = landing(skips);
            for (i, part) in parts.into_iter().enumerate() {
                if i > 0 {
                    tasks.push(Task::SkipIf(!all, landing));
                }

                tasks.push(part);
            }

            tasks.push(Task::Land(landing));
        };

        let tree = self.tree;
        match &tree.expressions[expression].kind {
            ExpressionKind::Name(reference) => {
                if let Some(found) = self.find(reference, &bindings) {
                    if found.kind() == ValueKind::Bool {
                        return self.found_tasks(found, 1, tasks);
                    }

                    let error = self.wrong_type(found.kind(), ValueKind::Bool, expression);
                    self.errors.push(if operand { binds_first(error) } else { error });
                }
            }
            ExpressionKind::Compare(operator, left, right) => self.compare(*left, *operator, *right, bindings, tasks),
            ExpressionKind::Not(inner) => tasks.extend([Task::Condition(*inner, bindings, true), Task::Emit(Op::Flip)]),
            ExpressionKind::And(parts) => join(true, parts.iter().map(|&part| Task::Condition(part, bindings.clone(), false)).collect()),
            ExpressionKind::Or(parts) => join(false, parts.iter().map(|&part| Task::Condition(part, bindings.clone(), false)).collect()),
            ExpressionKind::Fold(fold @ (Fold::All | Fold::Any), parameter, body) => {
                let parts = self.each(parameter, &bindings).into_iter().map(|inner| Task::Condition(*body, inner, false)).collect();
                join(*fold == Fold::All, parts);
            }
            // A claim with a condition of its own: the condition goes into steps of its own, on top of these, and then the claim is read here.
            ExpressionKind::Invariably(condition) | ExpressionKind::Possibly(condition) | ExpressionKind::Inevitably(condition) | ExpressionKind::Fires(_, Some(condition)) => {
                let shape = match &tree.expressions[expression].kind {
                    ExpressionKind::Invariably(_) => Shape::Invariably,
                    ExpressionKind::Possibly(_) => Shape::Possibly,
                    ExpressionKind::Inevitably(_) => Shape::Inevitably,
                    ExpressionKind::Fires(reference, _) => Shape::FiresThen(self.fired(reference, &bindings)),
                    _ => unreachable!("only these claims have a condition"),
                };
                let span = &tree.expressions[expression].span;
                tasks.extend([Task::ClaimOpen, Task::Condition(*condition, bindings, false), Task::ClaimClose(shape, span)]);
            }
            // A claim about firing whose instance a value of the state picks fails where working that value out fails; the others cannot fail.
            claim @ (ExpressionKind::Ends(_) | ExpressionKind::Fires(..)) => {
                let found = self.claim(claim, &bindings);
                let place = (self.variables.len() + found) as u32;
                if let Claim::Fires(Fired::Picked(_)) = self.claims.items[found] {
                    tasks.push(Task::ClaimRead(place, &tree.expressions[expression].span));
                } else {
                    tasks.push(Task::Emit(Op::TestVariable(place, Operator::Equal, 1)));
                }
            }
            _ => {
                let error = self.wrong_type(ValueKind::Int, ValueKind::Bool, expression);
                self.errors.push(if operand { binds_first(error) } else { error });
                tasks.push(Task::Number(expression, bindings, 1));
            }
        }
    }

    fn number_tasks(&mut self, expression: usize, bindings: Bindings<'a>, times: i64, tasks: &mut Vec<Task<'a>>) {
        let tree = self.tree;
        let span = &tree.expressions[expression].span;
        // An argument can be a constant in one use and not in the next.
        let certain = || !bindings.written();
        match &tree.expressions[expression].kind {
            ExpressionKind::Integer(n) => tasks.push(Task::Emit(Op::AddConstant(times * n))),
            ExpressionKind::Name(reference) => {
                if let Some(found) = self.find(reference, &bindings) {
                    if found.kind() == ValueKind::Int {
                        return self.found_tasks(found, times, tasks);
                    }

                    let error = self.wrong_type(found.kind(), ValueKind::Int, expression);
                    self.errors.push(error);
                }
            }
            ExpressionKind::Negate(inner) => tasks.push(Task::Number(*inner, bindings, -times)),
            ExpressionKind::Arithmetic(sign @ (Arithmetic::Add | Arithmetic::Subtract), left, right) => {
                let right_times = if *sign == Arithmetic::Add { times } else { -times };
                tasks.extend([Task::Number(*left, bindings.clone(), times), Task::Number(*right, bindings, right_times)]);
            }
            ExpressionKind::Arithmetic(arithmetic, left, right) => {
                let certain = certain();
                tasks.extend([Task::Begin, Task::Number(*left, bindings.clone(), 1), Task::Begin, Task::Number(*right, bindings, 1)]);
                tasks.extend([Task::Combine(*arithmetic, span, certain), Task::Join(times)]);
            }
            ExpressionKind::Clamp(bounded, parts) => {
                tasks.extend(parts.iter().flat_map(|&part| [Task::Begin, Task::Number(part, bindings.clone(), 1)]));
                tasks.extend([Task::Clamp(*bounded, span, certain()), Task::Join(times)]);
            }
            ExpressionKind::Fold(Fold::Count, parameter, body) => {
                for inner in self.each(parameter, &bindings) {
                    tasks.extend([Task::Emit(Op::Save), Task::Condition(*body, inner, false), Task::Emit(Op::Count(times))]);
                }
            }
            ExpressionKind::Fold(Fold::Sum, parameter, body) => {
                tasks.extend(self.each(parameter, &bindings).into_iter().map(|inner| Task::Number(*body, inner, times)));
            }
            ExpressionKind::Fold(fold @ (Fold::Min | Fold::Max), parameter, body) => {
                let arithmetic = if *fold == Fold::Min { Arithmetic::Min } else { Arithmetic::Max };
                let each = self.each(parameter, &bindings);
                if each.is_empty() {
                    return;
                }

                for (i, inner) in each.into_iter().enumerate() {
                    tasks.extend([Task::Begin, Task::Number(*body, inner, 1)]);
                    if i > 0 {
                        tasks.push(Task::Combine(arithmetic, span, false));
                    }
                }

                tasks.push(Task::Join(times));
            }
            _ => {
                let error = self.wrong_type(ValueKind::Bool, ValueKind::Int, expression);
                self.errors.push(error);
                tasks.push(Task::Condition(expression, bindings, false));
            }
        }
    }

    fn schema(&mut self, reference: &Reference) -> Option<usize> {
        let symbol = self.known(self.names.find_rule(&reference.path))?;
        self.schema_index.get(&symbol).copied()
    }

    // `==` and `!=` compare two ints, two bools, two values of one enum, or `stage` with a stage; ordering compares only ints.
    fn compare(&mut self, left: usize, operator: Operator, right: usize, bindings: Bindings<'a>, tasks: &mut Vec<Task<'a>>) {
        let tree = self.tree;
        let span = tree.expressions[left].span.start..tree.expressions[right].span.end;
        match tree.stage_test(operator, left, right) {
            Some(Ok(path)) => {
                if self.not_fixed("bool", &span) {
                    return;
                }

                if let Some(stage) = self.stage(path) {
                    tasks.push(Task::Emit(Op::Stage(stage as u32, operator == Operator::Equal)));
                }

                return;
            }
            Some(Err(())) => return self.errors.push(Diagnostic::error("`stage` compares only with the name of a stage, by `==` or `!=`", span, "here")),
            None => {}
        }

        let kinds = [left, right].map(|side| self.kind(side, &bindings));
        // The steps are of no use after a mistake here, but a side that is more than a name can hold others.
        let longer: Vec<Task> = [left, right]
            .into_iter()
            .zip(kinds)
            .filter(|(side, kind)| self.name_of(*side).is_none() && *kind == Some(ValueKind::Int))
            .map(|(side, _)| Task::Number(side, bindings.clone(), 1))
            .collect();
        let [Some(a), Some(b)] = kinds else {
            return tasks.extend(longer);
        };

        if a != b {
            // A bool beside another type is most often a comparison that was meant to stand inside.
            let error = match [(a, left, b), (b, right, a)].into_iter().find(|(kind, ..)| *kind == ValueKind::Bool) {
                Some((_, side, other)) => {
                    let (place, other) = (tree.expressions[side].span.clone(), self.describe(other));
                    match self.name_of(side) {
                        Some(name) => {
                            let name = &name.path.name.text;
                            Diagnostic::error(format!("`{name}` is a bool and cannot be compared with {other}"), place, "bool").note(format!("use it as a condition: `{name}` or `!{name}`"))
                        }
                        None => binds_first(Diagnostic::error(format!("a condition cannot be compared with {other}"), place, "this is a condition")),
                    }
                }
                None => Diagnostic::error(format!("cannot compare {} with {}", self.describe(a), self.describe(b)), span, "different types"),
            };
            self.errors.push(error);
            return tasks.extend(longer);
        }

        if a != ValueKind::Int && !matches!(operator, Operator::Equal | Operator::NotEqual) {
            let what = if a == ValueKind::Bool { "bools" } else { "enums" };
            self.errors.push(Diagnostic::error(format!("{what} can only be compared with `==` or `!=`"), span, "here"));
            return;
        }

        if a == ValueKind::Bool {
            // Each side counts 1 if it holds, and their difference is compared with 0.
            let counted = |side: usize, times: i64, bindings: Bindings<'a>| [Task::Emit(Op::Save), Task::Condition(side, bindings, false), Task::Emit(Op::Count(times))];
            tasks.push(Task::Open);
            tasks.extend(counted(left, 1, bindings.clone()));
            tasks.extend(counted(right, -1, bindings));
            return tasks.push(Task::Close(operator));
        }

        // `left - right` is compared with 0.
        tasks.extend([Task::Open, Task::Value(left, bindings.clone(), 1), Task::Value(right, bindings, -1), Task::Close(operator)]);
    }

    // An assertion as a row of claims, each `!`, `&&` and `||` after what it applies to.
    fn checks(&mut self, claim: usize, out: &mut Assertions) -> Vec<Check> {
        enum Task {
            Claim(usize),
            Done(Check),
        }

        let tree = self.tree;
        let (mut checks, mut left) = (Vec::new(), vec![Task::Claim(claim)]);
        while let Some(task) = left.pop() {
            let claim = match task {
                Task::Claim(claim) => &tree.expressions[claim],
                Task::Done(check) => {
                    checks.push(check);
                    continue;
                }
            };

            let (after, inside): (Check, &[usize]) = match &claim.kind {
                ExpressionKind::Invariably(condition) => {
                    out.invariably.push(self.condition(*condition, &Bindings::default()));
                    (Check::Invariably(out.invariably.len() - 1), &[])
                }
                ExpressionKind::Possibly(condition) => {
                    out.possibly.push(self.condition(*condition, &Bindings::default()));
                    (Check::Possibly(out.possibly.len() - 1), &[])
                }
                ExpressionKind::Inevitably(_) => (Check::Inevitably(self.claim(&claim.kind, &Bindings::default())), &[]),
                // On its own it would ask only about the start.
                ExpressionKind::Ends(_) | ExpressionKind::Fires(..) => {
                    self.claim(&claim.kind, &Bindings::default());
                    let error = Diagnostic::error("this asks about the state it is asked in, so it needs a claim around it", claim.span.clone(), "the start only");
                    self.errors.push(error.note("write it inside `invariably`, `possibly` or `inevitably`, as in `possibly(ends(escape))`"));
                    (Check::And(0), &[])
                }
                ExpressionKind::Not(inner) => (Check::Not, std::slice::from_ref(inner)),
                ExpressionKind::And(parts) => (Check::And(parts.len()), parts),
                ExpressionKind::Or(parts) => (Check::Or(parts.len()), parts),
                _ => {
                    self.errors.push(not_a_claim(&claim.span));
                    (Check::And(0), &[])
                }
            };

            left.push(Task::Done(after));
            left.extend(inside.iter().rev().map(|&part| Task::Claim(part)));
        }

        checks
    }

    // The place in `claims` of a claim inside a condition, after the places of the claims inside it.
    fn claim(&mut self, claim: &'a ExpressionKind, bindings: &Bindings<'a>) -> usize {
        let nested = |g: &mut Self, condition: usize| {
            let code = g.condition(condition, bindings);
            g.nested.place(code)
        };
        let found = match claim {
            ExpressionKind::Ends(None) => Claim::Ends(None),
            ExpressionKind::Ends(Some(reference)) => {
                let symbol = self.known(self.names.find(&reference.path, &[Space::Ending], "ending"));
                Claim::Ends(Some(symbol.and_then(|symbol| self.ending_index.get(&symbol)).copied().unwrap_or(0)))
            }
            ExpressionKind::Fires(reference, None) => Claim::Fires(self.fired(reference, bindings)),
            ExpressionKind::Fires(reference, Some(condition)) => {
                let fired = self.fired(reference, bindings);
                Claim::FiresThen(fired, nested(self, *condition))
            }
            ExpressionKind::Invariably(condition) => Claim::Invariably(nested(self, *condition)),
            ExpressionKind::Possibly(condition) => Claim::Possibly(nested(self, *condition)),
            ExpressionKind::Inevitably(condition) => Claim::Inevitably(nested(self, *condition)),
            _ => unreachable!("only claims are claims"),
        };
        self.claims.place(found)
    }

    // The rule that a claim names: every instance of it; with constants, that instance; with indexes that follow the state, the one they name in each state.
    fn fired(&mut self, reference: &'a Reference, bindings: &Bindings<'a>) -> Fired {
        let Some(schema) = self.schema(reference) else {
            return Fired::Schema(0);
        };

        if reference.brackets != Brackets::Square {
            return Fired::Schema(schema);
        }

        // The instance is picked by a value of the state; a claim is known only once the search is done, so it cannot pick one.
        let tree = self.tree;
        let mut left: Vec<usize> = reference.arguments.clone();
        while let Some(at) = left.pop() {
            match &tree.expressions[at].kind {
                ExpressionKind::Invariably(_) | ExpressionKind::Possibly(_) | ExpressionKind::Inevitably(_) | ExpressionKind::Ends(_) | ExpressionKind::Fires(..) => {
                    let error = Diagnostic::error("a claim cannot pick the instance of `fires`", tree.expressions[at].span.clone(), "a claim");
                    self.errors.push(error.note("the instance is picked by a value of the state: put the claim around `fires` instead"));
                    return Fired::Schema(schema);
                }
                ExpressionKind::Name(inner) => left.extend(&inner.arguments),
                ExpressionKind::Negate(inner) | ExpressionKind::Not(inner) => left.push(*inner),
                ExpressionKind::Arithmetic(_, a, b) | ExpressionKind::Compare(_, a, b) => left.extend([*a, *b]),
                ExpressionKind::And(parts) | ExpressionKind::Or(parts) => left.extend(parts),
                ExpressionKind::Clamp(_, parts) => left.extend(parts),
                ExpressionKind::Fold(_, _, body) => left.push(*body),
                ExpressionKind::Integer(_) => {}
            }
        }

        let types = self.schemas[schema].types.clone();
        let Some(chosen) = self.arguments(reference, &types, bindings) else {
            return Fired::Schema(schema);
        };

        let constants: Option<Vec<usize>> = chosen.iter().map(|chosen| if let Chosen::Constant(constant) = chosen { Some(*constant) } else { None }).collect();
        if let Some(constants) = constants {
            return self.schemas[schema].instances.get(&constants).copied().map_or(Fired::Schema(schema), Fired::Instance);
        }

        // The place of the instance in `rules`: the positions of the indexes, the first the most significant.
        let sizes: Vec<usize> = types.iter().map(|&enumeration| self.enumerations[enumeration].constants.len()).collect();
        let (mut tasks, mut stride) = (Vec::new(), 1usize);
        for (&argument, &size) in reference.arguments.iter().zip(&sizes).rev() {
            tasks.push(Task::Value(argument, bindings.clone(), stride as i64));
            stride = stride.saturating_mul(size);
        }

        if !self.grow(stride.saturating_mul(std::mem::size_of::<usize>())) {
            return Fired::Schema(schema);
        }

        let code = self.code(&reference.span, tasks);
        let mut rules = Vec::with_capacity(stride);
        for place in 0..stride {
            let (mut rest, mut constants) = (place, vec![0; types.len()]);
            for (at, &enumeration) in types.iter().enumerate().rev() {
                constants[at] = self.enumerations[enumeration].constants[rest % sizes[at]];
                rest /= sizes[at];
            }

            rules.push(self.schemas[schema].instances.get(&constants).copied().unwrap_or(0));
        }

        self.picks.push(Pick { code, rules });
        Fired::Picked(self.picks.len() - 1)
    }

    // A counter the grounder adds for a rule; its declaration is the rule's name.
    fn hidden(&mut self, name: String, max: i64, rule: &Span) -> usize {
        self.variables.push(Variable { name, kind: ValueKind::Int, hidden: true, min: 0, max, initial: 0, clamp: false, declaration: rule.clone() });
        self.variables.len() - 1
    }

    // Grounds every const and function once on its own, so a mistake in one that nothing uses is reported too.
    fn check_definitions(&mut self, loaded: &'a Loaded) {
        self.checking = true;
        for definition in loaded.items().filter_map(|item| Definition::of(&item.kind)) {
            let Definition::Const(declaration) = definition else {
                continue;
            };

            self.at = definition.name().span.clone();
            let Some(kind) = self.result_kind(definition.type_name()) else {
                continue;
            };

            for value in values_of(declaration.body, &declaration.entries) {
                self.fixed = Some(self.span(value).clone());
                self.typed(value, kind, &Bindings::default());
                self.fixed = None;
            }
        }

        self.checking = false;
    }

    // The constant after `limit` or `total`; one below 0 is reported and raised to it.
    fn limit(&mut self, written: Option<usize>, word: &str) -> Option<u32> {
        let written = written?;
        let value = self.constant(written, ValueKind::Int)?;
        if value < 0 {
            self.errors.push(Diagnostic::error(format!("`{word}` must be at least 0"), self.tree.expressions[written].span.clone(), format!("this is {value}")));
        }

        Some(value.clamp(0, i64::from(u32::MAX)) as u32)
    }

    fn declare_schemas(&mut self, loaded: &'a Loaded) -> Vec<Schema> {
        let mut schemas = Vec::new();
        for item in loaded.items() {
            let ItemKind::Stage(stage_name, rules) = &item.kind else {
                continue;
            };

            // A second stage with the same name was already reported.
            let Some(&stage) = self.names.declared(stage_name).and_then(|symbol| self.stage_index.get(&symbol)) else {
                continue;
            };

            let stage_label = self.stages[stage].name.clone();
            for written in rules {
                self.at = written.name.span.clone();
                let Some(symbol) = self.names.declared(&written.name) else {
                    continue;
                };

                let limit = self.limit(written.limit, "limit");
                let total = self.limit(written.total, "total").map(|total| self.hidden(format!("total({stage_label}.{})", written.name.text), i64::from(total), &written.name.span));
                let types = self.enum_types(&written.parameters).unwrap_or_default();
                let (mut counters, mut decided) = (HashMap::new(), HashMap::new());
                for arguments in self.combinations(&types) {
                    let instance = format!("{stage_label}.{}", self.instance_name(&written.name.text, &arguments, "[]"));
                    if let Some(limit) = limit {
                        counters.insert(arguments.clone(), self.hidden(format!("limit({instance})"), i64::from(limit), &written.name.span));
                    }

                    if written.optional {
                        decided.insert(arguments.clone(), self.hidden(format!("decided({instance})"), 1, &written.name.span));
                    }
                }

                schemas.push(Schema { name: format!("{stage_label}.{}", written.name.text), span: written.name.span.clone() });
                self.schema_index.insert(symbol, self.schemas.len());
                self.schemas.push(SchemaEntry { stage, written, types, counters, decided, total, instances: HashMap::new() });
            }
        }

        schemas
    }

    fn ground_rules(&mut self) -> Vec<Rule> {
        let mut rules = Vec::new();
        for schema in 0..self.schemas.len() {
            let (stage, written, types) = (self.schemas[schema].stage, self.schemas[schema].written, self.schemas[schema].types.clone());
            // A parameter with an unknown type was reported.
            if types.len() != written.parameters.len() {
                continue;
            }

            self.at = written.name.span.clone();
            for arguments in self.combinations(&types) {
                let bindings = Bindings::constants(&written.parameters, &arguments);
                let mut condition = written.condition.map_or_else(|| Code::new(vec![Op::Constant(true)]), |c| self.condition(c, &bindings));
                let mut changes = self.statements(&written.statements, &bindings, false);
                let mut limit = None;
                if let Some(&counter) = self.schemas[schema].counters.get(&arguments) {
                    limit = Some((counter, self.variables[counter].max));
                    changes.push(Change::Update { variable: counter, arithmetic: Arithmetic::Add, amount: Code::new(vec![Op::AddConstant(1)]), span: written.name.span.clone() });
                }

                // The shared counter is read by every instance, so it is a condition of each, not a `limit` of its own.
                if let Some(total) = self.schemas[schema].total {
                    let most = self.variables[total].max;
                    put_first(&mut condition, [Op::TestVariable(total as u32, Operator::Less, most)]);
                    changes.push(Change::Update { variable: total, arithmetic: Arithmetic::Add, amount: Code::new(vec![Op::AddConstant(1)]), span: written.name.span.clone() });
                }

                let name = self.instance_name(&written.name.text, &arguments, "[]");
                if let Some(&decided) = self.schemas[schema].decided.get(&arguments) {
                    let decide = Change::Set { variable: decided, value: Code::new(vec![Op::AddConstant(1)]), span: written.name.span.clone() };
                    // The test comes first, so that a decided one never fails in its condition.
                    put_first(&mut condition, [Op::TestVariable(decided as u32, Operator::Equal, 0)]);
                    changes.push(decide.clone());

                    // Declining has the same condition and only marks the rule as decided.
                    let declined = Rule { name: format!("{name}, declined"), schema, stage, condition: condition.clone(), limit: None, changes: vec![decide], declines: true };
                    let list = if written.fallback { &mut self.stages[stage].fallback } else { &mut self.stages[stage].rules };
                    list.push(rules.len());
                    rules.push(declined);
                }

                let index = rules.len();
                if written.fallback {
                    self.stages[stage].fallback.push(index);
                } else {
                    self.stages[stage].rules.push(index);
                }

                self.schemas[schema].instances.insert(arguments, index);
                rules.push(Rule { name, schema, stage, condition, limit, changes, declines: false });
            }
        }

        rules
    }

    // The statements of a rule, a checkpoint or an ending, with every `if` as skips over the block that is not taken.
    // An ending only looks: nothing in it can change the state.
    fn statements(&mut self, statements: &'a [usize], bindings: &Bindings<'a>, only_looks: bool) -> Vec<Change> {
        let tree = self.tree;
        let mut out = Vec::new();
        let mut left = vec![Step::Block(statements, bindings.clone(), 0)];
        while let Some(step) = left.pop() {
            if !self.grow(STEP) {
                break;
            }

            let (statement, rest, bindings, locals) = match step {
                Step::Block([], ..) => continue,
                Step::Block([first, rest @ ..], bindings, locals) => (&tree.statements[*first], rest, bindings, locals),
                Step::Else(unless, otherwise, bindings, locals) => {
                    if !otherwise.is_empty() {
                        left.extend([Step::Land(out.len()), Step::Block(otherwise, bindings, locals)]);
                        out.push(Change::Skip(0));
                    }

                    land(&mut out, unless);
                    continue;
                }
                Step::Land(skip) => {
                    land(&mut out, skip);
                    continue;
                }
            };

            if let Statement::Local(declaration) = statement {
                let name = &declaration.name;
                if bindings.get(&name.text).is_some() {
                    self.errors.push(duplicate("name", name));
                }

                let Some(kind) = self.result_kind(&declaration.type_name) else {
                    left.push(Step::Block(rest, bindings, locals));
                    continue;
                };

                let place = self.variables.len() + locals;
                if let Some(code) = self.typed(declaration.body, kind, &bindings) {
                    // Any 64-bit number, if it can fail.
                    let largest = self.largest(&code.steps, code.links()).unwrap_or(1 << 63);
                    self.locals.truncate(locals);
                    self.locals.push(largest);
                    out.push(Change::Keep(place, code));
                }

                left.push(Step::Block(rest, bindings.with(&name.text, Bound::Local(place, kind, declaration.changes)), locals + 1));
                continue;
            }

            left.push(Step::Block(rest, bindings.clone(), locals));
            // A value of the block can change; only the story cannot.
            if let Statement::Assign(reference, arithmetic, value, span) = statement
                && let Some(&Bound::Local(place, kind, true)) = reference.path.alone().and_then(|name| bindings.get(name)).filter(|_| reference.brackets == Brackets::None)
            {
                out.extend(self.change_local((place, kind), *arithmetic, *value, span, &bindings));
                continue;
            }

            if only_looks && let Statement::Move(Path { name: Name { span, .. }, .. }) | Statement::Assign(.., span) = statement {
                self.errors.push(Diagnostic::error("an ending cannot change the story", span.clone(), "a change").note("its block only prints and works out values of its own: use `print`, `if`, `foreach` and values of the block"));
                continue;
            }

            match statement {
                Statement::Move(path) => out.extend(self.stage(path).map(Change::Move)),
                Statement::Foreach(parameter, body) => {
                    left.extend(self.each(parameter, &bindings).into_iter().rev().map(|inner| Step::Block(body, inner, locals)));
                }
                Statement::If(condition, then, otherwise) => {
                    let condition = self.condition(*condition, &bindings);
                    left.extend([Step::Else(out.len(), otherwise, bindings.clone(), locals), Step::Block(then, bindings, locals)]);
                    out.push(Change::Unless(condition, 0));
                }
                Statement::Assign(reference, arithmetic, value, span) => self.assign(reference, *arithmetic, *value, span, (&bindings, locals), &mut out),
                Statement::Print(pieces) => {
                    let parts = pieces.iter().filter_map(|piece| match piece {
                        Piece::Text(text) => Some(Part::Text(text.clone())),
                        Piece::Value(value) if self.name_of(*value).is_some_and(Reference::is_stage) => Some(Part::Stage),
                        Piece::Value(value) => {
                            let kind = self.kind(*value, &bindings)?;
                            Some(Part::Value(self.value(*value, kind, &bindings), kind))
                        }
                    });
                    out.push(Change::Print(parts.collect()));
                }
                Statement::Return(_, span) => self.errors.push(Diagnostic::error("`return` stands only in a function", span.clone(), "here")),
                Statement::Local(_) => unreachable!("handled above"),
            }
        }

        out
    }

    // `x = value` or `x += n` for a value of the block, kept in its place after the variables.
    fn change_local(&mut self, (place, kind): (usize, ValueKind), arithmetic: Option<Arithmetic>, value: usize, span: &'a Span, bindings: &Bindings<'a>) -> Option<Change> {
        let code = match arithmetic {
            None => self.typed(value, kind, bindings),
            Some(_) if kind != ValueKind::Int => {
                let n = self.name_of(value).map_or("it", |name| name.path.name.text.as_str()).to_string();
                self.errors.push(Diagnostic::error(format!("`+=` and the like take an int, and this value is {}", self.describe(kind)), span.clone(), "not an int").note(format!("write `{n} = ...;`")));
                None
            }
            Some(arithmetic) => {
                let tasks = vec![Task::Begin, Task::Emit(Op::Add(1, place as u32)), Task::Begin, Task::Number(value, bindings.clone(), 1), Task::Combine(arithmetic, span, false), Task::Join(1)];
                Some(self.code(span, tasks))
            }
        };

        let code = code?;
        // Any 64-bit number, if it can fail; it only grows, so what was read before keeps a bound that holds.
        let largest = self.largest(&code.steps, code.links()).unwrap_or(1 << 63);
        let local = place - self.variables.len();
        if let Some(bound) = self.locals.get_mut(local) {
            *bound = (*bound).max(largest);
        }

        Some(Change::Keep(place, code))
    }

    // `x = value` for any variable, `x += n` and the like for an int.
    // With an index that follows the state, its position is worked out once and kept in the place after the values of the block, and the one variable it names then is changed.
    fn assign(&mut self, reference: &'a Reference, arithmetic: Option<Arithmetic>, value: usize, span: &Span, (bindings, locals): (&Bindings<'a>, usize), out: &mut Vec<Change>) {
        let n = reference.path.name.text.as_str();
        // Its brackets and arguments are checked the same way as where it is read.
        let Some(found) = self.find(reference, bindings) else {
            return;
        };

        let fixed = match (reference.path.alone().and_then(|name| bindings.get(name)), &found) {
            // A const table gives what is written for the constants.
            (Some(Bound::Local(.., false) | Bound::Kept(.., false)), _) | (None, Found::Definition(_, Definition::Const(_), ..) | Found::Written(..) | Found::Tabled(..) | Found::Value(..)) => Some("const"),
            (None, Found::Call(..)) => Some("function"),
            (Some(bound), _) => Some(self.bound_kind(bound)),
            (None, Found::Constant(..)) => Some("constant"),
            (None, Found::Bool(_)) => Some("bool value"),
            _ => None,
        };

        if let Some(what) = fixed {
            self.errors.push(Diagnostic::error(format!("`{n}` is a {what} and cannot be changed"), reference.span.clone(), what));
        }

        if fixed.is_some() {
            return;
        }

        let (variables, declared): (Vec<(Option<Code>, usize)>, ValueKind) = match found {
            Found::Variable(variable, kind) => (vec![(None, variable)], kind),
            Found::Indexed(base, count, kind, around, position) => {
                let positions = self.positions(&position);
                if !self.grow(positions.len().saturating_mul(3 * STEP)) {
                    return;
                }

                let place = self.variables.len() + locals;
                let tasks = self.position_tasks(&position, &around);
                let worked = self.code(&reference.span, tasks);
                self.locals.truncate(locals);
                self.locals.push(count as u128);
                out.push(Change::Keep(place, worked));
                let variables = positions.into_iter().map(|at| (Some(Code::new(vec![Op::TestVariable(place as u32, Operator::Equal, at)])), base + at as usize));
                (variables.collect(), kind)
            }
            _ => return,
        };
        let span = span.clone();
        // A value for one of many variables is worked out once and kept in the place after the position, so each change reads it instead of holding all of it.
        let shared = (variables.len() > 1).then_some(self.variables.len() + locals + 1);
        let change: Box<dyn Fn(usize) -> Change> = match arithmetic {
            None => {
                let Some(value) = self.typed(value, declared, bindings) else {
                    return;
                };

                let value = self.shared_value(value, shared, out);
                Box::new(move |variable| Change::Set { variable, value: value.clone(), span: span.clone() })
            }
            Some(_) if declared != ValueKind::Int => {
                let error = Diagnostic::error(format!("`{n}` is {}; `+=` and the like take an int", self.describe(declared)), span, "not an int").note(format!("write `{n} = ...;`"));
                return self.errors.push(error);
            }
            Some(arithmetic) => {
                // Taking away is adding the negative.
                let (arithmetic, times) = if arithmetic == Arithmetic::Subtract { (Arithmetic::Add, -1) } else { (arithmetic, 1) };
                let amount = self.code(self.span(value), vec![Task::Number(value, bindings.clone(), times)]);
                if matches!(arithmetic, Arithmetic::Divide | Arithmetic::Remainder) && matches!(amount.steps.as_slice(), [Op::AddConstant(0)]) {
                    self.certain(Some(Reason::DivisionByZero), &span, true);
                }

                let amount = self.shared_value(amount, shared, out);
                Box::new(move |variable| Change::Update { variable, arithmetic, amount: amount.clone(), span: span.clone() })
            }
        };

        // Each but the last is skipped unless it is at the position, and ends by going past the rest.
        let (first, last) = (out.len(), variables.len() - 1);
        let end = first + 3 * last + 1;
        for (i, (at, variable)) in variables.into_iter().enumerate() {
            match at {
                Some(at) if i < last => out.extend([Change::Unless(at, first + 3 * (i + 1)), change(variable), Change::Skip(end)]),
                _ => {
                    out.push(change(variable));
                    break;
                }
            }
        }
    }

    // A value kept in `place` before the changes that read it, if it is more than one step; otherwise the value itself.
    fn shared_value(&mut self, code: Code, place: Option<usize>, out: &mut Vec<Change>) -> Code {
        let Some(place) = place.filter(|_| code.steps.len() > 1) else {
            return code;
        };

        // Any 64-bit number, if it can fail.
        let largest = self.largest(&code.steps, code.links()).unwrap_or(1 << 63);
        self.locals.truncate(place - self.variables.len());
        self.locals.push(largest);
        out.push(Change::Keep(place, code));
        Code::new(vec![Op::Add(1, place as u32)])
    }

    // The endings of every loaded file, and the place of each by its symbol.
    fn endings(&mut self, loaded: &'a Loaded) -> Vec<Ending> {
        let items: Vec<(usize, &'a Item)> = loaded.items().filter_map(|item| if let ItemKind::Ending(name, ..) = &item.kind { self.names.declared(name).map(|symbol| (symbol, item)) } else { None }).collect();
        let fallbacks: Vec<&Name> = items.iter().filter_map(|(_, item)| if let ItemKind::Ending(name, .., true) = &item.kind { Some(name) } else { None }).collect();
        for name in fallbacks.iter().skip(1) {
            let error = Diagnostic::error("a story has one fallback ending", name.span.clone(), "another one");
            self.errors.push(error.note(format!("`{}` is the fallback ending already", fallbacks[0].text)));
        }

        let mut out = Vec::new();
        for (symbol, item) in items {
            if let Some(ending) = self.ending(symbol, item) {
                self.ending_index.insert(symbol, out.len());
                out.push(ending);
            }
        }

        out
    }

    fn ending(&mut self, symbol: usize, item: &'a Item) -> Option<Ending> {
        let ItemKind::Ending(name, expression, block, fallback) = &item.kind else {
            return None;
        };

        self.at = name.span.clone();
        let (tree, nothing) = (self.tree, Bindings::default());
        let condition = expression.map_or_else(|| Code::new(vec![Op::Constant(true)]), |e| self.condition(e, &nothing));
        let parts = match expression.map(|e| &tree.expressions[e].kind) {
            Some(ExpressionKind::And(parts)) => parts.iter().map(|&part| (tree.expressions[part].span.clone(), self.condition(part, &nothing))).collect(),
            _ => Vec::new(),
        };
        let report = self.statements(block, &nothing, true);
        Some(Ending { name: self.names.label(symbol), span: name.span.clone(), condition, parts, fallback: *fallback, report })
    }
}

// Where an item is in a list of different ones, after putting it there if it is new.
// A list in the order things are added, each once, with the place of each found by hashing.
struct Interned<T> {
    items: Vec<T>,
    places: HashMap<T, usize>,
}

impl<T> Default for Interned<T> {
    fn default() -> Self {
        Interned { items: Vec::new(), places: HashMap::new() }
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

// Reads a value by a position: a bool into the answer, with the running number left as it was; any other added this many times.
fn read_tasks<'a>(kind: ValueKind, position: Vec<Task<'a>>, read: Task<'a>, times: i64, tasks: &mut Vec<Task<'a>>) {
    if kind == ValueKind::Bool {
        tasks.push(Task::Emit(Op::Save));
        tasks.extend(position);
        tasks.extend([read, Task::Emit(Op::Test(Operator::Equal, 1)), Task::Emit(Op::Count(0))]);
        return;
    }

    tasks.push(Task::Begin);
    tasks.extend(position);
    tasks.extend([read, Task::Join(times)]);
}

// A new place to skip to.
fn landing(skips: &mut Vec<Vec<usize>>) -> usize {
    skips.push(Vec::new());
    skips.len() - 1
}

// The steps of an expression of this type as a number; a bool is 0 or 1: how many of this one condition hold.
fn value_tasks<'a>(expression: usize, kind: ValueKind, bindings: &Bindings<'a>) -> Vec<Task<'a>> {
    match kind {
        ValueKind::Bool => vec![Task::Emit(Op::Save), Task::Condition(expression, bindings.clone(), false), Task::Emit(Op::Count(1))],
        _ => vec![Task::Value(expression, bindings.clone(), 1)],
    }
}

// The steps that leave a value of this type as the running number, with its type checked: a bool as 0 or 1.
fn kept_tasks<'a>(expression: usize, kind: ValueKind, bindings: &Bindings<'a>) -> Vec<Task<'a>> {
    if kind == ValueKind::Int { vec![Task::Number(expression, bindings.clone(), 1)] } else { value_tasks(expression, kind, bindings) }
}

// The steps of a value of this type.
fn written(expression: usize, kind: ValueKind, bindings: Bindings<'_>) -> Task<'_> {
    match kind {
        ValueKind::Bool => Task::Condition(expression, bindings, false),
        ValueKind::Int => Task::Number(expression, bindings, 1),
        ValueKind::Enum(_) | ValueKind::Stage => Task::Value(expression, bindings, 1),
    }
}

fn binds_first(error: Diagnostic) -> Diagnostic {
    error.note("`!` applies before a comparison: write `!(a == b)`, and join comparisons with `&&`")
}

// What a claim with a condition is, while its condition is being compiled.
#[derive(Clone, Copy)]
enum Shape {
    Invariably,
    Possibly,
    Inevitably,
    FiresThen(Fired),
}

// The most steps of a function that is written in where it is called, instead of called.
const INLINE_STEPS: usize = 64;

// The most steps of a kept value whose size is worked out before the search.
const STORED_STEPS: usize = 256;

fn not_a_claim(span: &Span) -> Diagnostic {
    Diagnostic::error("an `assert` is made of claims about the story", span.clone(), "not a claim")
        .note("claims are `invariably(...)`, `possibly(...)` and `inevitably(...)`, joined by `!`, `&&` and `||`; conditions, `ends` and `fires` stand inside them")
}

// The steps of one expression while they are put together.
#[derive(Default)]
struct Steps {
    steps: Vec<Op>,
    places: Vec<(usize, Span)>,
    // Where each number starts that is not finished; one after `begin` starts with a `Save`.
    starts: Vec<usize>,
    // Whether each variable can only be 0 or 1, so that it counts for its own value.
    binary: Rc<Vec<bool>>,
    // The functions the steps call and the tables they read by a position.
    calls: Vec<Arc<Code>>,
    // A step found to read the state, the last time steps were worked out to see whether they make one number.
    read_at: Option<usize>,
    tables: Vec<Arc<[i64]>>,
}

impl Steps {
    // The place of a function among those the steps call.
    fn call(&mut self, code: &Arc<Code>) -> u32 {
        let place = self.calls.iter().position(|known| Arc::ptr_eq(known, code)).unwrap_or_else(|| {
            self.calls.push(code.clone());
            self.calls.len() - 1
        });
        place as u32
    }

    // The place of a table among those the steps read.
    fn table(&mut self, table: &Arc<[i64]>) -> u32 {
        let place = self.tables.iter().position(|known| Arc::ptr_eq(known, table)).unwrap_or_else(|| {
            self.tables.push(table.clone());
            self.tables.len() - 1
        });
        place as u32
    }

    // Adds a step, or puts it together with the ones before it.
    fn emit(&mut self, op: Op) {
        let out = &mut self.steps;
        match (op, out.as_mut_slice()) {
            (Op::AddConstant(more), [.., Op::AddConstant(n)]) if n.checked_add(more).is_some() => *n += more,
            // Counted 0 times, the test only gives its answer, and the number is left as it was.
            (Op::Count(0), [.., Op::Save, test @ (Op::TestVariable(..) | Op::Constant(_))]) => {
                let test = *test;
                out.truncate(out.len() - 2);
                out.push(test);
            }
            // A variable that is only ever 0 or 1 counts for its own value; an int or an enum does not.
            (Op::Count(times), [.., Op::Save, Op::TestVariable(variable, Operator::Equal, 1)]) if self.binary.get(*variable as usize).copied().unwrap_or(false) => {
                let add = Op::Add(times, *variable);
                out.truncate(out.len() - 2);
                out.push(add);
            }
            (Op::Count(times), [.., Op::Save, Op::Constant(on)]) => {
                let add = Op::AddConstant(if *on { times } else { 0 });
                out.truncate(out.len() - 2);
                self.emit(add);
            }
            _ => out.push(op),
        }
    }

    fn begin(&mut self) {
        self.starts.push(self.steps.len());
        self.steps.push(Op::Save);
    }

    // The number that was begun last is finished.
    fn join(&mut self, times: i64) {
        let start = self.starts.pop().unwrap_or(0);
        match scaled(&self.steps[start + 1..], times) {
            Some(sum) => {
                self.steps.truncate(start);
                sum.into_iter().for_each(|op| self.emit(op));
            }
            None => self.steps.push(Op::Join(times)),
        }
    }

    // Makes one number of the last two; the mistake if they are constants that cannot be combined.
    // `fits` says whether steps surely give a number within 64 bits.
    // Keeps the number worked out since the last start; where it may not fit in 64 bits, the step has its place.
    // A long value is taken to be one that may not, so that values kept inside values are not looked through again and again.
    fn store(&mut self, place: u32, span: &Span, fits: &dyn Fn(&[Op], Links) -> bool) {
        let first = self.starts.last().map_or(0, |start| start + 1);
        if self.steps.len() - first > STORED_STEPS || !fits(&self.steps[first..], Links { calls: &self.calls, tables: &self.tables }) {
            self.places.push((self.steps.len(), span.clone()));
        }

        self.steps.push(Op::Store(place));
    }

    fn combine(&mut self, arithmetic: Arithmetic, span: &Span, fits: &dyn Fn(&[Op], Links) -> bool) -> Option<Reason> {
        let second = self.starts.pop().unwrap_or(0);
        let first = self.starts.last().map_or(0, |start| start + 1);
        let (left, right) = (&self.steps[first..second], &self.steps[second + 1..]);
        let sides = (constant(left), constant(right));
        let mut mistake = None;
        let simple = match (sides, arithmetic) {
            ((Some(a), Some(b)), _) => combine(arithmetic, a, b).map_err(|reason| mistake = Some(reason)).ok().map(|n| vec![Op::AddConstant(n)]),
            // Spread over a sum only where the product surely fits, so that it is still checked where it may not.
            ((Some(n), None), Arithmetic::Multiply) => scaled(right, n).filter(|steps| fits(steps, Links { calls: &self.calls, tables: &self.tables })),
            ((None, Some(n)), Arithmetic::Multiply) => scaled(left, n).filter(|steps| fits(steps, Links { calls: &self.calls, tables: &self.tables })),
            ((None, Some(0)), Arithmetic::Divide | Arithmetic::Remainder | Arithmetic::DivideUp | Arithmetic::DivideDown | Arithmetic::DivideNearest) => {
                mistake = Some(Reason::DivisionByZero);
                None
            }
            _ => None,
        };

        match simple {
            Some(steps) => {
                self.steps.truncate(first);
                self.steps.extend(steps);
            }
            None => {
                self.places.push((self.steps.len(), span.clone()));
                self.steps.push(Op::Combine(arithmetic));
            }
        }

        mistake
    }

    // The same for `math.clamp` or `math.wrap` and the last three numbers.
    fn clamp(&mut self, bounded: Bounded, span: &Span) -> Option<Reason> {
        let high = self.starts.pop().unwrap_or(0);
        let low = self.starts.pop().unwrap_or(0);
        let value = self.starts.last().map_or(0, |start| start + 1);
        let parts = [value..low, low + 1..high, high + 1..self.steps.len()].map(|part| constant(&self.steps[part]));
        let mut mistake = None;
        if let [_, Some(low), Some(high)] = parts {
            mistake = bound(bounded, low, low, high).err();
        }

        if let ([Some(n), Some(low), Some(high)], None) = (parts, mistake) {
            self.steps.truncate(value);
            self.steps.push(Op::AddConstant(bound(bounded, n, low, high).unwrap_or(n)));
        } else {
            self.places.push((self.steps.len(), span.clone()));
            self.steps.push(Op::Clamp(bounded));
        }

        mistake
    }

    // The end of a value that was begun only to see whether it fails.
    fn attempt(&mut self) {
        let start = self.starts.pop().unwrap_or(0);
        if self.steps[start..].iter().any(|op| matches!(op, Op::Combine(_) | Op::Clamp(_))) {
            return self.steps.push(Op::Join(0));
        }

        self.steps.truncate(start);
    }

    // The end of a const or a call: if it reads nothing, its steps become its value.
    // A call looks at nothing only if the function reads nothing of the state; the values it gets are kept in these steps.
    fn settle(&mut self, is_bool: bool, reads: &dyn Fn(&Arc<Code>) -> bool) -> Option<i64> {
        let start = if is_bool { self.starts.pop()? } else { self.starts.last()? + 1 };
        // A step that reads the state keeps every number around it from being one; one found before is found again without a walk,
        // so calls nested in each other that read the state cost one walk in all.
        let reads_state = |op: &Op| match *op {
            Op::Call(function, ..) => reads(&self.calls[function as usize]),
            Op::Load(..) | Op::Store(_) => false,
            op => op.looks(),
        };
        if let Some(at) = self.read_at
            && at >= start
            && self.steps.get(at).is_some_and(reads_state)
        {
            return None;
        }

        let body = &self.steps[start..];
        // A kept value read here was put there by these steps, as the values of a function written in are.
        let mut stored = HashSet::new();
        for (at, op) in body.iter().enumerate() {
            let looks = match *op {
                Op::Store(place) => {
                    stored.insert(place);
                    false
                }
                Op::Load(_, place) => !stored.contains(&place),
                op => reads_state(&op),
            };
            if looks {
                if reads_state(op) {
                    self.read_at = Some(start + at);
                }

                return None;
            }
        }

        if body.is_empty() {
            return None;
        }

        // The kept places of nested calls go as deep as the nesting, so they are numbered again from 0 for this run, the values of one call still side by side.
        let mut slots: Vec<u32> = body.iter().flat_map(|op| match *op {
            Op::Store(place) | Op::Load(_, place) => place..place + 1,
            Op::Call(_, first, count) => first..first + count,
            _ => 0..0,
        }).collect();
        slots.sort_unstable();
        slots.dedup();
        let dense: HashMap<u32, u32> = (0..).zip(&slots).map(|(at, &place)| (place, at)).collect();
        let steps: Vec<Op> = body.iter().map(|op| match *op {
            Op::Store(place) => Op::Store(dense[&place]),
            Op::Load(times, place) => Op::Load(times, dense[&place]),
            Op::Call(function, first, count) => Op::Call(function, if count == 0 { 0 } else { dense[&first] }, count),
            Op::SkipIf(when, to) => Op::SkipIf(when, to - start as u32),
            op => op,
        }).collect();
        let (number, answer) = run::<i128>(&steps, Links { calls: &self.calls, tables: &self.tables }, 0, &[]).ok()?;
        self.steps.truncate(start);
        self.places.retain(|(step, _)| *step < start);
        self.steps.push(if is_bool { Op::Constant(answer) } else { Op::AddConstant(number) });
        Some(if is_bool { i64::from(answer) } else { number })
    }

    // Compares the number worked out since its start with 0, in one step where it can be.
    fn close(&mut self, operator: Operator) {
        let start = self.starts.pop().unwrap_or(0);
        let number = |op: &Op| if let Op::AddConstant(n) = op { Some(*n) } else { None };
        let is_sum = self.steps[start..].iter().all(|op| matches!(op, Op::Add(..) | Op::AddConstant(_)));
        let sum = self.steps[start..].iter().filter_map(number).try_fold(0i64, i64::checked_add).filter(|sum| *sum != i64::MIN);
        let (true, Some(sum)) = (is_sum, sum) else {
            return self.steps.push(Op::Test(operator, 0));
        };

        let variables: Vec<Op> = self.steps.drain(start..).filter(|op| number(op).is_none()).collect();
        match variables.as_slice() {
            [] => self.steps.push(Op::Constant(operator.evaluate(sum, 0))),
            [Op::Add(1, variable)] => self.steps.push(Op::TestVariable(*variable, operator, -sum)),
            [Op::Add(-1, variable)] => self.steps.push(Op::TestVariable(*variable, operator.mirrored(), sum)),
            _ => {
                self.steps.extend(variables);
                self.steps.push(Op::Test(operator, -sum));
            }
        }
    }
}

// Puts a test in front of a condition: where it fails, the condition fails without working out the rest.
fn put_first(condition: &mut Code, test: [Op; 1]) {
    let before = 2;
    for op in &mut condition.steps {
        if let Op::SkipIf(_, to) = op {
            *to += before as u32;
        }
    }

    if let Some(places) = &mut condition.places {
        places.steps.iter_mut().for_each(|(step, _)| *step += before);
    }

    let end = (condition.steps.len() + before) as u32;
    condition.steps.splice(0..0, [test[0], Op::SkipIf(false, end)]);
}

fn constant(steps: &[Op]) -> Option<i64> {
    if let [Op::AddConstant(n)] = steps { Some(*n) } else { None }
}

// A sum of variables and constants, this many times; None if it is anything else, or too large.
// A sum longer than this is not spread out, so that a sum that grows step by step is not copied again at every step.
const SCALED_STEPS: usize = 256;

fn scaled(steps: &[Op], times: i64) -> Option<Vec<Op>> {
    if steps.len() > SCALED_STEPS {
        return None;
    }

    let scale = |op: &Op| match op {
        Op::Add(n, variable) => Some(Op::Add(n.checked_mul(times)?, *variable)),
        Op::AddConstant(n) => Some(Op::AddConstant(n.checked_mul(times)?)),
        _ => None,
    };
    steps.iter().map(scale).collect()
}

// Makes the skip at `from` go on after the last change.
fn land(changes: &mut [Change], from: usize) {
    let end = changes.len();
    if let Change::Unless(_, to) | Change::Skip(to) = &mut changes[from] {
        *to = end;
    }
}
