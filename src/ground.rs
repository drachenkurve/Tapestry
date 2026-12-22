use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::diagnostic::Diagnostic;
use crate::lexer::{INT, INT_NOTE};
use crate::model::{Assert, Change, Check, Checkpoint, Code, Model, NamedCondition, Op, Rule, Schema, Stage, State, ValueKind, Variable};
use crate::parse::{
    Assertion, Assignment, ConstBody, Expression, Item, Name, Numeric, Operator, Parameter, Reference, Rule as WrittenRule, RuleKind,
    Span, Statement, Term, Tree, VariableDeclaration, VariableKind,
};

// How many variables, and how many rule instances, conditions and effects in all, one story may ground to.
// Every parameter and index multiplies them, so without a bound a few words could take all the memory.
const VARIABLES: usize = if cfg!(test) { 10_000 } else { 100_000 };
const PARTS: usize = if cfg!(test) { 1_000_000 } else { 20_000_000 };
// What a rule instance or a variable counts for: each holds names and lists of its own.
const INSTANCE: usize = 8;

// Grounded asserts plus the state conditions their `always` and `sometimes` refer to.
#[derive(Default)]
struct Assertions {
    asserts: Vec<Assert>,
    always: Vec<Code>,
    sometimes: Vec<Code>,
}

// Rule and const parameters bound to enum constants, shared by every part inside them.
// The innermost is the first, and each shares the ones around it, so an instance costs one entry however many there are.
#[derive(Clone, Default)]
struct Bindings<'a>(Option<Rc<Binding<'a>>>);

struct Binding<'a> {
    name: &'a str,
    constant: usize,
    around: Bindings<'a>,
}

impl<'a> Bindings<'a> {
    fn new(parameters: &'a [Parameter], constants: impl IntoIterator<Item = usize>) -> Self {
        parameters.iter().zip(constants).fold(Bindings::default(), |around, (parameter, constant)| around.with(parameter, constant))
    }

    fn with(self, parameter: &'a Parameter, constant: usize) -> Self {
        Bindings(Some(Rc::new(Binding { name: &parameter.name.text, constant, around: self })))
    }

    fn get(&self, name: &str) -> Option<usize> {
        let mut next = &self.0;
        while let Some(binding) = next {
            if binding.name == name {
                return Some(binding.constant);
            }

            next = &binding.around.0;
        }

        None
    }
}

// One after another: dropping each inside the one before would overflow the stack in a deep story.
impl Drop for Bindings<'_> {
    fn drop(&mut self) {
        let mut next = self.0.take();
        while let Some(mut binding) = next.and_then(Rc::into_inner) {
            next = binding.around.0.take();
        }
    }
}

// What a name stands for where a value is expected.
enum Found<'a> {
    // The enum, and the position of its constant.
    Constant(usize, usize),
    Variable(usize, ValueKind),
    Bool(bool),
    // A const with its parameters bound to the arguments.
    Const(&'a str, &'a ConstBody, Bindings<'a>),
}

impl Found<'_> {
    fn kind(&self) -> ValueKind {
        match self {
            Found::Constant(enumeration, _) => ValueKind::Enum(*enumeration),
            Found::Variable(_, kind) => *kind,
            Found::Bool(_) | Found::Const(_, ConstBody::Condition(_), _) => ValueKind::Bool,
            Found::Const(_, ConstBody::Number(_), _) => ValueKind::Int,
        }
    }
}

// What is left to do for one grounded expression, the next thing last. Every part inside another waits here, not in a call.
enum Task<'a> {
    // Adds the steps of a condition.
    Condition(usize, Bindings<'a>),
    // Adds the steps that add this many times an int expression, or one term of it, to the running number.
    Number(&'a Numeric, Bindings<'a>, i64),
    Term(&'a Term, Bindings<'a>, i64),
    // The same for a name of any type.
    Name(&'a Reference, Bindings<'a>, i64),
    Emit(Op),
    // The number between these two is compared with 0.
    Open,
    Close(Operator),
    // Goes to the place `Land` marks if the answer so far is this.
    SkipIf(bool, usize),
    Land(usize),
    // The end of a const's body.
    Leave(&'a str),
}

// The same for the statements of one rule or checkpoint.
enum Step<'a> {
    Statement(usize, Bindings<'a>),
    // The end of a `then`, whose `Change::Unless` is at this place.
    Else(usize, &'a [usize], Bindings<'a>),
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

#[derive(Clone, Copy)]
struct ConstEntry<'a> {
    name: &'a str,
    parameters: &'a [Parameter],
    body: &'a ConstBody,
}

struct SchemaEntry<'a> {
    stage: usize,
    written: &'a WrittenRule,
    types: Vec<usize>,
    // Times each grounded instance fired, for `limit` and `times`.
    counters: HashMap<Vec<usize>, usize>,
    // Whether an offer instance was accepted or declined.
    decided: HashMap<Vec<usize>, usize>,
    weight: u32,
}

struct Grounder<'a> {
    tree: &'a Tree,
    enumerations: Vec<Enumeration>,
    enumeration_index: HashMap<String, usize>,
    constants: Vec<Constant>,
    constant_index: HashMap<String, usize>,
    declarations: HashMap<String, Declaration>,
    consts: HashMap<String, ConstEntry<'a>>,
    // Consts that were worked out already, a bool as 0 or 1.
    const_values: HashMap<&'a str, i64>,
    variables: Vec<Variable>,
    stages: Vec<Stage>,
    stage_index: HashMap<String, usize>,
    schemas: Vec<SchemaEntry<'a>>,
    // The consts around the part being grounded; meeting one of them again means it refers to itself.
    expanding: HashSet<&'a str>,
    // While every const is looked through once for mistakes: the ones that are done.
    checked: Option<HashSet<&'a str>>,
    errors: Vec<Diagnostic>,
    // The declaration being grounded, and how many parts there are so far.
    at: Span,
    parts: usize,
    // Set once a bound is passed; from then on nothing more is grounded, and this is the one error reported.
    too_large: Option<Diagnostic>,
}

pub fn ground(items: &[Item], tree: &Tree) -> Result<Model, Vec<Diagnostic>> {
    // A rule or const with parameters is grounded once per instance, so one mistake can be found many times.
    build(items, tree).map_err(|mut errors| {
        let mut seen = HashSet::new();
        errors.retain(|e| seen.insert((e.message.clone(), e.span.clone())));
        errors
    })
}

fn build(items: &[Item], tree: &Tree) -> Result<Model, Vec<Diagnostic>> {
    let mut g = Grounder::new(tree);
    for item in items {
        if let Item::Enum(name, constants) = item {
            g.declare_enum(name, constants);
        }
    }

    for item in items {
        if let Item::Const(declaration) = item
            && !g.taken(&declaration.name)
        {
            let entry = ConstEntry { name: &declaration.name.text, parameters: &declaration.parameters, body: &declaration.body };
            g.consts.insert(declaration.name.text.clone(), entry);
        }
    }

    for item in items {
        match item {
            Item::Variable(declaration) => g.declare_variable(declaration),
            Item::Stage(name, _) => {
                if g.stage_index.contains_key(&name.text) {
                    g.errors.push(duplicate("stage", name));
                    continue;
                }

                g.stage_index.insert(name.text.clone(), g.stages.len());
                g.stages.push(Stage { name: name.text.clone(), span: name.span.clone(), rules: Vec::new(), fallback: Vec::new() });
            }
            _ => {}
        }
    }

    let mut start = None;
    for item in items {
        if let Item::Start(name) = item {
            if start.is_some() {
                g.errors.push(Diagnostic::error("`start` is declared twice", name.span.clone(), "second `start`"));
                continue;
            }

            start = Some(g.stage(name));
        }
    }

    // Counters must exist before any condition can read them through `times`.
    let schemas = g.declare_schemas(items);
    g.check_consts(items);
    let rules = g.ground_rules();
    let endings = g.endings(items);
    let mut assertions = Assertions::default();
    let mut names = HashSet::new();
    for item in items {
        if let Item::Assert(name, assertion) = item {
            if !names.insert(&name.text) {
                g.errors.push(duplicate("assert", name));
                continue;
            }

            g.at = name.span.clone();
            let checks = g.checks(*assertion, &endings, &mut assertions);
            assertions.asserts.push(Assert { name: name.text.clone(), span: name.span.clone(), checks });
        }
    }

    let mut checkpoint_changes = Vec::new();
    for item in items {
        if let Item::Checkpoint(name, statements) = item {
            g.at = name.span.clone();
            checkpoint_changes.push((name, g.statements(statements, &Bindings::default())));
        }
    }

    // Whatever is missing because of it would only show up as more errors.
    if let Some(error) = g.too_large {
        return Err(vec![error]);
    }

    if start.is_none() {
        g.errors.push(Diagnostic::error("missing `start`", 0..0, "here").note("add `start <stage>` to name the first stage"));
    }

    let Some(Some(start)) = start else {
        return Err(g.errors);
    };

    if !g.errors.is_empty() {
        return Err(g.errors);
    }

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
        always: assertions.always,
        sometimes: assertions.sometimes,
        checkpoints: vec![Checkpoint { name: "start".to_string(), state: state.clone() }],
    };

    // A checkpoint starts from the `start` state and applies its effects once.
    let mut errors = Vec::new();
    let mut names = HashSet::from(["start"]);
    for (name, changes) in checkpoint_changes {
        if !names.insert(&name.text) {
            errors.push(duplicate("checkpoint", name));
            continue;
        }

        match model.apply(&changes, &state) {
            Ok(checkpoint_state) => model.checkpoints.push(Checkpoint { name: name.text.clone(), state: checkpoint_state }),
            Err(error) => errors.push(error.diagnostic(&model)),
        }
    }

    if !errors.is_empty() {
        return Err(errors);
    }

    Ok(model)
}

fn duplicate(what: &str, name: &Name) -> Diagnostic {
    Diagnostic::error(format!("{what} `{}` is declared twice", name.text), name.span.clone(), "second declaration")
}

fn unknown(what: &str, name: &Name) -> Diagnostic {
    Diagnostic::error(format!("unknown {what} `{}`", name.text), name.span.clone(), "not declared")
}

impl<'a> Grounder<'a> {
    fn new(tree: &'a Tree) -> Self {
        Grounder {
            tree,
            enumerations: Vec::new(),
            enumeration_index: HashMap::new(),
            constants: Vec::new(),
            constant_index: HashMap::new(),
            declarations: HashMap::new(),
            consts: HashMap::new(),
            const_values: HashMap::new(),
            variables: Vec::new(),
            stages: Vec::new(),
            stage_index: HashMap::new(),
            schemas: Vec::new(),
            expanding: HashSet::new(),
            checked: None,
            errors: Vec::new(),
            at: 0..0,
            parts: 0,
            too_large: None,
        }
    }

    // Makes room for `more` parts; false when the story is too large.
    fn grow(&mut self, more: usize) -> bool {
        self.parts = self.parts.saturating_add(more);
        if self.parts > PARTS && self.too_large.is_none() {
            self.too_large = Some(self.too_many(format!("more than {PARTS} rule instances, conditions and effects")));
        }

        self.too_large.is_none()
    }

    fn too_many(&self, label: String) -> Diagnostic {
        Diagnostic::error("the story is too large", self.at.clone(), label).note("every parameter, index and quantifier multiplies the instances; use fewer, or smaller enums")
    }

    // The new variable's index.
    fn add_variable(&mut self, variable: Variable) -> usize {
        if self.variables.len() < VARIABLES {
            self.variables.push(variable);
        } else if self.too_large.is_none() {
            self.too_large = Some(self.too_many(format!("more than {VARIABLES} variables, counting one for each `limit` and two for each `offer`")));
        }

        self.variables.len() - 1
    }

    fn declare_enum(&mut self, name: &Name, constants: &[Name]) {
        if self.enumeration_index.contains_key(&name.text) {
            self.errors.push(duplicate("enum", name));
            return;
        }

        let enumeration = self.enumerations.len();
        let mut members = Vec::new();
        for constant in constants {
            if self.constant_index.contains_key(&constant.text) {
                self.errors.push(duplicate("constant", constant));
            } else {
                self.constant_index.insert(constant.text.clone(), self.constants.len());
            }

            // A duplicate still belongs to its enum, so that no enum is ever empty.
            members.push(self.constants.len());
            self.constants.push(Constant { name: constant.text.clone(), enumeration, position: members.len() - 1 });
        }

        self.enumeration_index.insert(name.text.clone(), enumeration);
        self.enumerations.push(Enumeration { name: name.text.clone(), constants: members });
    }

    // Variables and consts share one namespace.
    fn taken(&mut self, name: &Name) -> bool {
        let hit = self.declarations.contains_key(&name.text) || self.consts.contains_key(&name.text);
        if hit {
            self.errors.push(duplicate("name", name));
        }

        hit
    }

    fn declare_variable(&mut self, declaration: &'a VariableDeclaration) {
        let name = &declaration.name;
        self.at = name.span.clone();
        if self.taken(name) {
            return;
        }

        let indices: Vec<usize> = declaration.indices.iter().filter_map(|t| self.enumeration_of(t)).collect();
        // A wrong range or start value is reported, but the variable is still declared so its uses are not reported as unknown.
        let (kind, min, max, initial, clamp) = match &declaration.kind {
            VariableKind::Bool(initial) => {
                let on = self.constant_bool(*initial, &declaration.initial_span).unwrap_or(false);
                (ValueKind::Bool, 0, 1, i64::from(on), false)
            }
            VariableKind::Int { min, max, initial, clamp } => {
                let numbers = (self.constant_number(min), self.constant_number(max), self.constant_number(initial));
                if let (Some(min), Some(max), Some(initial)) = numbers {
                    if min > max {
                        self.errors.push(Diagnostic::error(format!("range of `{}` is empty", name.text), name.span.clone(), "min is above max"));
                    } else if initial < min || initial > max {
                        self.errors.push(Diagnostic::error(format!("start value of `{}` is outside {min}..{max}", name.text), declaration.initial_span.clone(), "out of range"));
                    }
                }

                (ValueKind::Int, numbers.0.unwrap_or(0), numbers.1.unwrap_or(0), numbers.2.unwrap_or(0), *clamp)
            }
            VariableKind::Enum { type_name, initial } => {
                let Some(enumeration) = self.enumeration_of(type_name) else {
                    return;
                };

                let position = match self.constant_index.get(&initial.text) {
                    Some(&c) if self.constants[c].enumeration == enumeration => self.constants[c].position,
                    Some(_) => {
                        self.errors.push(self.not_a(initial, enumeration));
                        0
                    }
                    None => {
                        self.errors.push(unknown("constant", initial));
                        0
                    }
                };

                let size = self.enumerations[enumeration].constants.len();
                (ValueKind::Enum(enumeration), 0, size as i64 - 1, position as i64, false)
            }
        };

        self.declarations.insert(name.text.clone(), Declaration { base: self.variables.len(), indices: indices.clone(), kind });
        for arguments in self.combinations(&indices) {
            let instance = self.instance_name(&name.text, &arguments, "[]");
            self.add_variable(Variable { name: instance, kind, hidden: false, min, max, initial, clamp, declaration: name.span.clone() });
        }
    }

    fn enumeration_of(&mut self, name: &Name) -> Option<usize> {
        let index = self.enumeration_index.get(&name.text).copied();
        if index.is_none() {
            self.errors.push(unknown("enum", name));
        }

        index
    }

    fn parameter_types(&mut self, parameters: &[Parameter]) -> Vec<usize> {
        for (i, parameter) in parameters.iter().enumerate() {
            if parameters[..i].iter().any(|p| p.name.text == parameter.name.text) {
                self.errors.push(duplicate("parameter", &parameter.name));
            }
        }

        parameters.iter().filter_map(|p| self.enumeration_of(&p.type_name)).collect()
    }

    fn stage(&mut self, name: &Name) -> Option<usize> {
        let index = self.stage_index.get(&name.text).copied();
        if index.is_none() {
            self.errors.push(unknown("stage", name));
        }

        index
    }

    // Every combination of constants for the given enums, first enum slowest; none when that is too many.
    fn combinations(&mut self, enumerations: &[usize]) -> Vec<Vec<usize>> {
        let count = enumerations.iter().fold(1usize, |n, &e| n.saturating_mul(self.enumerations[e].constants.len()));
        if !self.grow(count.saturating_mul(INSTANCE)) {
            return Vec::new();
        }

        let mut out = vec![Vec::new()];
        for &enumeration in enumerations {
            out = out
                .iter()
                .flat_map(|prefix| self.enumerations[enumeration].constants.iter().map(move |&c| [prefix.clone(), vec![c]].concat()))
                .collect();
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
        }
    }

    fn not_a(&self, name: &Name, enumeration: usize) -> Diagnostic {
        Diagnostic::error(format!("`{}` is not a `{}`", name.text, self.enumerations[enumeration].name), name.span.clone(), "wrong type")
    }

    // Arguments as constants, checked against the expected enums.
    fn arguments(&mut self, reference: &Reference, enumerations: &[usize], bindings: &Bindings<'a>) -> Option<Vec<usize>> {
        if reference.arguments.len() != enumerations.len() {
            self.errors.push(Diagnostic::error(
                format!("`{}` takes {} argument(s), got {}", reference.name.text, enumerations.len(), reference.arguments.len()),
                reference.span.clone(),
                "wrong number of arguments",
            ));
            return None;
        }

        let mut out = Vec::new();
        for (argument, &enumeration) in reference.arguments.iter().zip(enumerations) {
            let Some(constant) = bindings.get(&argument.text).or_else(|| self.constant_index.get(&argument.text).copied()) else {
                self.errors.push(unknown("name", argument));
                return None;
            };

            if self.constants[constant].enumeration != enumeration {
                self.errors.push(self.not_a(argument, enumeration));
                return None;
            }

            out.push(constant);
        }

        Some(out)
    }

    fn reject_stage_prefix(&mut self, reference: &Reference) -> bool {
        if let Some(stage) = &reference.stage {
            self.errors.push(Diagnostic::error("a stage prefix is only allowed inside `times(...)` and `fires(...)`", stage.span.clone(), "here"));
            return true;
        }

        false
    }

    // A declared variable as its index and kind.
    fn variable(&mut self, reference: &Reference, bindings: &Bindings<'a>) -> Option<(usize, ValueKind)> {
        let declaration = self.declarations.get(&reference.name.text)?;
        let (base, indices, kind) = (declaration.base, declaration.indices.clone(), declaration.kind);
        let arguments = self.arguments(reference, &indices, bindings)?;
        let mut offset = 0;
        for (&enumeration, &constant) in indices.iter().zip(&arguments) {
            offset = offset * self.enumerations[enumeration].constants.len() + self.constants[constant].position;
        }

        Some((base + offset, kind))
    }

    // What a name means where a value is expected: a parameter, a variable, a const, an enum constant, or `true` and `false`, the first that fits.
    // A parameter hides everything declared outside, as in C++.
    fn find(&mut self, reference: &Reference, bindings: &Bindings<'a>) -> Option<Found<'a>> {
        if self.reject_stage_prefix(reference) {
            return None;
        }

        if reference.is_stage() {
            self.errors.push(Diagnostic::error("`stage` is not a value of its own", reference.span.clone(), "the current stage").note("compare it, as in `stage == <name>`"));
            return None;
        }

        let n = reference.name.text.as_str();
        if let Some(constant) = bindings.get(n) {
            if !reference.arguments.is_empty() {
                self.errors.push(Diagnostic::error(format!("`{n}` is a parameter and takes no arguments"), reference.span.clone(), "here"));
                return None;
            }

            let c = &self.constants[constant];
            return Some(Found::Constant(c.enumeration, c.position));
        }

        if self.declarations.contains_key(n) {
            if !reference.arguments.is_empty() && !reference.indexed {
                self.errors.push(Diagnostic::error(format!("`{n}` is a variable; index it with `[ ]`"), reference.span.clone(), "use `[ ]`")
                    .note(format!("write `{n}[{}]`", reference.arguments.iter().map(|a| a.text.as_str()).collect::<Vec<_>>().join(", "))));
                return None;
            }

            let (variable, kind) = self.variable(reference, bindings)?;
            return Some(Found::Variable(variable, kind));
        }

        if let Some(&entry) = self.consts.get(n) {
            if reference.indexed {
                self.errors.push(Diagnostic::error(format!("`{n}` is a const; call it with `( )`"), reference.span.clone(), "use `( )`"));
                return None;
            }

            if self.expanding.contains(n) {
                self.errors.push(Diagnostic::error(format!("const `{n}` refers to itself"), reference.span.clone(), "recursive use"));
                return None;
            }

            let types = self.parameter_types(entry.parameters);
            if types.len() != entry.parameters.len() {
                return None;
            }

            let arguments = self.arguments(reference, &types, bindings)?;
            return Some(Found::Const(entry.name, entry.body, Bindings::new(entry.parameters, arguments)));
        }

        if let Some(&constant) = self.constant_index.get(n)
            && reference.arguments.is_empty()
        {
            let c = &self.constants[constant];
            return Some(Found::Constant(c.enumeration, c.position));
        }

        if let ("true" | "false", true) = (n, reference.arguments.is_empty()) {
            return Some(Found::Bool(n == "true"));
        }

        self.errors.push(unknown("name", &reference.name));
        None
    }

    // `name` is None for an expression longer than one name.
    fn wrong_type(&mut self, found: ValueKind, wanted: ValueKind, span: &Span, name: Option<&str>) {
        let subject = name.map_or_else(|| "this expression".to_string(), |n| format!("`{n}`"));
        let mut error = Diagnostic::error(format!("{subject} is {}, not {}", self.describe(found), self.describe(wanted)), span.clone(), "wrong type");
        if let (ValueKind::Bool, Some(name)) = (wanted, name) {
            let example = match found {
                ValueKind::Enum(enumeration) => format!("{name} == {}", self.constants[self.enumerations[enumeration].constants[0]].name),
                _ => format!("{name} >= 1"),
            };

            error = error.note(format!("compare it, for example `{example}`"));
        }

        self.errors.push(error);
    }

    // The bindings with the parameter bound, once per constant of its enum; none when that is too many.
    fn each(&mut self, parameter: &'a Parameter, bindings: &Bindings<'a>) -> Vec<Bindings<'a>> {
        let Some(enumeration) = self.enumeration_of(&parameter.type_name) else {
            return Vec::new();
        };

        if !self.grow(self.enumerations[enumeration].constants.len()) {
            return Vec::new();
        }

        self.enumerations[enumeration].constants.iter().map(|&constant| bindings.clone().with(parameter, constant)).collect()
    }

    fn condition(&mut self, expression: usize, bindings: &Bindings<'a>) -> Code {
        self.code([Task::Condition(expression, bindings.clone())])
    }

    fn number(&mut self, numeric: &'a Numeric, bindings: &Bindings<'a>) -> Code {
        self.code([Task::Number(numeric, bindings.clone(), 1)])
    }

    // Grounds one expression. After a mistake the steps mean nothing, but going on finds the mistakes in the rest too.
    fn code(&mut self, first: impl IntoIterator<Item = Task<'a>>) -> Code {
        let mut out: Vec<Op> = Vec::new();
        // Where each open number starts, and the skips that wait for each landing place.
        let (mut starts, mut skips): (Vec<usize>, Vec<Vec<usize>>) = (Vec::new(), Vec::new());
        let mut inside: Vec<Task> = first.into_iter().collect();
        let mut left: Vec<Task> = Vec::new();
        loop {
            left.extend(inside.drain(..).rev());
            let Some(task) = left.pop() else {
                break;
            };

            if !self.grow(1) {
                self.expanding.clear();
                break;
            }

            match task {
                Task::Condition(expression, bindings) => self.condition_tasks(expression, bindings, &mut skips, &mut inside),
                Task::Number(numeric, bindings, times) => inside.extend(numeric.terms.iter().map(|(sign, term)| Task::Term(term, bindings.clone(), times * sign))),
                Task::Term(term, bindings, times) => self.term_tasks(term, bindings, times, &mut inside),
                Task::Name(reference, bindings, times) => {
                    if let Some(found) = self.find(reference, &bindings) {
                        self.found_tasks(found, times, &mut inside);
                    }
                }
                Task::Emit(op) => emit(&mut out, op),
                Task::Open => starts.push(out.len()),
                Task::Close(operator) => close(&mut out, starts.pop().unwrap_or(0), operator),
                Task::SkipIf(when, landing) => {
                    skips[landing].push(out.len());
                    out.push(Op::SkipIf(when, 0));
                }
                Task::Land(landing) => {
                    for skip in std::mem::take(&mut skips[landing]) {
                        if let Op::SkipIf(when, _) = out[skip] {
                            out[skip] = Op::SkipIf(when, out.len() as u32);
                        }
                    }
                }
                Task::Leave(name) => {
                    self.expanding.remove(name);
                    if let Some(checked) = &mut self.checked {
                        checked.insert(name);
                    }
                }
            }
        }

        out.shrink_to_fit();
        Code(out)
    }

    // What `find` found, as a condition when it is a bool, otherwise as `times` its value.
    fn found_tasks(&mut self, found: Found<'a>, times: i64, tasks: &mut Vec<Task<'a>>) {
        match found {
            Found::Bool(on) => tasks.push(Task::Emit(Op::Constant(on))),
            Found::Constant(_, position) => tasks.push(Task::Emit(Op::AddConstant(times * position as i64))),
            Found::Variable(variable, ValueKind::Bool) => tasks.push(Task::Emit(Op::TestVariable(variable as u32, Operator::Equal, 1))),
            Found::Variable(variable, _) => tasks.push(Task::Emit(Op::Add(times, variable as u32))),
            // Its body was looked through already.
            Found::Const(name, ..) if self.checked.as_ref().is_some_and(|checked| checked.contains(name)) => {}
            Found::Const(name, body, bindings) => {
                self.expanding.insert(name);
                tasks.push(match body {
                    ConstBody::Condition(body) => Task::Condition(*body, bindings),
                    ConstBody::Number(body) => Task::Number(body, bindings, times),
                });
                tasks.push(Task::Leave(name));
            }
        }
    }

    fn condition_tasks(&mut self, expression: usize, bindings: Bindings<'a>, skips: &mut Vec<Vec<usize>>, tasks: &mut Vec<Task<'a>>) {
        // `&&` stops at the first part that fails, `||` at the first that holds.
        let mut join = |all: bool, parts: Vec<(usize, Bindings<'a>)>| {
            let landing = skips.len();
            skips.push(Vec::new());
            for (i, (part, bindings)) in parts.into_iter().enumerate() {
                if i > 0 {
                    tasks.push(Task::SkipIf(!all, landing));
                }

                tasks.push(Task::Condition(part, bindings));
            }

            tasks.push(Task::Land(landing));
        };

        let tree = self.tree;
        match &tree.expressions[expression] {
            Expression::Atom(reference) => {
                let Some(found) = self.find(reference, &bindings) else {
                    return;
                };

                if found.kind() != ValueKind::Bool {
                    return self.wrong_type(found.kind(), ValueKind::Bool, &reference.span, Some(&reference.name.text));
                }

                self.found_tasks(found, 1, tasks);
            }
            Expression::Value(numeric) => {
                self.wrong_type(ValueKind::Int, ValueKind::Bool, &numeric.span, None);
                tasks.push(Task::Number(numeric, bindings, 1));
            }
            Expression::Compare(left, operator, right) => self.compare(left, *operator, right, bindings, tasks),
            Expression::Stage(equal, name) => {
                if let Some(stage) = self.stage(name) {
                    tasks.push(Task::Emit(Op::Stage(stage as u32, *equal)));
                }
            }
            Expression::Not(inner) => tasks.extend([Task::Condition(*inner, bindings), Task::Emit(Op::Flip)]),
            Expression::And(parts) => join(true, parts.iter().map(|&part| (part, bindings.clone())).collect()),
            Expression::Or(parts) => join(false, parts.iter().map(|&part| (part, bindings.clone())).collect()),
            Expression::Quantified(all, parameter, body) => join(*all, self.each(parameter, &bindings).into_iter().map(|inner| (*body, inner)).collect()),
        }
    }

    fn term_tasks(&mut self, term: &'a Term, bindings: Bindings<'a>, times: i64, tasks: &mut Vec<Task<'a>>) {
        match term {
            Term::Integer(n) => tasks.push(Task::Emit(Op::AddConstant(times * n))),
            Term::Name(reference) => self.int(reference, &bindings, times, tasks),
            Term::Times(reference) => self.times(reference, &bindings, times, tasks),
            Term::Count(parameter, body) => {
                for inner in self.each(parameter, &bindings) {
                    tasks.extend([Task::Emit(Op::Save), Task::Condition(*body, inner), Task::Emit(Op::Count(times))]);
                }
            }
            Term::Sum(parameter, body) => {
                let body = &self.tree.numerics[*body];
                tasks.extend(self.each(parameter, &bindings).into_iter().map(|inner| Task::Number(body, inner, times)));
            }
        }
    }

    // A name that must be an int.
    fn int(&mut self, reference: &Reference, bindings: &Bindings<'a>, times: i64, tasks: &mut Vec<Task<'a>>) {
        let Some(found) = self.find(reference, bindings) else {
            return;
        };

        if found.kind() != ValueKind::Int {
            return self.wrong_type(found.kind(), ValueKind::Int, &reference.span, Some(&reference.name.text));
        }

        self.found_tasks(found, times, tasks);
    }

    // `times(rule)` reads a rule counter, unless a variable called `times` exists: then it is that variable, indexed.
    fn times(&mut self, reference: &Reference, bindings: &Bindings<'a>, times: i64, tasks: &mut Vec<Task<'a>>) {
        if self.declarations.contains_key("times") && reference.stage.is_none() && reference.arguments.is_empty() {
            let name = Name { text: "times".to_string(), span: reference.span.clone() };
            let as_variable = Reference { stage: None, name, arguments: vec![reference.name.clone()], indexed: true, span: reference.span.clone() };
            return self.int(&as_variable, bindings, times, tasks);
        }

        let n = &reference.name.text;
        let Some(schema) = self.find_schema(reference, "times") else {
            return;
        };

        if self.schemas[schema].counters.is_empty() {
            self.errors.push(Diagnostic::error(format!("rule `{n}` has no `limit`, so `times` cannot read it"), reference.span.clone(), "not counted")
                .note(format!("write `rule {n} limit <N> {{ ... }}`, or make it an `offer rule`")));
            return;
        }

        let types = self.schemas[schema].types.clone();
        let Some(arguments) = self.arguments(reference, &types, bindings) else {
            return;
        };

        if let Some(&counter) = self.schemas[schema].counters.get(&arguments) {
            tasks.push(Task::Emit(Op::Add(times, counter as u32)));
        }
    }

    // `==` and `!=` compare two ints or two values of one enum; ordering compares only ints; bools are never compared.
    fn compare(&mut self, left: &'a Numeric, operator: Operator, right: &'a Numeric, bindings: Bindings<'a>, tasks: &mut Vec<Task<'a>>) {
        // A single name keeps its own type, anything longer must be all ints.
        let mut kinds = Vec::new();
        for side in [left, right] {
            match side.as_name() {
                Some(reference) => kinds.extend(self.find(reference, &bindings).map(|found| found.kind())),
                None => kinds.push(ValueKind::Int),
            }
        }

        // The steps are of no use after a mistake here, but a longer side can hold others.
        let longer = [left, right].into_iter().filter(|side| side.as_name().is_none()).map(|side| Task::Number(side, bindings.clone(), 1));
        let &[a, b] = kinds.as_slice() else {
            return tasks.extend(longer);
        };

        let span = left.span.start..right.span.end;
        for (side, numeric) in [(a, left), (b, right)] {
            if side == ValueKind::Bool {
                let name = numeric.as_name().map_or("this", |r| r.name.text.as_str());
                self.errors.push(Diagnostic::error(format!("`{name}` is a bool and cannot be compared"), numeric.span.clone(), "bool").note(format!("use it as a condition: `{name}` or `!{name}`")));
                return tasks.extend(longer);
            }
        }

        if a != b {
            self.errors.push(Diagnostic::error(format!("cannot compare {} with {}", self.describe(a), self.describe(b)), span, "different types"));
            return tasks.extend(longer);
        }

        if a != ValueKind::Int && !matches!(operator, Operator::Equal | Operator::NotEqual) {
            self.errors.push(Diagnostic::error("enums can only be compared with `==` or `!=`", span, "here"));
            return;
        }

        // `left - right` is compared with 0.
        let side = |numeric: &'a Numeric, times: i64| match numeric.as_name() {
            Some(reference) => Task::Name(reference, bindings.clone(), times),
            None => Task::Number(numeric, bindings.clone(), times),
        };
        tasks.extend([Task::Open, side(left, 1), side(right, -1), Task::Close(operator)]);
    }

    // The rule a reference names, by its name alone or with a `stage::` prefix.
    fn find_schema(&mut self, reference: &Reference, form: &str) -> Option<usize> {
        let n = &reference.name.text;
        let stage = match &reference.stage {
            Some(name) => Some(self.stage(name)?),
            None => None,
        };

        let hits: Vec<usize> = (0..self.schemas.len())
            .filter(|&i| self.schemas[i].written.name.text == *n && stage.is_none_or(|s| self.schemas[i].stage == s))
            .collect();

        match hits.as_slice() {
            [schema] => Some(*schema),
            [] => {
                self.errors.push(unknown("rule", &reference.name));
                None
            }
            _ => {
                self.errors.push(Diagnostic::error(format!("rule name `{n}` is used in several stages"), reference.span.clone(), "ambiguous")
                    .note(format!("write `{form}(<stage>::{n})`")));
                None
            }
        }
    }

    // An assertion as a row of claims, each `!`, `&&` and `||` after what it applies to.
    fn checks(&mut self, assertion: usize, endings: &[NamedCondition], out: &mut Assertions) -> Vec<Check> {
        enum Task {
            Assertion(usize),
            Done(Check),
        }

        let tree = self.tree;
        let (mut checks, mut left) = (Vec::new(), vec![Task::Assertion(assertion)]);
        while let Some(task) = left.pop() {
            let assertion = match task {
                Task::Assertion(assertion) => &tree.assertions[assertion],
                Task::Done(check) => {
                    checks.push(check);
                    continue;
                }
            };

            let (after, inside): (Check, &[usize]) = match assertion {
                Assertion::Always(condition) => {
                    out.always.push(self.condition(*condition, &Bindings::default()));
                    (Check::Always(out.always.len() - 1), &[])
                }
                Assertion::Sometimes(condition) => {
                    out.sometimes.push(self.condition(*condition, &Bindings::default()));
                    (Check::Sometimes(out.sometimes.len() - 1), &[])
                }
                Assertion::Reachable(reference) => {
                    let found = endings.iter().position(|e| e.name == reference.name.text);
                    if reference.stage.is_some() || !reference.arguments.is_empty() || found.is_none() {
                        self.errors.push(unknown("ending", &reference.name));
                    }

                    (Check::Reachable(found.unwrap_or(0)), &[])
                }
                Assertion::Fires(reference) => {
                    if !reference.arguments.is_empty() {
                        self.errors.push(Diagnostic::error("`fires` names a rule, not one of its instances", reference.span.clone(), "drop the arguments"));
                    }

                    (Check::Fires(self.find_schema(reference, "fires").unwrap_or(0)), &[])
                }
                Assertion::Not(inner) => (Check::Not, std::slice::from_ref(inner)),
                Assertion::And(parts) => (Check::And(parts.len()), parts),
                Assertion::Or(parts) => (Check::Or(parts.len()), parts),
            };

            left.push(Task::Done(after));
            left.extend(inside.iter().rev().map(|&part| Task::Assertion(part)));
        }

        checks
    }

    // A const without parameters that can be worked out now, unless it refers to itself.
    fn constant_named(&mut self, reference: &Reference) -> Result<Option<ConstEntry<'a>>, ()> {
        if !reference.arguments.is_empty() || reference.stage.is_some() {
            return Ok(None);
        }

        let n = reference.name.text.as_str();
        if self.expanding.contains(n) {
            self.errors.push(Diagnostic::error(format!("const `{n}` refers to itself"), reference.span.clone(), "recursive use"));
            return Err(());
        }

        Ok(self.consts.get(n).copied())
    }

    // A numeric expression made only of integers and `const int` names, evaluated now.
    fn constant_number(&mut self, numeric: &'a Numeric) -> Option<i64> {
        // A sum that is being added up; it is the value of `name`, which its place in the sum around it has `times`.
        struct Sum<'a> {
            numeric: &'a Numeric,
            next: usize,
            total: i64,
            name: Option<&'a str>,
            times: i64,
        }

        let mut open = vec![Sum { numeric, next: 0, total: 0, name: None, times: 1 }];
        let fail = |g: &mut Self, error: Option<Diagnostic>| {
            g.errors.extend(error);
            g.expanding.clear();
            None
        };

        while let Some(sum) = open.last_mut() {
            let Some((sign, term)) = sum.numeric.terms.get(sum.next) else {
                let (total, name, times) = (sum.total, sum.name, sum.times);
                if !INT.contains(&total) {
                    let error = Diagnostic::error("number does not fit in an `int`", sum.numeric.span.clone(), format!("this is {total}")).note(INT_NOTE);
                    return fail(self, Some(error));
                }

                if let Some(name) = name {
                    self.expanding.remove(name);
                    self.const_values.insert(name, total);
                }

                open.pop();
                match open.last_mut() {
                    Some(around) => around.total += times * total,
                    None => return Some(total),
                }

                continue;
            };

            sum.next += 1;
            let reference = match term {
                Term::Integer(n) => {
                    sum.total += sign * n;
                    continue;
                }
                Term::Name(reference) => Some(reference),
                _ => None,
            };

            let entry = match reference.map_or(Ok(None), |reference| self.constant_named(reference)) {
                Ok(entry) => entry,
                Err(()) => return fail(self, None),
            };

            let (Some(entry), Some(reference)) = (entry, reference) else {
                let error = Diagnostic::error("expected a constant number", sum.numeric.span.clone(), "not constant").note("only integers and `const int` names can be used here");
                return fail(self, Some(error));
            };

            let (ConstBody::Number(body), true) = (entry.body, entry.parameters.is_empty()) else {
                let error = Diagnostic::error(format!("`{}` is not a constant number", entry.name), reference.name.span.clone(), "not a number")
                    .note("only integers and `const int` names without parameters can be used here");
                return fail(self, Some(error));
            };

            if let Some(value) = self.const_values.get(entry.name) {
                sum.total += sign * value;
                continue;
            }

            self.expanding.insert(entry.name);
            open.push(Sum { numeric: body, next: 0, total: 0, name: Some(entry.name), times: *sign });
        }

        None
    }

    // A condition made only of `true`, `false`, constant numbers and `const bool` names, evaluated now.
    fn constant_bool(&mut self, expression: usize, around: &Span) -> Option<bool> {
        enum Task<'a> {
            // The expression, and where to report it if it has no name.
            Expression(usize, Span),
            Flip,
            And(usize),
            Or(usize),
            Leave(&'a str),
        }

        let tree = self.tree;
        let mut left = vec![Task::Expression(expression, around.clone())];
        let mut answers: Vec<bool> = Vec::new();
        while let Some(task) = left.pop() {
            let (expression, around) = match task {
                Task::Expression(expression, around) => (&tree.expressions[expression], around),
                Task::Flip => {
                    let answer = answers.pop()?;
                    answers.push(!answer);
                    continue;
                }
                Task::And(count) => {
                    let all = answers.drain(answers.len() - count..).all(|one| one);
                    answers.push(all);
                    continue;
                }
                Task::Or(count) => {
                    let any = answers.drain(answers.len() - count..).any(|one| one);
                    answers.push(any);
                    continue;
                }
                Task::Leave(name) => {
                    self.expanding.remove(name);
                    self.const_values.insert(name, i64::from(*answers.last()?));
                    continue;
                }
            };

            match expression {
                Expression::Atom(reference) => {
                    let Ok(entry) = self.constant_named(reference) else {
                        self.expanding.clear();
                        return None;
                    };

                    if let Some(ConstEntry { name, body: ConstBody::Condition(body), parameters: [] }) = entry {
                        match self.const_values.get(name) {
                            Some(value) => answers.push(*value == 1),
                            None => {
                                self.expanding.insert(name);
                                left.extend([Task::Leave(name), Task::Expression(*body, reference.span.clone())]);
                            }
                        }

                        continue;
                    }

                    let n = reference.name.text.as_str();
                    if (n == "true" || n == "false") && reference.arguments.is_empty() && reference.stage.is_none() {
                        answers.push(n == "true");
                        continue;
                    }
                }
                Expression::Compare(a, operator, b) => {
                    let (a, b) = (self.constant_number(a)?, self.constant_number(b)?);
                    answers.push(operator.evaluate(a, b));
                    continue;
                }
                Expression::Not(inner) => {
                    left.extend([Task::Flip, Task::Expression(*inner, around)]);
                    continue;
                }
                Expression::And(parts) | Expression::Or(parts) => {
                    left.push(if matches!(expression, Expression::And(_)) { Task::And(parts.len()) } else { Task::Or(parts.len()) });
                    left.extend(parts.iter().rev().map(|&part| Task::Expression(part, around.clone())));
                    continue;
                }
                _ => {}
            }

            self.expanding.clear();
            self.errors.push(Diagnostic::error("expected a constant bool", around, "not constant")
                .note("only `true`, `false`, constant numbers and `const bool` names without parameters can be used here"));
            return None;
        }

        answers.pop()
    }

    // A counter the grounder adds for a rule; its declaration is the rule's name.
    fn hidden(&mut self, name: String, max: i64, rule: &Span) -> usize {
        self.add_variable(Variable { name, kind: ValueKind::Int, hidden: true, min: 0, max, initial: 0, clamp: false, declaration: rule.clone() })
    }

    // Grounds every const once, so a mistake in one that nothing uses is reported too.
    fn check_consts(&mut self, items: &'a [Item]) {
        self.checked = Some(HashSet::new());
        for item in items {
            let Item::Const(declaration) = item else {
                continue;
            };

            self.at = declaration.name.span.clone();
            let types = self.parameter_types(&declaration.parameters);
            if types.len() != declaration.parameters.len() {
                continue;
            }

            let name = declaration.name.text.as_str();
            let first = types.iter().map(|&t| self.enumerations[t].constants[0]);
            let bindings = Bindings::new(&declaration.parameters, first);
            let mut tasks = Vec::new();
            self.found_tasks(Found::Const(name, &declaration.body, bindings), 1, &mut tasks);
            self.code(tasks);
        }

        self.checked = None;
    }

    // The constant after `limit` or `weight`; one below `least` is reported and raised to it.
    fn rule_number(&mut self, written: Option<&'a Numeric>, word: &str, least: u32) -> Option<u32> {
        let written = written?;
        let value = self.constant_number(written)?;
        if value < i64::from(least) {
            self.errors.push(Diagnostic::error(format!("`{word}` must be at least {least}"), written.span.clone(), format!("this is {value}")));
        }

        Some(value.clamp(i64::from(least), i64::from(u32::MAX)) as u32)
    }

    fn declare_schemas(&mut self, items: &'a [Item]) -> Vec<Schema> {
        let mut seen = HashSet::new();
        let mut schemas = Vec::new();
        for item in items {
            let Item::Stage(stage_name, rules) = item else {
                continue;
            };

            // A second stage with the same name was already reported.
            let Some(&stage) = self.stage_index.get(&stage_name.text) else {
                continue;
            };

            if self.stages[stage].span != stage_name.span {
                continue;
            }

            for written in rules {
                self.at = written.name.span.clone();
                if !seen.insert((stage, written.name.text.clone())) {
                    self.errors.push(duplicate("rule", &written.name));
                    continue;
                }

                if written.kind == RuleKind::Offer && written.limit.is_some() {
                    self.errors.push(Diagnostic::error("an `offer rule` is decided once and takes no `limit`", written.name.span.clone(), "offer"));
                }

                let weight = self.rule_number(written.weight.as_ref(), "weight", 1).unwrap_or(1);
                let written_limit = self.rule_number(written.limit.as_ref(), "limit", 0);
                let types = self.parameter_types(&written.parameters);
                let limit = if written.kind == RuleKind::Offer { Some(1) } else { written_limit };
                let (mut counters, mut decided) = (HashMap::new(), HashMap::new());
                for arguments in self.combinations(&types) {
                    let instance = format!("{}::{}", stage_name.text, self.instance_name(&written.name.text, &arguments, "()"));
                    if let Some(limit) = limit {
                        counters.insert(arguments.clone(), self.hidden(format!("times({instance})"), i64::from(limit), &written.name.span));
                    }

                    if written.kind == RuleKind::Offer {
                        decided.insert(arguments.clone(), self.hidden(format!("decided({instance})"), 1, &written.name.span));
                    }
                }

                schemas.push(Schema { name: format!("{}::{}", stage_name.text, written.name.text), span: written.name.span.clone() });
                self.schemas.push(SchemaEntry { stage, written, types, counters, decided, weight });
            }
        }

        schemas
    }

    fn ground_rules(&mut self) -> Vec<Rule> {
        let mut rules = Vec::new();
        for schema in 0..self.schemas.len() {
            let (stage, written, types) = (self.schemas[schema].stage, self.schemas[schema].written, self.schemas[schema].types.clone());
            let weight = self.schemas[schema].weight;
            self.at = written.name.span.clone();
            for arguments in self.combinations(&types) {
                let bindings = Bindings::new(&written.parameters, arguments.iter().copied());
                let mut condition = written.condition.map_or(Code(vec![Op::Constant(true)]), |c| self.condition(c, &bindings));
                let mut changes = self.statements(&written.statements, &bindings);
                let mut limit = None;
                if let Some(&counter) = self.schemas[schema].counters.get(&arguments) {
                    limit = Some((counter, self.variables[counter].max));
                    changes.push(Change::Add { variable: counter, amount: Code(vec![Op::AddConstant(1)]), span: written.name.span.clone() });
                }

                let name = self.instance_name(&written.name.text, &arguments, "()");
                if let Some(&decided) = self.schemas[schema].decided.get(&arguments) {
                    // Declining depends on the counter too, so for an offer the `limit` is part of the condition.
                    let decide = Change::Set { variable: decided, value: Code(vec![Op::AddConstant(1)]), span: written.name.span.clone() };
                    let mut tests = vec![Op::TestVariable(decided as u32, Operator::Equal, 0)];
                    tests.extend(limit.take().map(|(counter, most)| Op::TestVariable(counter as u32, Operator::Less, most)));
                    let end = (condition.0.len() + 2 * tests.len()) as u32;
                    condition.0.extend(tests.into_iter().flat_map(|test| [Op::SkipIf(false, end), test]));
                    changes.push(decide.clone());

                    // Declining has the same condition and only marks the offer as decided.
                    let declined = Rule { name: format!("{name}, declined"), schema, stage, condition: condition.clone(), limit: None, changes: vec![decide], weight, declines: true };
                    self.stages[stage].rules.push(rules.len());
                    rules.push(declined);
                }

                let index = rules.len();
                if written.kind == RuleKind::Default {
                    self.stages[stage].fallback.push(index);
                } else {
                    self.stages[stage].rules.push(index);
                }

                rules.push(Rule { name, schema, stage, condition, limit, changes, weight, declines: false });
            }
        }

        rules
    }

    // The statements of a rule or checkpoint, with every `if` as skips over the block that is not taken.
    fn statements(&mut self, statements: &'a [usize], bindings: &Bindings<'a>) -> Vec<Change> {
        let tree = self.tree;
        let mut out = Vec::new();
        let mut left: Vec<Step> = statements.iter().rev().map(|&s| Step::Statement(s, bindings.clone())).collect();
        while let Some(step) = left.pop() {
            if !self.grow(1) {
                break;
            }

            let (statement, bindings) = match step {
                Step::Statement(statement, bindings) => (&tree.statements[statement], bindings),
                Step::Else(unless, otherwise, bindings) => {
                    if !otherwise.is_empty() {
                        left.push(Step::Land(out.len()));
                        left.extend(otherwise.iter().rev().map(|&s| Step::Statement(s, bindings.clone())));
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

            match statement {
                Statement::Move(name) => out.extend(self.stage(name).map(Change::Move)),
                Statement::For(parameter, body) => {
                    for inner in self.each(parameter, &bindings).into_iter().rev() {
                        left.extend(body.iter().rev().map(|&s| Step::Statement(s, inner.clone())));
                    }
                }
                Statement::If(condition, then, otherwise) => {
                    let condition = self.condition(*condition, &bindings);
                    left.push(Step::Else(out.len(), otherwise, bindings.clone()));
                    left.extend(then.iter().rev().map(|&s| Step::Statement(s, bindings.clone())));
                    out.push(Change::Unless(condition, 0));
                }
                Statement::Assign(reference, assignment, span) => out.extend(self.assign(reference, assignment, span, &bindings)),
            }
        }

        out
    }

    // `x = value` for any variable, `x += n` and `x -= n` for an int.
    fn assign(&mut self, reference: &Reference, assignment: &'a Assignment, span: &Span, bindings: &Bindings<'a>) -> Option<Change> {
        let n = reference.name.text.as_str();
        if bindings.get(n).is_some() || !self.declarations.contains_key(n) {
            let error = if bindings.get(n).is_some() {
                Diagnostic::error(format!("`{n}` is a parameter and cannot be changed"), reference.span.clone(), "parameter")
            } else if self.consts.contains_key(n) {
                Diagnostic::error(format!("`{n}` is a const and cannot be changed"), reference.span.clone(), "const")
            } else {
                unknown("name", &reference.name)
            };

            self.errors.push(error);
            return None;
        }

        // Its brackets and arguments are checked the same way as where it is read.
        let Some(Found::Variable(variable, declared)) = self.find(reference, bindings) else {
            return None;
        };

        let span = span.clone();
        let value = match assignment {
            Assignment::Add(amount) if declared == ValueKind::Int => return Some(Change::Add { variable, amount: self.number(amount, bindings), span }),
            Assignment::Add(_) => {
                self.errors.push(Diagnostic::error(format!("`{n}` is {}, so `+=` and `-=` do not apply", self.describe(declared)), span, "not an int")
                    .note(format!("write `{n} = ...;`")));
                return None;
            }
            Assignment::Set(value) => *value,
        };

        // A name keeps its own type, a longer number is an int, and everything else is a bool.
        let tree = self.tree;
        let expression = &tree.expressions[value];
        let (found, at, name) = match expression {
            Expression::Atom(from) => (self.find(from, bindings)?.kind(), &from.span, Some(from.name.text.as_str())),
            Expression::Value(numeric) => (ValueKind::Int, &numeric.span, None),
            _ => (ValueKind::Bool, &span, None),
        };

        if found != declared {
            self.wrong_type(found, declared, at, name);
        }

        let value = match expression {
            Expression::Value(numeric) => self.number(numeric, bindings),
            Expression::Atom(from) if found != ValueKind::Bool => self.code([Task::Name(from, bindings.clone(), 1)]),
            // A bool is stored as 0 or 1: how many of this one condition hold.
            _ => self.code([Task::Emit(Op::Save), Task::Condition(value, bindings.clone()), Task::Emit(Op::Count(1))]),
        };

        Some(Change::Set { variable, value, span })
    }

    fn endings(&mut self, items: &[Item]) -> Vec<NamedCondition> {
        let mut out: Vec<NamedCondition> = Vec::new();
        let mut names = HashSet::new();
        for item in items {
            let Item::Ending(name, expression, parts) = item else {
                continue;
            };

            if !names.insert(&name.text) {
                self.errors.push(duplicate("ending", name));
                continue;
            }

            self.at = name.span.clone();
            let nothing = Bindings::default();
            let condition = expression.map_or(Code(vec![Op::Constant(true)]), |e| self.condition(e, &nothing));
            let parts = if parts.len() > 1 { parts.iter().map(|(span, part)| (span.clone(), self.condition(*part, &nothing))).collect() } else { Vec::new() };
            out.push(NamedCondition { name: name.text.clone(), span: name.span.clone(), condition, parts });
        }

        out
    }
}

// Adds a step, or puts it together with the ones before it.
fn emit(out: &mut Vec<Op>, op: Op) {
    match (op, out.as_mut_slice()) {
        (Op::AddConstant(more), [.., Op::AddConstant(n)]) => *n += more,
        // A bool counts for its own value, 0 or 1.
        (Op::Count(times), [.., Op::Save, Op::TestVariable(variable, Operator::Equal, 1)]) => {
            let add = Op::Add(times, *variable);
            out.truncate(out.len() - 2);
            out.push(add);
        }
        (Op::Count(times), [.., Op::Save, Op::Constant(on)]) => {
            let add = Op::AddConstant(if *on { times } else { 0 });
            out.truncate(out.len() - 2);
            out.push(add);
        }
        _ => out.push(op),
    }
}

// Compares the number worked out since `start` with 0, in one step where it can be.
fn close(out: &mut Vec<Op>, start: usize, operator: Operator) {
    let constant = |op: &Op| if let Op::AddConstant(n) = op { Some(*n) } else { None };
    if !out[start..].iter().all(|op| matches!(op, Op::Add(..) | Op::AddConstant(_))) {
        return out.push(Op::Test(operator, 0));
    }

    let sum: i64 = out[start..].iter().filter_map(constant).sum();
    let variables: Vec<Op> = out.drain(start..).filter(|op| constant(op).is_none()).collect();
    match variables.as_slice() {
        [] => out.push(Op::Constant(operator.evaluate(sum, 0))),
        [Op::Add(1, variable)] => out.push(Op::TestVariable(*variable, operator, -sum)),
        [Op::Add(-1, variable)] => out.push(Op::TestVariable(*variable, operator.mirrored(), sum)),
        _ => {
            out.extend(variables);
            out.push(Op::Test(operator, -sum));
        }
    }
}

// Makes the skip at `from` go on after the last change.
fn land(changes: &mut [Change], from: usize) {
    let end = changes.len();
    if let Change::Unless(_, to) | Change::Skip(to) = &mut changes[from] {
        *to = end;
    }
}
