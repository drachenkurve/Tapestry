use std::collections::{HashMap, HashSet};

use crate::diagnostic::Diagnostic;
use crate::lexer::{INT, INT_NOTE};
use crate::model::{Assert, Change, Check, Checkpoint, Condition, Model, NamedCondition, Number, Rule, Schema, Stage, State, ValueKind, Variable};
use crate::parse::{
    Assertion, Assignment, ConstBody, Expression, Item, NESTING, Name, Numeric, Operator, Parameter, Reference, Rule as WrittenRule, RuleKind,
    Span, Statement, Term, VariableDeclaration, VariableKind,
};

// How many variables, and how many rule instances, conditions and effects in all, one story may ground to.
// Every parameter and index multiplies them, so without a bound a few words could take all the memory.
const VARIABLES: usize = if cfg!(test) { 10_000 } else { 100_000 };
const PARTS: usize = if cfg!(test) { 100_000 } else { 4_000_000 };

// Grounded asserts plus the state conditions their `always` and `sometimes` refer to.
#[derive(Default)]
struct Assertions {
    asserts: Vec<Assert>,
    always: Vec<Condition>,
    sometimes: Vec<Condition>,
}

// Rule and const parameters bound to enum constants.
type Bindings = HashMap<String, usize>;

// A grounded expression together with its type.
enum Typed {
    Bool(Condition),
    Int(Number),
    // The enum, and the position of its constant.
    Enum(usize, Number),
}

impl Typed {
    fn kind(&self) -> ValueKind {
        match self {
            Typed::Bool(_) => ValueKind::Bool,
            Typed::Int(_) => ValueKind::Int,
            Typed::Enum(enumeration, _) => ValueKind::Enum(*enumeration),
        }
    }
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

struct ConstEntry<'a> {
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

#[derive(Default)]
struct Grounder<'a> {
    enumerations: Vec<Enumeration>,
    enumeration_index: HashMap<String, usize>,
    constants: Vec<Constant>,
    constant_index: HashMap<String, usize>,
    declarations: HashMap<String, Declaration>,
    consts: HashMap<String, ConstEntry<'a>>,
    const_values: HashMap<String, i64>,
    variables: Vec<Variable>,
    stages: Vec<Stage>,
    stage_index: HashMap<String, usize>,
    schemas: Vec<SchemaEntry<'a>>,
    expansion_stack: Vec<String>,
    errors: Vec<Diagnostic>,
    // The declaration being grounded, how many parts there are so far and how deep the current one is.
    at: Span,
    parts: usize,
    depth: usize,
    // Set once a bound is passed; from then on nothing more is grounded, and this is the one error reported.
    too_large: Option<Diagnostic>,
}

pub fn ground(items: &[Item]) -> Result<Model, Vec<Diagnostic>> {
    // A rule or const with parameters is grounded once per instance, so one mistake can be found many times.
    build(items).map_err(|mut errors| {
        let mut seen = HashSet::new();
        errors.retain(|e| seen.insert((e.message.clone(), e.span.clone())));
        errors
    })
}

fn build(items: &[Item]) -> Result<Model, Vec<Diagnostic>> {
    let mut g = Grounder::default();
    for item in items {
        if let Item::Enum(name, constants) = item {
            g.declare_enum(name, constants);
        }
    }

    for item in items {
        if let Item::Const(declaration) = item
            && !g.taken(&declaration.name)
        {
            g.consts.insert(declaration.name.text.clone(), ConstEntry { parameters: &declaration.parameters, body: &declaration.body });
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
    for item in items {
        if let Item::Assert(name, assertion) = item {
            if assertions.asserts.iter().any(|a| a.name == name.text) {
                g.errors.push(duplicate("assert", name));
                continue;
            }

            g.at = name.span.clone();
            let check = g.check(assertion, &endings, &mut assertions);
            assertions.asserts.push(Assert { name: name.text.clone(), span: name.span.clone(), check });
        }
    }

    let mut checkpoint_changes = Vec::new();
    for item in items {
        if let Item::Checkpoint(name, statements) = item {
            g.at = name.span.clone();
            checkpoint_changes.push((name, g.statements(statements, &Bindings::new())));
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
    for (name, changes) in checkpoint_changes {
        if model.checkpoints.iter().any(|c| c.name == name.text) {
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

    // Grounds one part that can hold others, unless it is nested too deep or the story is too large.
    fn part<T>(&mut self, ground: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        if !self.grow(1) {
            return None;
        }

        if self.depth == NESTING {
            self.too_large = Some(Diagnostic::error("nested too deep", self.at.clone(), format!("more than {NESTING} levels")).note("the levels inside every `const` it uses count too"));
            return None;
        }

        self.depth += 1;
        let out = ground(self);
        self.depth -= 1;
        out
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

    fn declare_variable(&mut self, declaration: &VariableDeclaration) {
        let name = &declaration.name;
        self.at = name.span.clone();
        if self.taken(name) {
            return;
        }

        let indices: Vec<usize> = declaration.indices.iter().filter_map(|t| self.enumeration_of(t)).collect();
        // A wrong range or start value is reported, but the variable is still declared so its uses are not reported as unknown.
        let (kind, min, max, initial, clamp) = match &declaration.kind {
            VariableKind::Bool(initial) => {
                let on = self.constant_bool(initial, &declaration.initial_span).unwrap_or(false);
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
        if !self.grow(count) {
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
    fn arguments(&mut self, reference: &Reference, enumerations: &[usize], bindings: &Bindings) -> Option<Vec<usize>> {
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
            let Some(constant) = bindings.get(&argument.text).or_else(|| self.constant_index.get(&argument.text)).copied() else {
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
    fn variable(&mut self, reference: &Reference, bindings: &Bindings) -> Option<(usize, ValueKind)> {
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
    fn named(&mut self, reference: &Reference, bindings: &Bindings) -> Option<Typed> {
        if self.reject_stage_prefix(reference) {
            return None;
        }

        if reference.is_stage() {
            self.errors.push(Diagnostic::error("`stage` is not a value of its own", reference.span.clone(), "the current stage").note("compare it, as in `stage == <name>`"));
            return None;
        }

        let n = reference.name.text.clone();
        if let Some(&constant) = bindings.get(&n) {
            if !reference.arguments.is_empty() {
                self.errors.push(Diagnostic::error(format!("`{n}` is a parameter and takes no arguments"), reference.span.clone(), "here"));
                return None;
            }

            let c = &self.constants[constant];
            return Some(Typed::Enum(c.enumeration, Number::Constant(c.position as i64)));
        }

        if self.declarations.contains_key(&n) {
            if !reference.arguments.is_empty() && !reference.indexed {
                self.errors.push(Diagnostic::error(format!("`{n}` is a variable; index it with `[ ]`"), reference.span.clone(), "use `[ ]`")
                    .note(format!("write `{n}[{}]`", reference.arguments.iter().map(|a| a.text.as_str()).collect::<Vec<_>>().join(", "))));
                return None;
            }

            let (variable, kind) = self.variable(reference, bindings)?;
            let value = Number::Variable(variable);
            return Some(match kind {
                ValueKind::Bool => Typed::Bool(Condition::Compare(value, Operator::Equal, Number::Constant(1))),
                ValueKind::Int => Typed::Int(value),
                ValueKind::Enum(enumeration) => Typed::Enum(enumeration, value),
            });
        }

        if self.consts.contains_key(&n) {
            if reference.indexed {
                self.errors.push(Diagnostic::error(format!("`{n}` is a const; call it with `( )`"), reference.span.clone(), "use `( )`"));
                return None;
            }

            return self.expand(reference, bindings);
        }

        if let Some(&constant) = self.constant_index.get(&n)
            && reference.arguments.is_empty()
        {
            let c = &self.constants[constant];
            return Some(Typed::Enum(c.enumeration, Number::Constant(c.position as i64)));
        }

        if let ("true" | "false", true) = (n.as_str(), reference.arguments.is_empty()) {
            return Some(Typed::Bool(Condition::Constant(n == "true")));
        }

        self.errors.push(unknown("name", &reference.name));
        None
    }

    // A const with its parameters bound to the reference's arguments.
    fn expand(&mut self, reference: &Reference, bindings: &Bindings) -> Option<Typed> {
        let n = reference.name.text.clone();
        if self.expansion_stack.contains(&n) {
            self.errors.push(Diagnostic::error(format!("const `{n}` refers to itself"), reference.span.clone(), "recursive use"));
            return None;
        }

        let (parameters, body) = (self.consts[&n].parameters, self.consts[&n].body);
        let types = self.parameter_types(parameters);
        if types.len() != parameters.len() {
            return None;
        }

        let arguments = self.arguments(reference, &types, bindings)?;
        let inner: Bindings = parameters.iter().map(|p| p.name.text.clone()).zip(arguments).collect();
        self.expansion_stack.push(n);
        let out = match body {
            ConstBody::Condition(body) => self.condition(body, &inner).map(Typed::Bool),
            ConstBody::Number(body) => self.number(body, &inner).map(Typed::Int),
        };

        self.expansion_stack.pop();
        out
    }

    // A numeric expression with its type: a single name keeps its own type, anything longer must be all ints.
    fn typed(&mut self, numeric: &Numeric, bindings: &Bindings) -> Option<Typed> {
        match numeric.as_name() {
            Some(reference) => self.named(reference, bindings),
            None => self.number(numeric, bindings).map(Typed::Int),
        }
    }

    // `name` is None for an expression longer than one name.
    fn expect(&mut self, typed: Typed, wanted: ValueKind, span: &Span, name: Option<&str>) -> Option<Typed> {
        let found = typed.kind();
        if found == wanted {
            return Some(typed);
        }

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
        None
    }

    // An `int` expression; every term must be an int.
    fn number(&mut self, numeric: &Numeric, bindings: &Bindings) -> Option<Number> {
        self.part(|g| g.one_number(numeric, bindings))
    }

    fn one_number(&mut self, numeric: &Numeric, bindings: &Bindings) -> Option<Number> {
        if !self.grow(numeric.terms.len()) {
            return None;
        }

        let mut terms = Vec::new();
        for (sign, term) in &numeric.terms {
            let grounded = match term {
                Term::Integer(n) => Number::Constant(*n),
                Term::Name(reference) => self.int(reference, bindings)?,
                Term::Times(reference) => self.times(reference, bindings)?,
                Term::Count(parameter, body) => Number::Count(self.for_each(parameter, bindings, |g, inner| g.condition(body, inner))?.into_iter().collect::<Option<_>>()?),
                Term::Sum(parameter, body) => {
                    let parts = self.for_each(parameter, bindings, |g, inner| g.number(body, inner))?;
                    Number::Sum(parts.into_iter().map(|p| p.map(|p| (1, p))).collect::<Option<_>>()?)
                }
            };

            terms.push((*sign, grounded));
        }

        Some(match terms.as_slice() {
            [(1, single)] => single.clone(),
            _ => Number::Sum(terms),
        })
    }

    fn int(&mut self, reference: &Reference, bindings: &Bindings) -> Option<Number> {
        let typed = self.named(reference, bindings)?;
        match self.expect(typed, ValueKind::Int, &reference.span, Some(&reference.name.text))? {
            Typed::Int(number) => Some(number),
            _ => None,
        }
    }

    // `times(rule)` reads a rule counter, unless a variable called `times` exists: then it is that variable, indexed.
    fn times(&mut self, reference: &Reference, bindings: &Bindings) -> Option<Number> {
        if self.declarations.contains_key("times") && reference.stage.is_none() && reference.arguments.is_empty() {
            let name = Name { text: "times".to_string(), span: reference.span.clone() };
            let as_variable = Reference { stage: None, name, arguments: vec![reference.name.clone()], indexed: true, span: reference.span.clone() };
            return self.int(&as_variable, bindings);
        }

        let n = &reference.name.text;
        let schema = self.find_schema(reference, "times")?;
        if self.schemas[schema].counters.is_empty() {
            self.errors.push(Diagnostic::error(format!("rule `{n}` has no `limit`, so `times` cannot read it"), reference.span.clone(), "not counted")
                .note(format!("write `rule {n} limit <N> {{ ... }}`, or make it an `offer rule`")));
            return None;
        }

        let types = self.schemas[schema].types.clone();
        let arguments = self.arguments(reference, &types, bindings)?;
        self.schemas[schema].counters.get(&arguments).copied().map(Number::Variable)
    }

    // Runs `body` once per constant of the parameter's enum, with the parameter bound.
    fn for_each<T>(&mut self, parameter: &Parameter, bindings: &Bindings, mut body: impl FnMut(&mut Self, &Bindings) -> T) -> Option<Vec<T>> {
        let enumeration = self.enumeration_of(&parameter.type_name)?;
        let mut out = Vec::new();
        for constant in self.enumerations[enumeration].constants.clone() {
            if !self.grow(1) {
                return None;
            }

            let mut inner = bindings.clone();
            inner.insert(parameter.name.text.clone(), constant);
            out.push(body(self, &inner));
        }

        Some(out)
    }

    // Any expression with its type: a name or a numeric keeps its own type, everything else is a bool.
    fn value(&mut self, expression: &Expression, bindings: &Bindings) -> Option<Typed> {
        match expression {
            Expression::Atom(reference) => self.named(reference, bindings),
            Expression::Value(numeric) => self.number(numeric, bindings).map(Typed::Int),
            _ => self.condition(expression, bindings).map(Typed::Bool),
        }
    }

    // `value`, checked to be of the wanted type; `around` is reported for an expression without a span of its own.
    fn value_of(&mut self, expression: &Expression, wanted: ValueKind, around: &Span, bindings: &Bindings) -> Option<Typed> {
        let typed = self.value(expression, bindings)?;
        let (span, name) = match expression {
            Expression::Atom(reference) => (reference.span.clone(), Some(reference.name.text.as_str())),
            Expression::Value(numeric) => (numeric.span.clone(), None),
            _ => (around.clone(), None),
        };

        self.expect(typed, wanted, &span, name)
    }

    fn condition(&mut self, expression: &Expression, bindings: &Bindings) -> Option<Condition> {
        self.part(|g| g.one_condition(expression, bindings))
    }

    fn one_condition(&mut self, expression: &Expression, bindings: &Bindings) -> Option<Condition> {
        match expression {
            Expression::Atom(_) | Expression::Value(_) => match self.value_of(expression, ValueKind::Bool, &(0..0), bindings)? {
                Typed::Bool(condition) => Some(condition),
                _ => None,
            },
            Expression::Compare(left, operator, right) => self.compare(left, *operator, right, bindings),
            Expression::Stage(equal, name) => self.stage(name).map(|stage| Condition::Stage(stage, *equal)),
            Expression::Not(inner) => self.condition(inner, bindings).map(|c| Condition::Not(Box::new(c))),
            Expression::And(parts) => self.conditions(parts, bindings).map(Condition::And),
            Expression::Or(parts) => self.conditions(parts, bindings).map(Condition::Or),
            Expression::Quantified(all, parameter, body) => {
                let parts = self.for_each(parameter, bindings, |g, inner| g.condition(body, inner))?.into_iter().collect::<Option<Vec<_>>>()?;
                Some(if *all { Condition::And(parts) } else { Condition::Or(parts) })
            }
        }
    }

    // Grounds every part, so all their errors are reported, not only the first.
    fn conditions(&mut self, parts: &[Expression], bindings: &Bindings) -> Option<Vec<Condition>> {
        let grounded: Vec<Option<Condition>> = parts.iter().map(|p| self.condition(p, bindings)).collect();
        grounded.into_iter().collect()
    }

    // `==` and `!=` compare two ints or two values of one enum; ordering compares only ints; bools are never compared.
    fn compare(&mut self, left: &Numeric, operator: Operator, right: &Numeric, bindings: &Bindings) -> Option<Condition> {
        let (a, b) = (self.typed(left, bindings), self.typed(right, bindings));
        let (a, b) = (a?, b?);
        let span = left.span.start..right.span.end;
        for (side, numeric) in [(&a, left), (&b, right)] {
            if let Typed::Bool(_) = side {
                let name = numeric.as_name().map_or("this", |r| r.name.text.as_str());
                self.errors.push(Diagnostic::error(format!("`{name}` is a bool and cannot be compared"), numeric.span.clone(), "bool").note(format!("use it as a condition: `{name}` or `!{name}`")));
                return None;
            }
        }

        match (a, b) {
            (Typed::Int(a), Typed::Int(b)) => Some(Condition::Compare(a, operator, b)),
            (Typed::Enum(x, a), Typed::Enum(y, b)) if x == y => {
                if !matches!(operator, Operator::Equal | Operator::NotEqual) {
                    self.errors.push(Diagnostic::error("enums can only be compared with `==` or `!=`", span, "here"));
                    return None;
                }

                // Two constants, as in `x != y` between parameters, are decided now.
                if let (Number::Constant(p), Number::Constant(q)) = (&a, &b) {
                    return Some(Condition::Constant(operator.evaluate(*p, *q)));
                }

                Some(Condition::Compare(a, operator, b))
            }
            (a, b) => {
                self.errors.push(Diagnostic::error(format!("cannot compare {} with {}", self.describe(a.kind()), self.describe(b.kind())), span, "different types"));
                None
            }
        }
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

    fn check(&mut self, assertion: &Assertion, endings: &[NamedCondition], out: &mut Assertions) -> Check {
        match assertion {
            Assertion::Always(condition) => {
                let condition = self.condition(condition, &Bindings::new()).unwrap_or(Condition::Constant(true));
                out.always.push(condition);
                Check::Always(out.always.len() - 1)
            }
            Assertion::Sometimes(condition) => {
                let condition = self.condition(condition, &Bindings::new()).unwrap_or(Condition::Constant(true));
                out.sometimes.push(condition);
                Check::Sometimes(out.sometimes.len() - 1)
            }
            Assertion::Reachable(reference) => {
                let found = endings.iter().position(|e| e.name == reference.name.text);
                if reference.stage.is_some() || !reference.arguments.is_empty() || found.is_none() {
                    self.errors.push(unknown("ending", &reference.name));
                }

                Check::Reachable(found.unwrap_or(0))
            }
            Assertion::Fires(reference) => {
                if !reference.arguments.is_empty() {
                    self.errors.push(Diagnostic::error("`fires` names a rule, not one of its instances", reference.span.clone(), "drop the arguments"));
                }

                Check::Fires(self.find_schema(reference, "fires").unwrap_or(0))
            }
            Assertion::Not(inner) => Check::Not(Box::new(self.check(inner, endings, out))),
            Assertion::And(parts) => Check::And(parts.iter().map(|p| self.check(p, endings, out)).collect()),
            Assertion::Or(parts) => Check::Or(parts.iter().map(|p| self.check(p, endings, out)).collect()),
        }
    }

    // A `const int` without parameters, evaluated now.
    fn const_value(&mut self, name: &Name) -> Option<i64> {
        let n = &name.text;
        if let Some(&value) = self.const_values.get(n) {
            return Some(value);
        }

        let (ConstBody::Number(body), true) = (self.consts[n].body, self.consts[n].parameters.is_empty()) else {
            self.errors.push(Diagnostic::error(format!("`{n}` is not a constant number"), name.span.clone(), "not a number")
                .note("only integers and `const int` names without parameters can be used here"));
            return None;
        };

        if self.expansion_stack.contains(n) {
            self.errors.push(Diagnostic::error(format!("const `{n}` refers to itself"), name.span.clone(), "recursive use"));
            return None;
        }

        self.expansion_stack.push(n.clone());
        let value = self.constant_number(body);
        self.expansion_stack.pop();
        self.const_values.insert(n.clone(), value?);
        value
    }

    // A numeric expression made only of integers and `const int` names, evaluated now.
    fn constant_number(&mut self, numeric: &Numeric) -> Option<i64> {
        self.part(|g| g.one_constant_number(numeric))
    }

    fn one_constant_number(&mut self, numeric: &Numeric) -> Option<i64> {
        let mut total = 0;
        for (sign, term) in &numeric.terms {
            let value = match term {
                Term::Integer(n) => *n,
                Term::Name(reference) if reference.arguments.is_empty() && reference.stage.is_none() && self.consts.contains_key(&reference.name.text) => {
                    self.const_value(&reference.name)?
                }
                _ => {
                    self.errors.push(Diagnostic::error("expected a constant number", numeric.span.clone(), "not constant")
                        .note("only integers and `const int` names can be used here"));
                    return None;
                }
            };

            total += sign * value;
        }

        if !INT.contains(&total) {
            self.errors.push(Diagnostic::error("number does not fit in an `int`", numeric.span.clone(), format!("this is {total}")).note(INT_NOTE));
            return None;
        }

        Some(total)
    }

    // A condition made only of `true`, `false`, constant numbers and `const bool` names, evaluated now.
    fn constant_bool(&mut self, expression: &Expression, around: &Span) -> Option<bool> {
        self.part(|g| g.one_constant_bool(expression, around))
    }

    fn one_constant_bool(&mut self, expression: &Expression, around: &Span) -> Option<bool> {
        match expression {
            Expression::Atom(reference) if reference.arguments.is_empty() && reference.stage.is_none() => {
                let n = &reference.name.text;
                if let Some(entry) = self.consts.get(n)
                    && let (ConstBody::Condition(body), true) = (entry.body, entry.parameters.is_empty())
                {
                    if self.expansion_stack.contains(n) {
                        self.errors.push(Diagnostic::error(format!("const `{n}` refers to itself"), reference.span.clone(), "recursive use"));
                        return None;
                    }

                    self.expansion_stack.push(n.clone());
                    let value = self.constant_bool(body, &reference.span);
                    self.expansion_stack.pop();
                    return value;
                }

                if n == "true" || n == "false" {
                    return Some(n == "true");
                }
            }
            Expression::Compare(left, operator, right) => return Some(operator.evaluate(self.constant_number(left)?, self.constant_number(right)?)),
            Expression::Not(inner) => return self.constant_bool(inner, around).map(|on| !on),
            Expression::And(parts) => return parts.iter().map(|p| self.constant_bool(p, around)).try_fold(true, |all, on| on.map(|on| all && on)),
            Expression::Or(parts) => return parts.iter().map(|p| self.constant_bool(p, around)).try_fold(false, |any, on| on.map(|on| any || on)),
            _ => {}
        }

        self.errors.push(Diagnostic::error("expected a constant bool", around.clone(), "not constant")
            .note("only `true`, `false`, constant numbers and `const bool` names without parameters can be used here"));
        None
    }

    // A counter the grounder adds for a rule; its declaration is the rule's name.
    fn hidden(&mut self, name: String, max: i64, rule: &Span) -> usize {
        self.add_variable(Variable { name, kind: ValueKind::Int, hidden: true, min: 0, max, initial: 0, clamp: false, declaration: rule.clone() })
    }

    // Grounds every const once, so a mistake in one that nothing uses is reported too.
    fn check_consts(&mut self, items: &[Item]) {
        for item in items {
            let Item::Const(declaration) = item else {
                continue;
            };

            self.at = declaration.name.span.clone();
            let types = self.parameter_types(&declaration.parameters);
            if types.len() != declaration.parameters.len() {
                continue;
            }

            let first = types.iter().map(|&t| self.enumerations[t].constants[0]);
            let bindings: Bindings = declaration.parameters.iter().map(|p| p.name.text.clone()).zip(first).collect();
            self.expansion_stack.push(declaration.name.text.clone());
            match &declaration.body {
                ConstBody::Condition(body) => drop(self.condition(body, &bindings)),
                ConstBody::Number(body) => drop(self.number(body, &bindings)),
            }

            self.expansion_stack.pop();
        }
    }

    // The constant after `limit` or `weight`; one below `least` is reported and raised to it.
    fn rule_number(&mut self, written: Option<&Numeric>, word: &str, least: u32) -> Option<u32> {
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
                let bindings: Bindings = written.parameters.iter().map(|p| p.name.text.clone()).zip(arguments.iter().copied()).collect();
                let condition = written.condition.as_ref().map_or(Some(Condition::Constant(true)), |c| self.condition(c, &bindings));
                let mut changes = self.statements(&written.statements, &bindings);
                let mut condition = condition.unwrap_or(Condition::Constant(false));

                if let Some(&counter) = self.schemas[schema].counters.get(&arguments) {
                    let max = Number::Constant(self.variables[counter].max);
                    condition = Condition::And(vec![condition, Condition::Compare(Number::Variable(counter), Operator::Less, max)]);
                    changes.push(Change::Add { variable: counter, amount: Number::Constant(1), span: written.name.span.clone() });
                }

                let name = self.instance_name(&written.name.text, &arguments, "()");
                if let Some(&decided) = self.schemas[schema].decided.get(&arguments) {
                    let open = Condition::Compare(Number::Variable(decided), Operator::Equal, Number::Constant(0));
                    let decide = Change::Set { variable: decided, value: Number::Constant(1), span: written.name.span.clone() };
                    condition = Condition::And(vec![condition, open]);
                    changes.push(decide.clone());

                    // Declining has the same condition and only marks the offer as decided.
                    let declined = Rule { name: format!("{name}, declined"), schema, stage, condition: condition.clone(), changes: vec![decide], weight, declines: true };
                    self.stages[stage].rules.push(rules.len());
                    rules.push(declined);
                }

                let index = rules.len();
                if written.kind == RuleKind::Default {
                    self.stages[stage].fallback.push(index);
                } else {
                    self.stages[stage].rules.push(index);
                }

                rules.push(Rule { name, schema, stage, condition, changes, weight, declines: false });
            }
        }

        rules
    }

    fn statements(&mut self, statements: &[Statement], bindings: &Bindings) -> Vec<Change> {
        let mut out = Vec::new();
        for statement in statements {
            self.part(|g| {
                g.statement(statement, bindings, &mut out);
                Some(())
            });
        }

        out
    }

    fn statement(&mut self, statement: &Statement, bindings: &Bindings, out: &mut Vec<Change>) {
        match statement {
            Statement::Move(name) => {
                if let Some(stage) = self.stage(name) {
                    out.push(Change::Move(stage));
                }
            }
            Statement::For(parameter, body) => {
                if let Some(groups) = self.for_each(parameter, bindings, |g, inner| g.statements(body, inner)) {
                    out.extend(groups.into_iter().flatten());
                }
            }
            Statement::If(condition, then, otherwise) => {
                let condition = self.condition(condition, bindings);
                let (then, otherwise) = (self.statements(then, bindings), self.statements(otherwise, bindings));
                if let Some(condition) = condition {
                    out.push(Change::If(condition, then, otherwise));
                }
            }
            Statement::Assign(reference, assignment, span) => {
                if let Some(change) = self.assign(reference, assignment, span, bindings) {
                    out.push(change);
                }
            }
        }
    }

    // `x = value` for any variable, `x += n` and `x -= n` for an int.
    fn assign(&mut self, reference: &Reference, assignment: &Assignment, span: &Span, bindings: &Bindings) -> Option<Change> {
        let n = reference.name.text.clone();
        if bindings.contains_key(&n) || !self.declarations.contains_key(&n) {
            let error = if bindings.contains_key(&n) {
                Diagnostic::error(format!("`{n}` is a parameter and cannot be changed"), reference.span.clone(), "parameter")
            } else if self.consts.contains_key(&n) {
                Diagnostic::error(format!("`{n}` is a const and cannot be changed"), reference.span.clone(), "const")
            } else {
                unknown("name", &reference.name)
            };

            self.errors.push(error);
            return None;
        }

        if self.reject_stage_prefix(reference) {
            return None;
        }

        // Reading the target checks its brackets and arguments the same way a read does.
        self.named(reference, bindings)?;
        let (variable, declared) = self.variable(reference, bindings)?;
        let span = span.clone();
        match assignment {
            Assignment::Add(amount) if declared == ValueKind::Int => Some(Change::Add { variable, amount: self.number(amount, bindings)?, span }),
            Assignment::Add(_) => {
                self.errors.push(Diagnostic::error(format!("`{n}` is {}, so `+=` and `-=` do not apply", self.describe(declared)), span, "not an int")
                    .note(format!("write `{n} = ...;`")));
                None
            }
            Assignment::Set(value) => match self.value_of(value, declared, &span, bindings)? {
                // A constant bool is a plain set; any other condition sets the bool to whether it holds.
                Typed::Bool(Condition::Constant(on)) => Some(Change::Set { variable, value: Number::Constant(i64::from(on)), span }),
                Typed::Bool(condition) => {
                    let set = |on: bool| vec![Change::Set { variable, value: Number::Constant(i64::from(on)), span: span.clone() }];
                    Some(Change::If(condition, set(true), set(false)))
                }
                Typed::Int(value) | Typed::Enum(_, value) => Some(Change::Set { variable, value, span }),
            },
        }
    }

    fn endings(&mut self, items: &[Item]) -> Vec<NamedCondition> {
        let mut out: Vec<NamedCondition> = Vec::new();
        for item in items {
            let Item::Ending(name, expression, parts) = item else {
                continue;
            };

            if out.iter().any(|n| n.name == name.text) {
                self.errors.push(duplicate("ending", name));
                continue;
            }

            self.at = name.span.clone();
            let condition = expression.as_ref().map_or(Some(Condition::Constant(true)), |e| self.condition(e, &Bindings::new()));

            // The parts repeat the whole condition, whose errors are already reported.
            let reported = self.errors.len();
            let parts = if parts.len() > 1 {
                parts.iter().filter_map(|(span, part)| Some((span.clone(), self.condition(part, &Bindings::new())?))).collect()
            } else {
                Vec::new()
            };

            self.errors.truncate(reported);
            out.push(NamedCondition { name: name.text.clone(), span: name.span.clone(), condition: condition.unwrap_or(Condition::Constant(false)), parts });
        }

        out
    }
}
