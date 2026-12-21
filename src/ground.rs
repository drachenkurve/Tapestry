use std::collections::{HashMap, HashSet};

use crate::diagnostic::Diagnostic;
use crate::model::{Change, Condition, Model, NamedCondition, Number, Rule, Scenario, Schema, Stage, State, Variable};
use crate::parse::{Effect, EffectKind, Expression, Item, Name, Numeric, Operator, Parameter, Reference, Rule as WrittenRule, RuleKind, Term};

// Rule parameters bound to constant indices.
type Bindings = HashMap<String, usize>;

struct Constant {
    name: String,
    type_index: usize,
    position: usize,
}

struct TypeEntry {
    name: String,
    constants: Vec<usize>,
}

// One `flag` or `value` declaration; an indexed declaration owns a block of variables.
struct Declaration {
    base: usize,
    types: Vec<usize>,
    is_flag: bool,
}

struct Definition<'a> {
    parameters: &'a [Parameter],
    body: &'a Expression,
}

struct SchemaEntry<'a> {
    stage: usize,
    written: &'a WrittenRule,
    types: Vec<usize>,
    // Times each grounded instance fired, for `max` and `fired`.
    counters: HashMap<Vec<usize>, usize>,
    // Whether an offer instance was accepted or declined.
    decided: HashMap<Vec<usize>, usize>,
}

#[derive(Default)]
struct Grounder<'a> {
    types: Vec<TypeEntry>,
    type_index: HashMap<String, usize>,
    constants: Vec<Constant>,
    constant_index: HashMap<String, usize>,
    declarations: HashMap<String, Declaration>,
    definitions: HashMap<String, Definition<'a>>,
    numbers: HashMap<String, &'a Numeric>,
    number_values: HashMap<String, i64>,
    variables: Vec<Variable>,
    stages: Vec<Stage>,
    stage_index: HashMap<String, usize>,
    schemas: Vec<SchemaEntry<'a>>,
    expansion_stack: Vec<String>,
    errors: Vec<Diagnostic>,
}

pub fn ground(items: &[Item]) -> Result<Model, Vec<Diagnostic>> {
    let mut g = Grounder::default();
    for item in items {
        if let Item::Type(name, constants) = item {
            g.declare_type(name, constants);
        }
    }

    for item in items {
        match item {
            Item::Define(name, parameters, body) if !g.taken(name) => {
                g.definitions.insert(name.text.clone(), Definition { parameters, body });
            }
            Item::Number(name, numeric) if !g.taken(name) => {
                g.numbers.insert(name.text.clone(), numeric);
            }
            _ => {}
        }
    }

    for item in items {
        match item {
            Item::Flag(name, types, initial) => g.declare_variable(name, types, true, 0, 1, i64::from(*initial), false),
            Item::Value(declaration) => {
                let (Some(min), Some(max), Some(initial)) =
                    (g.constant_value(&declaration.min), g.constant_value(&declaration.max), g.constant_value(&declaration.initial))
                else {
                    continue;
                };

                if min > max {
                    g.errors.push(Diagnostic::error(format!("range of `{}` is empty", declaration.name.text), declaration.name.span.clone(), "min is above max"));
                } else if initial < min || initial > max {
                    g.errors.push(Diagnostic::error(
                        format!("start value of `{}` is outside {min}..{max}", declaration.name.text),
                        declaration.initial.span.clone(),
                        "out of range",
                    ));
                }

                g.declare_variable(&declaration.name, &declaration.types, false, min, max, initial, declaration.clamp);
            }
            Item::Number(name, _) => {
                if let Some(numeric) = g.numbers.get(&name.text).copied() {
                    g.constant_value(numeric);
                }
            }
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

    // Counters must exist before any condition can read them through `fired`.
    let schemas = g.declare_schemas(items);
    let rules = g.ground_rules();

    let endings = g.named(items, |item| match item {
        Item::Ending(name, condition, parts) => Some((name, condition.as_ref(), parts.as_slice())),
        _ => None,
    });
    let invariants = g.named(items, |item| match item {
        Item::Invariant(name, condition) => Some((name, Some(condition), &[][..])),
        _ => None,
    });

    let mut scenario_changes = Vec::new();
    for item in items {
        if let Item::Scenario(name, effects) = item {
            let mut changes = Vec::new();
            for effect in effects {
                g.effect(effect, &Bindings::new(), &mut changes);
            }

            scenario_changes.push((name, changes));
        }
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
    let mut model = Model { variables: g.variables, stages: g.stages, schemas, rules, endings, invariants, scenarios: Vec::new() };
    model.scenarios.push(Scenario { name: "start".to_string(), state: state.clone() });

    // A scenario starts from the `start` state and applies its effects once.
    let mut errors = Vec::new();
    for (name, changes) in scenario_changes {
        if model.scenarios.iter().any(|s| s.name == name.text) {
            errors.push(duplicate("scenario", name));
            continue;
        }

        match model.apply(&changes, &state) {
            Ok(scenario_state) => model.scenarios.push(Scenario { name: name.text.clone(), state: scenario_state }),
            Err(error) => {
                let declared = &model.variables[error.variable];
                errors.push(Diagnostic::error(
                    format!("`{}` goes out of range {}..{}", declared.name, declared.min, declared.max),
                    error.span,
                    format!("would become {}", error.value),
                ));
            }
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

fn boolean_word(text: &str) -> Option<i64> {
    match text {
        "true" => Some(1),
        "false" => Some(0),
        _ => None,
    }
}

impl<'a> Grounder<'a> {
    fn declare_type(&mut self, name: &Name, constants: &[Name]) {
        if self.type_index.contains_key(&name.text) {
            self.errors.push(duplicate("type", name));
            return;
        }

        let type_index = self.types.len();
        let mut members = Vec::new();
        for constant in constants {
            if self.constant_index.contains_key(&constant.text) {
                self.errors.push(duplicate("constant", constant));
                continue;
            }

            self.constant_index.insert(constant.text.clone(), self.constants.len());
            members.push(self.constants.len());
            self.constants.push(Constant { name: constant.text.clone(), type_index, position: members.len() - 1 });
        }

        self.type_index.insert(name.text.clone(), type_index);
        self.types.push(TypeEntry { name: name.text.clone(), constants: members });
    }

    // Flags, values, numbers and definitions share one namespace.
    fn taken(&mut self, name: &Name) -> bool {
        let hit = self.declarations.contains_key(&name.text) || self.definitions.contains_key(&name.text) || self.numbers.contains_key(&name.text);
        if hit {
            self.errors.push(duplicate("name", name));
        }

        hit
    }

    #[allow(clippy::too_many_arguments)]
    fn declare_variable(&mut self, name: &Name, types: &[Name], is_flag: bool, min: i64, max: i64, initial: i64, clamp: bool) {
        if self.taken(name) {
            return;
        }

        let types: Vec<usize> = types.iter().filter_map(|t| self.type_of(t)).collect();
        self.declarations.insert(name.text.clone(), Declaration { base: self.variables.len(), types: types.clone(), is_flag });
        for arguments in self.combinations(&types) {
            let name = self.instance_name(&name.text, &arguments);
            self.variables.push(Variable { name, is_flag, hidden: false, min, max, initial, clamp });
        }
    }

    fn type_of(&mut self, name: &Name) -> Option<usize> {
        let index = self.type_index.get(&name.text).copied();
        if index.is_none() {
            self.errors.push(unknown("type", name));
        }

        index
    }

    fn parameter_types(&mut self, parameters: &[Parameter]) -> Vec<usize> {
        parameters.iter().filter_map(|p| self.type_of(&p.type_name)).collect()
    }

    fn stage(&mut self, name: &Name) -> Option<usize> {
        let index = self.stage_index.get(&name.text).copied();
        if index.is_none() {
            self.errors.push(unknown("stage", name));
        }

        index
    }

    // Every combination of constants for the given parameter types, first type slowest.
    fn combinations(&self, types: &[usize]) -> Vec<Vec<usize>> {
        let mut out = vec![Vec::new()];
        for &type_index in types {
            out = out
                .iter()
                .flat_map(|prefix| self.types[type_index].constants.iter().map(move |&c| [prefix.clone(), vec![c]].concat()))
                .collect();
        }

        out
    }

    fn instance_name(&self, name: &str, arguments: &[usize]) -> String {
        if arguments.is_empty() {
            return name.to_string();
        }

        let arguments: Vec<&str> = arguments.iter().map(|&c| self.constants[c].name.as_str()).collect();
        format!("{name}({})", arguments.join(", "))
    }

    fn variable_index(&self, declaration: &Declaration, arguments: &[usize]) -> usize {
        let mut index = 0;
        for (&type_index, &constant) in declaration.types.iter().zip(arguments) {
            index = index * self.types[type_index].constants.len() + self.constants[constant].position;
        }

        declaration.base + index
    }

    // Arguments as constant indices, checked against the expected types.
    fn arguments(&mut self, reference: &Reference, types: &[usize], bindings: &Bindings) -> Option<Vec<usize>> {
        if reference.arguments.len() != types.len() {
            self.errors.push(Diagnostic::error(
                format!("`{}` takes {} argument(s), got {}", reference.name.text, types.len(), reference.arguments.len()),
                reference.span.clone(),
                "wrong number of arguments",
            ));
            return None;
        }

        let mut out = Vec::new();
        for (argument, &type_index) in reference.arguments.iter().zip(types) {
            let constant = self.constant(argument, bindings)?;
            if self.constants[constant].type_index != type_index {
                self.errors.push(Diagnostic::error(format!("`{}` is not a `{}`", argument.text, self.types[type_index].name), argument.span.clone(), "wrong type"));
                return None;
            }

            out.push(constant);
        }

        Some(out)
    }

    fn constant(&mut self, name: &Name, bindings: &Bindings) -> Option<usize> {
        let constant = bindings.get(&name.text).or_else(|| self.constant_index.get(&name.text)).copied();
        if constant.is_none() {
            self.errors.push(unknown("name", name));
        }

        constant
    }

    fn reject_stage_prefix(&mut self, reference: &Reference) -> bool {
        if let Some(stage) = &reference.stage {
            self.errors.push(Diagnostic::error("a stage prefix is only allowed inside `fired(...)`", stage.span.clone(), "here"));
            return true;
        }

        false
    }

    // A flag or value reference as a variable index.
    fn variable(&mut self, reference: &Reference, bindings: &Bindings) -> Option<(usize, bool)> {
        if self.reject_stage_prefix(reference) {
            return None;
        }

        let n = &reference.name.text;
        let declaration = self.declarations.get(n)?;
        let (is_flag, types) = (declaration.is_flag, declaration.types.clone());
        let arguments = self.arguments(reference, &types, bindings)?;
        Some((self.variable_index(&self.declarations[n], &arguments), is_flag))
    }

    // A numeric expression made only of integers and numbers, evaluated now.
    fn constant_value(&mut self, numeric: &Numeric) -> Option<i64> {
        let mut total = 0;
        for (sign, term) in &numeric.terms {
            let value = match term {
                Term::Integer(n) => *n,
                Term::Name(reference) if reference.arguments.is_empty() && reference.stage.is_none() => {
                    let n = &reference.name.text;
                    if let Some(&value) = self.number_values.get(n) {
                        value
                    } else if let Some(&inner) = self.numbers.get(n) {
                        if self.expansion_stack.contains(n) {
                            self.errors.push(Diagnostic::error(format!("number `{n}` refers to itself"), reference.span.clone(), "recursive use"));
                            return None;
                        }

                        self.expansion_stack.push(n.clone());
                        let value = self.constant_value(inner);
                        self.expansion_stack.pop();
                        let value = value?;
                        self.number_values.insert(n.clone(), value);
                        value
                    } else if let Some(value) = boolean_word(n) {
                        value
                    } else {
                        self.errors.push(Diagnostic::error(format!("`{n}` is not a constant number"), reference.span.clone(), "not a number")
                            .note("only integers and `number` names can be used here"));
                        return None;
                    }
                }
                _ => {
                    self.errors.push(Diagnostic::error("expected a constant number", numeric.span.clone(), "not constant")
                        .note("only integers and `number` names can be used here"));
                    return None;
                }
            };

            total += sign * value;
        }

        Some(total)
    }

    fn number(&mut self, numeric: &Numeric, bindings: &Bindings) -> Number {
        let mut terms = Vec::new();
        for (sign, term) in &numeric.terms {
            let grounded = match term {
                Term::Integer(n) => Some(Number::Constant(*n)),
                Term::Name(reference) => self.named_number(reference, bindings),
                Term::Fired(reference) => self.fired(reference, bindings),
                Term::Count(parameter, body) => self.for_each(parameter, bindings, |g, inner| g.condition(body, inner)).map(Number::Count),
                Term::Sum(parameter, reference) => self
                    .for_each(parameter, bindings, |g, inner| g.named_number(reference, inner).unwrap_or(Number::Constant(0)))
                    .map(|parts| Number::Sum(parts.into_iter().map(|p| (1, p)).collect())),
            };

            terms.push((*sign, grounded.unwrap_or(Number::Constant(0))));
        }

        match terms.as_slice() {
            [(1, single)] => single.clone(),
            _ => Number::Sum(terms),
        }
    }

    // Runs `body` once per constant of the parameter's type, with the parameter bound.
    fn for_each<T>(&mut self, parameter: &Parameter, bindings: &Bindings, mut body: impl FnMut(&mut Self, &Bindings) -> T) -> Option<Vec<T>> {
        let type_index = self.type_of(&parameter.type_name)?;
        let mut out = Vec::new();
        for constant in self.types[type_index].constants.clone() {
            let mut inner = bindings.clone();
            inner.insert(parameter.name.text.clone(), constant);
            out.push(body(self, &inner));
        }

        Some(out)
    }

    fn named_number(&mut self, reference: &Reference, bindings: &Bindings) -> Option<Number> {
        let n = reference.name.text.clone();
        if self.declarations.contains_key(&n) {
            return self.variable(reference, bindings).map(|(variable, _)| Number::Variable(variable));
        }

        if self.numbers.contains_key(&n) {
            let numeric = Numeric { terms: vec![(1, Term::Name(reference.clone()))], span: reference.span.clone() };
            return self.constant_value(&numeric).map(Number::Constant);
        }

        if let Some(value) = boolean_word(&n)
            && !self.constant_index.contains_key(&n)
            && !bindings.contains_key(&n)
        {
            return Some(Number::Constant(value));
        }

        let what = if self.definitions.contains_key(&n) {
            "is a condition, not a number"
        } else if bindings.contains_key(&n) || self.constant_index.contains_key(&n) {
            "is a constant, not a number"
        } else {
            self.errors.push(unknown("name", &reference.name));
            return None;
        };

        self.errors.push(Diagnostic::error(format!("`{n}` {what}"), reference.span.clone(), "here"));
        None
    }

    fn fired(&mut self, reference: &Reference, bindings: &Bindings) -> Option<Number> {
        // `fired` is a contextual keyword: a variable with that name wins, as `fired(argument)`.
        if self.declarations.contains_key("fired") && reference.stage.is_none() && reference.arguments.is_empty() {
            let name = Name { text: "fired".to_string(), span: reference.span.clone() };
            let as_variable = Reference { stage: None, name, arguments: vec![reference.name.clone()], span: reference.span.clone() };
            return self.named_number(&as_variable, bindings);
        }

        self.counter(reference, bindings).map(Number::Variable)
    }

    // True when both sides are constants or parameters, as in `x != y`.
    fn is_constant_name(&self, numeric: &Numeric, bindings: &Bindings) -> bool {
        numeric.as_name().is_some_and(|r| {
            let n = &r.name.text;
            r.arguments.is_empty() && r.stage.is_none() && !self.declarations.contains_key(n) && !self.numbers.contains_key(n) && (bindings.contains_key(n) || self.constant_index.contains_key(n))
        })
    }

    fn condition(&mut self, expression: &Expression, bindings: &Bindings) -> Condition {
        let fail = Condition::Constant(false);
        match expression {
            Expression::Atom(reference) => {
                let n = reference.name.text.clone();
                if let Some(declaration) = self.declarations.get(&n) {
                    if !declaration.is_flag {
                        self.errors.push(Diagnostic::error(format!("`{n}` is a value and needs a comparison"), reference.span.clone(), "value")
                            .note(format!("for example `{n} >= 1`")));
                        return fail;
                    }

                    return match self.variable(reference, bindings) {
                        Some((variable, _)) => Condition::Compare(Number::Variable(variable), Operator::Equal, Number::Constant(1)),
                        None => fail,
                    };
                }

                if self.definitions.contains_key(&n) {
                    if self.reject_stage_prefix(reference) {
                        return fail;
                    }

                    return self.expand_definition(reference, bindings);
                }

                if self.numbers.contains_key(&n) {
                    self.errors.push(Diagnostic::error(format!("`{n}` is a number and needs a comparison"), reference.span.clone(), "number"));
                    return fail;
                }

                self.errors.push(unknown("name", &reference.name));
                fail
            }
            Expression::Compare(left, operator, right) => {
                let (left_constant, right_constant) = (self.is_constant_name(left, bindings), self.is_constant_name(right, bindings));
                if left_constant && right_constant {
                    if !matches!(operator, Operator::Equal | Operator::NotEqual) {
                        self.errors.push(Diagnostic::error("constants can only be compared with `==` or `!=`", left.span.start..right.span.end, "here"));
                        return fail;
                    }

                    let (a, b) = (left.as_name().unwrap(), right.as_name().unwrap());
                    return match (self.constant(&a.name, bindings), self.constant(&b.name, bindings)) {
                        (Some(x), Some(y)) => Condition::Constant((x == y) == (*operator == Operator::Equal)),
                        _ => fail,
                    };
                }

                for side in [(left, left_constant), (right, right_constant)] {
                    if let (numeric, true) = side {
                        let n = &numeric.as_name().unwrap().name.text;
                        self.errors.push(Diagnostic::error(format!("`{n}` is a constant and cannot be compared with a number"), numeric.span.clone(), "constant"));
                        return fail;
                    }
                }

                for numeric in [left, right] {
                    if let Some(reference) = numeric.as_name()
                        && self.declarations.get(&reference.name.text).is_some_and(|d| d.is_flag)
                    {
                        let n = &reference.name.text;
                        self.errors.push(Diagnostic::error(format!("`{n}` is a flag and cannot be compared"), reference.span.clone(), "flag")
                            .note(format!("write `{n}` or `not {n}`")));
                        return fail;
                    }
                }

                Condition::Compare(self.number(left, bindings), *operator, self.number(right, bindings))
            }
            Expression::Stage(equal, name) => match self.stage(name) {
                Some(stage) => Condition::Stage(stage, *equal),
                None => fail,
            },
            Expression::Not(inner) => Condition::Not(Box::new(self.condition(inner, bindings))),
            Expression::And(parts) => Condition::And(parts.iter().map(|p| self.condition(p, bindings)).collect()),
            Expression::Or(parts) => Condition::Or(parts.iter().map(|p| self.condition(p, bindings)).collect()),
            Expression::Quantified(all, parameter, body) => match self.for_each(parameter, bindings, |g, inner| g.condition(body, inner)) {
                Some(parts) if *all => Condition::And(parts),
                Some(parts) => Condition::Or(parts),
                None => fail,
            },
        }
    }

    fn expand_definition(&mut self, reference: &Reference, bindings: &Bindings) -> Condition {
        let n = reference.name.text.clone();
        if self.expansion_stack.contains(&n) {
            self.errors.push(Diagnostic::error(format!("definition `{n}` refers to itself"), reference.span.clone(), "recursive use"));
            return Condition::Constant(false);
        }

        let (parameters, body) = (self.definitions[&n].parameters, self.definitions[&n].body);
        let types = self.parameter_types(parameters);
        if types.len() != parameters.len() {
            return Condition::Constant(false);
        }

        let Some(arguments) = self.arguments(reference, &types, bindings) else {
            return Condition::Constant(false);
        };

        let inner: Bindings = parameters.iter().map(|p| p.name.text.clone()).zip(arguments).collect();
        self.expansion_stack.push(n);
        let out = self.condition(body, &inner);
        self.expansion_stack.pop();
        out
    }

    fn counter(&mut self, reference: &Reference, bindings: &Bindings) -> Option<usize> {
        let n = &reference.name.text;
        let stage = match &reference.stage {
            Some(name) => Some(self.stage(name)?),
            None => None,
        };

        let hits: Vec<usize> = (0..self.schemas.len())
            .filter(|&i| self.schemas[i].written.name.text == *n && stage.is_none_or(|s| self.schemas[i].stage == s))
            .collect();

        let schema = match hits.as_slice() {
            [schema] => *schema,
            [] => {
                self.errors.push(unknown("rule", &reference.name));
                return None;
            }
            _ => {
                self.errors.push(Diagnostic::error(format!("rule name `{n}` is used in several stages"), reference.span.clone(), "ambiguous")
                    .note(format!("write `fired(<stage>.{n})`")));
                return None;
            }
        };

        if self.schemas[schema].counters.is_empty() {
            self.errors.push(Diagnostic::error(format!("rule `{n}` has no `max`, so `fired` cannot read it"), reference.span.clone(), "not counted")
                .note(format!("write `rule {n} max <N>: ...`, or make it an `offer rule`")));
            return None;
        }

        let types = self.schemas[schema].types.clone();
        let arguments = self.arguments(reference, &types, bindings)?;
        self.schemas[schema].counters.get(&arguments).copied()
    }

    fn hidden(&mut self, name: String, max: i64) -> usize {
        self.variables.push(Variable { name, is_flag: false, hidden: true, min: 0, max, initial: 0, clamp: false });
        self.variables.len() - 1
    }

    fn declare_schemas(&mut self, items: &'a [Item]) -> Vec<Schema> {
        let mut seen = HashSet::new();
        let mut schemas = Vec::new();
        for item in items {
            let Item::Stage(stage_name, rules) = item else {
                continue;
            };

            let Some(&stage) = self.stage_index.get(&stage_name.text) else {
                continue;
            };

            if self.stages[stage].span != stage_name.span {
                continue;
            }

            for written in rules {
                if !seen.insert((stage, written.name.text.clone())) {
                    self.errors.push(duplicate("rule", &written.name));
                    continue;
                }

                if written.kind == RuleKind::Offer && written.max.is_some() {
                    self.errors.push(Diagnostic::error("an `offer rule` is decided once and takes no `max`", written.name.span.clone(), "offer"));
                }

                if written.weight == Some(0) {
                    self.errors.push(Diagnostic::error("`weight` must be at least 1", written.name.span.clone(), "weight 0"));
                }

                let types = self.parameter_types(&written.parameters);
                let max = if written.kind == RuleKind::Offer { Some(1) } else { written.max };
                let (mut counters, mut decided) = (HashMap::new(), HashMap::new());
                for arguments in self.combinations(&types) {
                    let instance = format!("{}.{}", stage_name.text, self.instance_name(&written.name.text, &arguments));
                    if let Some(max) = max {
                        counters.insert(arguments.clone(), self.hidden(format!("fired({instance})"), max));
                    }

                    if written.kind == RuleKind::Offer {
                        decided.insert(arguments.clone(), self.hidden(format!("decided({instance})"), 1));
                    }
                }

                schemas.push(Schema { name: format!("{}.{}", stage_name.text, written.name.text), span: written.name.span.clone() });
                self.schemas.push(SchemaEntry { stage, written, types, counters, decided });
            }
        }

        schemas
    }

    fn ground_rules(&mut self) -> Vec<Rule> {
        let mut rules = Vec::new();
        for schema in 0..self.schemas.len() {
            let (stage, written, types) = (self.schemas[schema].stage, self.schemas[schema].written, self.schemas[schema].types.clone());
            let weight = written.weight.unwrap_or(1).max(1) as u32;
            let max = if written.kind == RuleKind::Offer { Some(1) } else { written.max };
            for arguments in self.combinations(&types) {
                let bindings: Bindings = written.parameters.iter().map(|p| p.name.text.clone()).zip(arguments.iter().copied()).collect();
                let mut condition = written.condition.as_ref().map_or(Condition::Constant(true), |c| self.condition(c, &bindings));
                let mut changes = Vec::new();
                for effect in &written.effects {
                    self.effect(effect, &bindings, &mut changes);
                }

                if let (Some(&counter), Some(max)) = (self.schemas[schema].counters.get(&arguments), max) {
                    condition = Condition::And(vec![condition, Condition::Compare(Number::Variable(counter), Operator::Less, Number::Constant(max))]);
                    changes.push(Change::Add { variable: counter, amount: Number::Constant(1), span: written.name.span.clone() });
                }

                let name = self.instance_name(&written.name.text, &arguments);
                if let Some(&decided) = self.schemas[schema].decided.get(&arguments) {
                    let open = Condition::Compare(Number::Variable(decided), Operator::Equal, Number::Constant(0));
                    let decide = Change::Set { variable: decided, value: Number::Constant(1), span: written.name.span.clone() };
                    condition = Condition::And(vec![condition, open]);
                    changes.push(decide.clone());

                    // Declining has the same condition and only marks the offer as decided.
                    let declined = Rule { name: format!("{name}, declined"), schema, stage, condition: condition.clone(), changes: vec![decide], weight };
                    self.stages[stage].rules.push(rules.len());
                    rules.push(declined);
                }

                let index = rules.len();
                if written.kind == RuleKind::Fallback {
                    self.stages[stage].fallback.push(index);
                } else {
                    self.stages[stage].rules.push(index);
                }

                rules.push(Rule { name, schema, stage, condition, changes, weight });
            }
        }

        rules
    }

    fn effect(&mut self, effect: &Effect, bindings: &Bindings, out: &mut Vec<Change>) {
        match effect {
            Effect::Goto(name) => {
                if let Some(stage) = self.stage(name) {
                    out.push(Change::Goto(stage));
                }
            }
            Effect::All(parameter, inner) => {
                if let Some(groups) = self.for_each(parameter, bindings, |g, inner_bindings| {
                    let mut changes = Vec::new();
                    g.effect(inner, inner_bindings, &mut changes);
                    changes
                }) {
                    out.extend(groups.into_iter().flatten());
                }
            }
            Effect::If(condition, then, otherwise) => {
                let condition = self.condition(condition, bindings);
                let (mut then_changes, mut otherwise_changes) = (Vec::new(), Vec::new());
                for effect in then {
                    self.effect(effect, bindings, &mut then_changes);
                }

                for effect in otherwise {
                    self.effect(effect, bindings, &mut otherwise_changes);
                }

                out.push(Change::If(condition, then_changes, otherwise_changes));
            }
            Effect::Variable(reference, kind, span) => {
                let n = reference.name.text.clone();
                if !self.declarations.contains_key(&n) {
                    let what = if self.definitions.contains_key(&n) {
                        "is a condition and cannot be changed"
                    } else if self.numbers.contains_key(&n) {
                        "is a number and cannot be changed"
                    } else {
                        self.errors.push(unknown("name", &reference.name));
                        return;
                    };

                    self.errors.push(Diagnostic::error(format!("`{n}` {what}"), reference.span.clone(), "here"));
                    return;
                }

                let Some((variable, is_flag)) = self.variable(reference, bindings) else {
                    return;
                };

                let span = span.clone();
                let change = match (kind, is_flag) {
                    (EffectKind::SetFlag(on), true) => Ok(Change::Set { variable, value: Number::Constant(i64::from(*on)), span }),
                    (EffectKind::Set(value), true) => Ok(Change::Set { variable, value: self.number(value, bindings), span }),
                    (EffectKind::Add(_) | EffectKind::Subtract(_), true) => Err(Diagnostic::error(format!("`{n}` is a flag and cannot be added to"), span, "flag")
                        .note(format!("write `{n}` to set it or `not {n}` to clear it"))),
                    (EffectKind::SetFlag(true), false) => Err(Diagnostic::error(format!("`{n}` is a value and needs a change"), span, "value")
                        .note(format!("for example `{n} +1`, `{n} -1` or `{n} = 0`"))),
                    (EffectKind::SetFlag(false), false) => Err(Diagnostic::error(format!("`not` works only on flags, but `{n}` is a value"), span, "value")),
                    (EffectKind::Add(amount), false) => Ok(Change::Add { variable, amount: self.number(amount, bindings), span }),
                    // `캡 - 월세 - 빚` subtracts both: only the first term flips its sign.
                    (EffectKind::Subtract(amount), false) => {
                        let mut negated = amount.clone();
                        negated.terms[0].0 = -negated.terms[0].0;
                        Ok(Change::Add { variable, amount: self.number(&negated, bindings), span })
                    }
                    (EffectKind::Set(value), false) => Ok(Change::Set { variable, value: self.number(value, bindings), span }),
                };

                match change {
                    Ok(change) => out.push(change),
                    Err(diagnostic) => self.errors.push(diagnostic),
                }
            }
        }
    }

    #[allow(clippy::type_complexity)]
    fn named(
        &mut self,
        items: &[Item],
        pick: impl Fn(&Item) -> Option<(&Name, Option<&Expression>, &[(crate::parse::Span, Expression)])>,
    ) -> Vec<NamedCondition> {
        let mut out: Vec<NamedCondition> = Vec::new();
        for item in items {
            let Some((name, expression, parts)) = pick(item) else {
                continue;
            };

            if out.iter().any(|n| n.name == name.text) {
                self.errors.push(duplicate("name", name));
                continue;
            }

            let condition = expression.map_or(Condition::Constant(true), |e| self.condition(e, &Bindings::new()));

            // The parts repeat the whole condition, whose errors are already reported.
            let reported = self.errors.len();
            let parts = if parts.len() > 1 { parts.iter().map(|(span, part)| (span.clone(), self.condition(part, &Bindings::new()))).collect() } else { Vec::new() };
            self.errors.truncate(reported);
            out.push(NamedCondition { name: name.text.clone(), span: name.span.clone(), condition, parts });
        }

        out
    }
}
