use std::collections::{HashMap, HashSet};

use crate::diagnostic::Diagnostic;
use crate::model::{Change, Condition, Model, NamedCondition, Rule, Scenario, Schema, Stage, State, Variable};
use crate::parse::{Effect, EffectKind, Expression, Item, Name, Operator, Parameter, Reference, Rule as WrittenRule, Span};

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
    counters: HashMap<Vec<usize>, usize>,
}

#[derive(Default)]
struct Grounder<'a> {
    types: Vec<TypeEntry>,
    type_index: HashMap<String, usize>,
    constants: Vec<Constant>,
    constant_index: HashMap<String, usize>,
    declarations: HashMap<String, Declaration>,
    definitions: HashMap<String, Definition<'a>>,
    variables: Vec<Variable>,
    stages: Vec<Stage>,
    stage_index: HashMap<String, usize>,
    schemas: Vec<SchemaEntry<'a>>,
    definition_stack: Vec<String>,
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
            Item::Flag(name, types) => g.declare_variable(name, types, true, 0, 1, None),
            Item::Value(name, types, min, max, initial) => g.declare_variable(name, types, false, *min, *max, initial.as_ref()),
            Item::Define(name, parameters, body) => {
                if g.taken(name) {
                    continue;
                }

                g.definitions.insert(name.text.clone(), Definition { parameters, body });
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
    let mut seen = HashSet::new();
    let mut schemas = Vec::new();
    for item in items {
        let Item::Stage(stage_name, rules) = item else {
            continue;
        };

        let Some(&stage) = g.stage_index.get(&stage_name.text) else {
            continue;
        };

        if g.stages[stage].span != stage_name.span {
            continue;
        }

        for written in rules {
            if !seen.insert((stage, written.name.text.clone())) {
                g.errors.push(duplicate("rule", &written.name));
                continue;
            }

            let types = g.parameter_types(&written.parameters);
            let mut counters = HashMap::new();
            if let Some(max) = written.max {
                for arguments in g.combinations(&types) {
                    counters.insert(arguments.clone(), g.variables.len());
                    let name = format!("fired({}.{})", stage_name.text, g.instance_name(&written.name.text, &arguments));
                    g.variables.push(Variable { name, is_flag: false, hidden: true, min: 0, max, initial: 0 });
                }
            }

            schemas.push(Schema { name: format!("{}.{}", stage_name.text, written.name.text), span: written.name.span.clone() });
            g.schemas.push(SchemaEntry { stage, written, types, counters });
        }
    }

    let mut rules = Vec::new();
    for schema in 0..g.schemas.len() {
        let (stage, written, types) = (g.schemas[schema].stage, g.schemas[schema].written, g.schemas[schema].types.clone());
        for arguments in g.combinations(&types) {
            let bindings: Bindings = written.parameters.iter().map(|p| p.name.text.clone()).zip(arguments.iter().copied()).collect();
            let mut condition = written.condition.as_ref().map_or(Condition::Constant(true), |c| g.condition(c, &bindings));
            let mut changes = Vec::new();
            for effect in &written.effects {
                g.effect(effect, &bindings, &mut changes);
            }

            if let (Some(&counter), Some(max)) = (g.schemas[schema].counters.get(&arguments), written.max) {
                condition = Condition::And(vec![condition, Condition::Compare { variable: counter, operator: Operator::Less, value: max }]);
                changes.push(Change::Add { variable: counter, delta: 1, span: written.name.span.clone() });
            }

            let index = rules.len();
            if written.fallback {
                g.stages[stage].fallback.push(index);
            } else {
                g.stages[stage].rules.push(index);
            }

            rules.push(Rule { name: g.instance_name(&written.name.text, &arguments), schema, stage, condition, changes });
        }
    }

    let endings = g.named(items, |item| match item {
        Item::Ending(name, condition) => Some((name, condition.as_ref())),
        _ => None,
    });
    let invariants = g.named(items, |item| match item {
        Item::Invariant(name, condition) => Some((name, Some(condition))),
        _ => None,
    });

    let mut scenarios = Vec::new();
    if let Some(Some(stage)) = start {
        let mut state: State = vec![stage as i64];
        state.extend(g.variables.iter().map(|v| v.initial));
        scenarios.push(Scenario { name: "start".to_string(), state });
        for item in items {
            if let Item::Scenario(name, effects) = item {
                g.scenario(name, effects, &mut scenarios);
            }
        }
    } else if start.is_none() {
        g.errors.push(Diagnostic::error("missing `start`", 0..0, "here").note("add `start <stage>` to name the first stage"));
    }

    if !g.errors.is_empty() {
        return Err(g.errors);
    }

    Ok(Model { variables: g.variables, stages: g.stages, schemas, rules, endings, invariants, scenarios })
}

fn duplicate(what: &str, name: &Name) -> Diagnostic {
    Diagnostic::error(format!("{what} `{}` is declared twice", name.text), name.span.clone(), "second declaration")
}

fn unknown(what: &str, name: &Name) -> Diagnostic {
    Diagnostic::error(format!("unknown {what} `{}`", name.text), name.span.clone(), "not declared")
}

impl Grounder<'_> {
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

    // Flags, values and definitions share one namespace.
    fn taken(&mut self, name: &Name) -> bool {
        let hit = self.declarations.contains_key(&name.text) || self.definitions.contains_key(&name.text);
        if hit {
            self.errors.push(duplicate("name", name));
        }

        hit
    }

    fn declare_variable(&mut self, name: &Name, types: &[Name], is_flag: bool, min: i64, max: i64, initial: Option<&(i64, Span)>) {
        if self.taken(name) {
            return;
        }

        let types: Vec<usize> = types.iter().filter_map(|t| self.type_of(t)).collect();
        if min > max {
            self.errors.push(Diagnostic::error(format!("range of `{}` is empty", name.text), name.span.clone(), "lower bound is above upper bound"));
        }

        let initial = match initial {
            Some((n, span)) => {
                if *n < min || *n > max {
                    self.errors.push(Diagnostic::error(format!("start value of `{}` is outside {min}..{max}", name.text), span.clone(), "out of range"));
                }

                *n
            }
            None => min,
        };

        self.declarations.insert(name.text.clone(), Declaration { base: self.variables.len(), types: types.clone(), is_flag });
        for arguments in self.combinations(&types) {
            let name = self.instance_name(&name.text, &arguments);
            self.variables.push(Variable { name, is_flag, hidden: false, min, max, initial });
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

    fn condition(&mut self, expression: &Expression, bindings: &Bindings) -> Condition {
        let fail = Condition::Constant(false);
        match expression {
            Expression::Atom(reference) => {
                if self.reject_stage_prefix(reference) {
                    return fail;
                }

                let n = &reference.name.text;
                if let Some(declaration) = self.declarations.get(n) {
                    let (is_flag, types) = (declaration.is_flag, declaration.types.clone());
                    if !is_flag {
                        self.errors.push(Diagnostic::error(format!("`{n}` is a value and needs a comparison"), reference.span.clone(), "value")
                            .note(format!("for example `{n} >= 1`")));
                        return fail;
                    }

                    let Some(arguments) = self.arguments(reference, &types, bindings) else {
                        return fail;
                    };

                    let variable = self.variable_index(&self.declarations[n], &arguments);
                    return Condition::Compare { variable, operator: Operator::Equal, value: 1 };
                }

                if self.definitions.contains_key(n) {
                    return self.expand_definition(reference, bindings);
                }

                self.errors.push(unknown("name", &reference.name));
                fail
            }
            Expression::Compare(reference, operator, value) => {
                if self.reject_stage_prefix(reference) {
                    return fail;
                }

                let n = &reference.name.text;
                let Some(declaration) = self.declarations.get(n) else {
                    if self.definitions.contains_key(n) {
                        self.errors.push(Diagnostic::error(format!("`{n}` is a definition and cannot be compared"), reference.span.clone(), "definition"));
                    } else {
                        self.errors.push(unknown("name", &reference.name));
                    }

                    return fail;
                };

                let (is_flag, types) = (declaration.is_flag, declaration.types.clone());
                if is_flag {
                    self.errors.push(Diagnostic::error(format!("`{n}` is a flag and cannot be compared"), reference.span.clone(), "flag")
                        .note(format!("write `{n}` or `not {n}`")));
                    return fail;
                }

                let Some(arguments) = self.arguments(reference, &types, bindings) else {
                    return fail;
                };

                Condition::Compare { variable: self.variable_index(&self.declarations[n], &arguments), operator: *operator, value: *value }
            }
            Expression::Fired(reference, operator, value) => {
                // `fired` is a contextual keyword: a variable with that name wins, as `fired(argument) OP n`.
                if self.declarations.contains_key("fired") && reference.stage.is_none() && reference.arguments.is_empty() {
                    let name = Name { text: "fired".to_string(), span: reference.span.clone() };
                    let as_variable = Reference { stage: None, name, arguments: vec![reference.name.clone()], span: reference.span.clone() };
                    return self.condition(&Expression::Compare(as_variable, *operator, *value), bindings);
                }

                match self.counter(reference, bindings) {
                    Some(variable) => Condition::Compare { variable, operator: *operator, value: *value },
                    None => fail,
                }
            }
            Expression::Same(a, equal, b) => match (self.constant(a, bindings), self.constant(b, bindings)) {
                (Some(x), Some(y)) => Condition::Constant((x == y) == *equal),
                _ => fail,
            },
            Expression::Not(inner) => Condition::Not(Box::new(self.condition(inner, bindings))),
            Expression::And(parts) => Condition::And(parts.iter().map(|p| self.condition(p, bindings)).collect()),
            Expression::Or(parts) => Condition::Or(parts.iter().map(|p| self.condition(p, bindings)).collect()),
            Expression::Quantified(all, parameter, body) => {
                let Some(type_index) = self.type_of(&parameter.type_name) else {
                    return fail;
                };

                let mut parts = Vec::new();
                for constant in self.types[type_index].constants.clone() {
                    let mut inner = bindings.clone();
                    inner.insert(parameter.name.text.clone(), constant);
                    parts.push(self.condition(body, &inner));
                }

                if *all { Condition::And(parts) } else { Condition::Or(parts) }
            }
        }
    }

    fn expand_definition(&mut self, reference: &Reference, bindings: &Bindings) -> Condition {
        let n = reference.name.text.clone();
        if self.definition_stack.contains(&n) {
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
        self.definition_stack.push(n);
        let out = self.condition(body, &inner);
        self.definition_stack.pop();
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

        if self.schemas[schema].written.max.is_none() {
            self.errors.push(Diagnostic::error(format!("rule `{n}` has no `max`, so `fired` cannot read it"), reference.span.clone(), "not counted")
                .note(format!("write `rule {n} max <N>: ...`")));
            return None;
        }

        let types = self.schemas[schema].types.clone();
        let arguments = self.arguments(reference, &types, bindings)?;
        self.schemas[schema].counters.get(&arguments).copied()
    }

    fn effect(&mut self, effect: &Effect, bindings: &Bindings, out: &mut Vec<Change>) {
        match effect {
            Effect::Goto(name) => {
                if let Some(stage) = self.stage(name) {
                    out.push(Change::Goto(stage));
                }
            }
            Effect::All(parameter, inner) => {
                let Some(type_index) = self.type_of(&parameter.type_name) else {
                    return;
                };

                for constant in self.types[type_index].constants.clone() {
                    let mut bindings = bindings.clone();
                    bindings.insert(parameter.name.text.clone(), constant);
                    self.effect(inner, &bindings, out);
                }
            }
            Effect::Variable(reference, kind, span) => {
                if self.reject_stage_prefix(reference) {
                    return;
                }

                let n = &reference.name.text;
                let Some(declaration) = self.declarations.get(n) else {
                    if self.definitions.contains_key(n) {
                        self.errors.push(Diagnostic::error(format!("`{n}` is a definition and cannot be changed"), reference.span.clone(), "definition"));
                    } else {
                        self.errors.push(unknown("name", &reference.name));
                    }

                    return;
                };

                let (is_flag, types) = (declaration.is_flag, declaration.types.clone());
                let Some(arguments) = self.arguments(reference, &types, bindings) else {
                    return;
                };

                let variable = self.variable_index(&self.declarations[n], &arguments);
                let span = span.clone();
                let change = match (kind, is_flag) {
                    (EffectKind::SetFlag(on), true) => Ok(Change::Set { variable, value: i64::from(*on), span }),
                    (EffectKind::Set(value @ (0 | 1)), true) => Ok(Change::Set { variable, value: *value, span }),
                    (EffectKind::Set(_), true) => Err(Diagnostic::error(format!("flag `{n}` can only be set to 0 or 1"), span, "flag")),
                    (EffectKind::Add(_), true) => Err(Diagnostic::error(format!("`{n}` is a flag and cannot be added to"), span, "flag")
                        .note(format!("write `{n}` to set it or `not {n}` to clear it"))),
                    (EffectKind::SetFlag(true), false) => Err(Diagnostic::error(format!("`{n}` is a value and needs a change"), span, "value")
                        .note(format!("for example `{n} +1`, `{n} -1` or `{n} = 0`"))),
                    (EffectKind::SetFlag(false), false) => Err(Diagnostic::error(format!("`not` works only on flags, but `{n}` is a value"), span, "value")),
                    (EffectKind::Add(delta), false) => Ok(Change::Add { variable, delta: *delta, span }),
                    (EffectKind::Set(value), false) => Ok(Change::Set { variable, value: *value, span }),
                };

                match change {
                    Ok(change) => out.push(change),
                    Err(diagnostic) => self.errors.push(diagnostic),
                }
            }
        }
    }

    fn named(&mut self, items: &[Item], pick: impl Fn(&Item) -> Option<(&Name, Option<&Expression>)>) -> Vec<NamedCondition> {
        let mut out: Vec<NamedCondition> = Vec::new();
        for item in items {
            let Some((name, expression)) = pick(item) else {
                continue;
            };

            if out.iter().any(|n| n.name == name.text) {
                self.errors.push(duplicate("name", name));
                continue;
            }

            let condition = expression.map_or(Condition::Constant(true), |e| self.condition(e, &Bindings::new()));
            out.push(NamedCondition { name: name.text.clone(), span: name.span.clone(), condition });
        }

        out
    }

    // A scenario starts from the `start` state and applies its effects once.
    fn scenario(&mut self, name: &Name, effects: &[Effect], scenarios: &mut Vec<Scenario>) {
        if scenarios.iter().any(|s| s.name == name.text) {
            self.errors.push(duplicate("scenario", name));
            return;
        }

        let mut changes = Vec::new();
        for effect in effects {
            self.effect(effect, &Bindings::new(), &mut changes);
        }

        let mut state = scenarios[0].state.clone();
        for change in &changes {
            let (variable, value, span) = match change {
                Change::Goto(stage) => {
                    state[0] = *stage as i64;
                    continue;
                }
                Change::Add { variable, delta, span } => (*variable, state[variable + 1] + delta, span),
                Change::Set { variable, value, span } => (*variable, *value, span),
            };

            let declared = &self.variables[variable];
            if value < declared.min || value > declared.max {
                self.errors.push(Diagnostic::error(
                    format!("`{}` goes out of range {}..{}", declared.name, declared.min, declared.max),
                    span.clone(),
                    format!("would become {value}"),
                ));
                continue;
            }

            state[variable + 1] = value;
        }

        scenarios.push(Scenario { name: name.text.clone(), state });
    }
}
