use crate::diagnostic::Diagnostic;
use crate::parse::{Operator, Span};

// A grounded integer expression: constants, variables, sums and counts of conditions.
#[derive(Debug, Clone)]
pub enum Number {
    Constant(i64),
    Variable(usize),
    Sum(Vec<(i64, Number)>),
    Count(Vec<Condition>),
}

impl Number {
    pub fn evaluate(&self, state: &[i64]) -> i64 {
        match self {
            Number::Constant(n) => *n,
            Number::Variable(variable) => state[variable + 1],
            Number::Sum(terms) => terms.iter().map(|(sign, term)| sign * term.evaluate(state)).sum(),
            Number::Count(conditions) => conditions.iter().filter(|c| c.evaluate(state)).count() as i64,
        }
    }
}

// A grounded condition; parameters and consts are already expanded.
#[derive(Debug, Clone)]
pub enum Condition {
    Constant(bool),
    Compare(Number, Operator, Number),
    Stage(usize, bool),
    Not(Box<Condition>),
    And(Vec<Condition>),
    Or(Vec<Condition>),
}

impl Condition {
    pub fn evaluate(&self, state: &[i64]) -> bool {
        match self {
            Condition::Constant(b) => *b,
            Condition::Compare(left, operator, right) => operator.evaluate(left.evaluate(state), right.evaluate(state)),
            Condition::Stage(stage, equal) => (state[0] == *stage as i64) == *equal,
            Condition::Not(inner) => !inner.evaluate(state),
            Condition::And(parts) => parts.iter().all(|c| c.evaluate(state)),
            Condition::Or(parts) => parts.iter().any(|c| c.evaluate(state)),
        }
    }
}

// A grounded effect.
#[derive(Debug, Clone)]
pub enum Change {
    Add { variable: usize, amount: Number, span: Span },
    Set { variable: usize, value: Number, span: Span },
    Move(usize),
    If(Condition, Vec<Change>, Vec<Change>),
}

// The type of a value: a bool is stored as 0 or 1, an enum value as the position of its constant.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum ValueKind {
    Bool,
    Int,
    // Index into `Model::enums`.
    Enum(usize),
}

#[derive(Debug)]
pub struct Variable {
    pub name: String,
    pub kind: ValueKind,
    // Rule counters and offer decisions the grounder adds; never shown.
    pub hidden: bool,
    pub min: i64,
    pub max: i64,
    pub initial: i64,
    // Out-of-range results stop at the bound instead of being an error.
    pub clamp: bool,
    // The declared name; every instance of an indexed declaration shares it.
    // A hidden counter points at the name of its rule.
    pub declaration: Span,
}

#[derive(Debug)]
pub struct Stage {
    pub name: String,
    pub span: Span,
    pub rules: Vec<usize>,
    pub fallback: Vec<usize>,
}

// One rule as written; grounding may turn it into several Rule instances.
#[derive(Debug)]
pub struct Schema {
    pub name: String,
    pub span: Span,
}

#[derive(Debug)]
pub struct Rule {
    pub name: String,
    pub schema: usize,
    pub stage: usize,
    pub condition: Condition,
    pub changes: Vec<Change>,
    pub weight: u32,
}

#[derive(Debug)]
pub struct NamedCondition {
    pub name: String,
    pub span: Span,
    pub condition: Condition,
    // Top-level `&&` pieces with their source spans, for explaining an unreachable ending.
    pub parts: Vec<(Span, Condition)>,
}

// A starting state; the first one comes from `start`, the others from `checkpoint`.
#[derive(Debug)]
pub struct Checkpoint {
    pub name: String,
    pub state: State,
}

#[derive(Debug)]
pub struct Model {
    // The constant names of each enum, in declaration order.
    pub enums: Vec<Vec<String>>,
    pub variables: Vec<Variable>,
    pub stages: Vec<Stage>,
    pub schemas: Vec<Schema>,
    pub rules: Vec<Rule>,
    pub endings: Vec<NamedCondition>,
    pub asserts: Vec<Assert>,
    // Conditions under `always(...)` and `sometimes(...)`, indexed by Check.
    pub always: Vec<Condition>,
    pub sometimes: Vec<Condition>,
    pub checkpoints: Vec<Checkpoint>,
}

// A grounded `assert`: a claim about the search results.
#[derive(Debug, Clone)]
pub enum Check {
    Always(usize),
    Sometimes(usize),
    Reachable(usize),
    Fires(usize),
    Not(Box<Check>),
    And(Vec<Check>),
    Or(Vec<Check>),
}

impl Check {
    pub fn evaluate(&self, leaf: &impl Fn(&Check) -> bool) -> bool {
        match self {
            Check::Not(inner) => !inner.evaluate(leaf),
            Check::And(parts) => parts.iter().all(|c| c.evaluate(leaf)),
            Check::Or(parts) => parts.iter().any(|c| c.evaluate(leaf)),
            _ => leaf(self),
        }
    }

    // Every `always`, `sometimes`, `reachable` and `fires` inside, in order.
    pub fn leaves(&self) -> Vec<&Check> {
        match self {
            Check::Not(inner) => inner.leaves(),
            Check::And(parts) | Check::Or(parts) => parts.iter().flat_map(Check::leaves).collect(),
            _ => vec![self],
        }
    }
}

#[derive(Debug)]
pub struct Assert {
    pub name: String,
    pub span: Span,
    pub check: Check,
}

// State layout: [stage, variable 0, variable 1, ...].
pub type State = Vec<i64>;

// A change that would push a variable outside its range.
#[derive(Debug, Clone)]
pub struct RangeError {
    pub variable: usize,
    pub value: i64,
    pub span: Span,
}

impl RangeError {
    pub fn diagnostic(&self, model: &Model) -> Diagnostic {
        let variable = &model.variables[self.variable];
        Diagnostic::error(format!("`{}` goes out of range {}..{}", variable.name, variable.min, variable.max), self.span.clone(), format!("would become {}", self.value))
    }
}

pub struct Step {
    pub rule: usize,
    pub next: Result<State, RangeError>,
}

impl Model {
    // Choices from a state: the stage's rules that apply, or its fallback rules when none do.
    pub fn steps(&self, state: &State) -> Vec<Step> {
        let stage = &self.stages[state[0] as usize];
        for group in [&stage.rules, &stage.fallback] {
            let out: Vec<Step> = group
                .iter()
                .filter(|&&rule| self.rules[rule].condition.evaluate(state))
                .map(|&rule| Step { rule, next: self.apply(&self.rules[rule].changes, state) })
                .collect();

            if !out.is_empty() {
                return out;
            }
        }

        Vec::new()
    }

    // Changes run in order; each one sees the state left by the ones before it.
    pub fn apply(&self, changes: &[Change], state: &State) -> Result<State, RangeError> {
        let mut next = state.clone();
        self.apply_into(changes, &mut next)?;
        Ok(next)
    }

    fn apply_into(&self, changes: &[Change], next: &mut State) -> Result<(), RangeError> {
        for change in changes {
            let (variable, value, span) = match change {
                Change::Move(stage) => {
                    next[0] = *stage as i64;
                    continue;
                }
                Change::If(condition, then, otherwise) => {
                    let branch = if condition.evaluate(next) { then } else { otherwise };
                    self.apply_into(branch, next)?;
                    continue;
                }
                Change::Add { variable, amount, span } => (*variable, next[variable + 1] + amount.evaluate(next), span),
                Change::Set { variable, value, span } => (*variable, value.evaluate(next), span),
            };

            let declared = &self.variables[variable];
            let value = if declared.clamp { value.clamp(declared.min, declared.max) } else { value };
            if value < declared.min || value > declared.max {
                return Err(RangeError { variable, value, span: span.clone() });
            }

            next[variable + 1] = value;
        }

        Ok(())
    }

    pub fn format(&self, kind: ValueKind, value: i64) -> String {
        match kind {
            ValueKind::Bool => (value == 1).to_string(),
            ValueKind::Int => value.to_string(),
            ValueKind::Enum(enumeration) => self.enums[enumeration][value as usize].clone(),
        }
    }

    // The stage and the declared variables, without the hidden rule counters and offer decisions.
    pub fn visible(&self, state: &State) -> State {
        let hidden = self.variables.iter().map(|v| v.hidden);
        std::iter::once(state[0]).chain(state[1..].iter().zip(hidden).filter(|(_, hidden)| !hidden).map(|(value, _)| *value)).collect()
    }

    pub fn ending(&self, state: &State) -> Option<usize> {
        self.endings.iter().position(|ending| ending.condition.evaluate(state))
    }

    pub fn rule_label(&self, rule: usize) -> String {
        let rule = &self.rules[rule];
        format!("{}::{}", self.stages[rule.stage].name, rule.name)
    }

    pub fn describe_state(&self, state: &State) -> String {
        let mut out = format!("stage `{}`", self.stages[state[0] as usize].name);
        for (variable, value) in self.variables.iter().zip(&state[1..]) {
            if variable.hidden {
                continue;
            }

            out += &format!(", {} = {}", variable.name, self.format(variable.kind, *value));
        }

        out
    }
}
