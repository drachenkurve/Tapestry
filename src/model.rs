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

// A grounded condition; parameters and definitions are already expanded.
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
    Goto(usize),
    If(Condition, Vec<Change>, Vec<Change>),
}

// A flag is a variable with range 0..1.
#[derive(Debug)]
pub struct Variable {
    pub name: String,
    pub is_flag: bool,
    pub hidden: bool,
    pub min: i64,
    pub max: i64,
    pub initial: i64,
    // Out-of-range results stop at the bound instead of being an error.
    pub clamp: bool,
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
    // Top-level `and` pieces with their source spans, for explaining an unreachable ending.
    pub parts: Vec<(Span, Condition)>,
}

// A starting state; the first one comes from `start`.
#[derive(Debug)]
pub struct Scenario {
    pub name: String,
    pub state: State,
}

#[derive(Debug)]
pub struct Model {
    pub variables: Vec<Variable>,
    pub stages: Vec<Stage>,
    pub schemas: Vec<Schema>,
    pub rules: Vec<Rule>,
    pub endings: Vec<NamedCondition>,
    pub invariants: Vec<NamedCondition>,
    pub scenarios: Vec<Scenario>,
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
                Change::Goto(stage) => {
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

    pub fn ending(&self, state: &State) -> Option<usize> {
        self.endings.iter().position(|ending| ending.condition.evaluate(state))
    }

    pub fn rule_label(&self, rule: usize) -> String {
        let rule = &self.rules[rule];
        format!("{}.{}", self.stages[rule.stage].name, rule.name)
    }

    pub fn describe_state(&self, state: &State) -> String {
        let mut out = format!("stage `{}`", self.stages[state[0] as usize].name);
        for (variable, value) in self.variables.iter().zip(&state[1..]) {
            if variable.hidden {
                continue;
            }

            if variable.is_flag {
                out += &format!(", {} = {}", variable.name, *value == 1);
            } else {
                out += &format!(", {} = {value}", variable.name);
            }
        }

        out
    }
}
