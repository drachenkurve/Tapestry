use crate::parse::{Operator, Span};

// A grounded condition over variable indices; parameters and definitions are already expanded.
#[derive(Debug, Clone)]
pub enum Condition {
    Constant(bool),
    Compare { variable: usize, operator: Operator, value: i64 },
    Not(Box<Condition>),
    And(Vec<Condition>),
    Or(Vec<Condition>),
}

impl Condition {
    pub fn evaluate(&self, state: &[i64]) -> bool {
        match self {
            Condition::Constant(b) => *b,
            Condition::Compare { variable, operator, value } => operator.evaluate(state[variable + 1], *value),
            Condition::Not(inner) => !inner.evaluate(state),
            Condition::And(parts) => parts.iter().all(|c| c.evaluate(state)),
            Condition::Or(parts) => parts.iter().any(|c| c.evaluate(state)),
        }
    }
}

// A grounded effect.
#[derive(Debug, Clone)]
pub enum Change {
    Add { variable: usize, delta: i64, span: Span },
    Set { variable: usize, value: i64, span: Span },
    Goto(usize),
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
}

#[derive(Debug)]
pub struct NamedCondition {
    pub name: String,
    pub span: Span,
    pub condition: Condition,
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

pub struct Step {
    pub rule: usize,
    // Err holds the change index and the out-of-range value it would produce.
    pub next: Result<State, (usize, i64)>,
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

    pub fn apply(&self, changes: &[Change], state: &State) -> Result<State, (usize, i64)> {
        let mut next = state.clone();
        for (i, change) in changes.iter().enumerate() {
            let (variable, value) = match change {
                Change::Goto(stage) => {
                    next[0] = *stage as i64;
                    continue;
                }
                Change::Add { variable, delta, .. } => (*variable, next[variable + 1] + delta),
                Change::Set { variable, value, .. } => (*variable, *value),
            };

            let declared = &self.variables[variable];
            if value < declared.min || value > declared.max {
                return Err((i, value));
            }

            next[variable + 1] = value;
        }

        Ok(next)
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
