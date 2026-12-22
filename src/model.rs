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

    // The value, or None when it reads a masked variable, whose value the abstract state does not know.
    pub fn evaluate_masked(&self, state: &[i64], mask: &[bool]) -> Option<i64> {
        match self {
            Number::Constant(n) => Some(*n),
            Number::Variable(variable) if mask[*variable] => None,
            Number::Variable(variable) => Some(state[variable + 1]),
            Number::Sum(terms) => terms.iter().map(|(sign, term)| term.evaluate_masked(state, mask).map(|v| sign * v)).sum(),
            Number::Count(conditions) => conditions.iter().map(|c| c.evaluate_masked(state, mask)).try_fold(0, |n, c| c.map(|c| n + i64::from(c))),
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

    fn decide(parts: &[Condition], state: &[i64], mask: &[bool], deciding: bool) -> Option<bool> {
        let mut unknown = false;
        for part in parts {
            match part.evaluate_masked(state, mask) {
                Some(value) if value == deciding => return Some(deciding),
                Some(_) => {}
                None => unknown = true,
            }
        }

        if unknown { None } else { Some(!deciding) }
    }

    // Three-valued: None when the answer depends on a masked variable.
    pub fn evaluate_masked(&self, state: &[i64], mask: &[bool]) -> Option<bool> {
        match self {
            Condition::Compare(left, operator, right) => Some(operator.evaluate(left.evaluate_masked(state, mask)?, right.evaluate_masked(state, mask)?)),
            Condition::Not(inner) => inner.evaluate_masked(state, mask).map(|b| !b),
            // `&&`: one false part decides; otherwise an unknown part leaves it unknown. `||` the same with true.
            Condition::And(parts) => Self::decide(parts, state, mask, false),
            Condition::Or(parts) => Self::decide(parts, state, mask, true),
            _ => Some(self.evaluate(state)),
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
    // The choice that turns an offer down, which does not count as the offer firing.
    pub declines: bool,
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

// A choice in an abstract state, where masked counters are unknown.
pub struct MaskedStep {
    pub rule: usize,
    // Taken in every real state behind this abstract one; otherwise only in some.
    pub sure: bool,
    pub next: Result<State, RangeError>,
}

impl Model {
    // What `rule` does in a real state if it is one of `steps`' choices there; None when it is not.
    pub fn step(&self, state: &State, rule: usize) -> Option<Result<State, RangeError>> {
        let stage = &self.stages[state[0] as usize];
        let holds = |r: &usize| self.rules[*r].condition.evaluate(state);
        let applies = holds(&rule) && (stage.rules.contains(&rule) || (stage.fallback.contains(&rule) && !stage.rules.iter().any(holds)));
        applies.then(|| self.apply(&self.rules[rule].changes, state))
    }

    // `steps` over an abstract state: masked variables are unknown and stay at their start value.
    // The flag is true when a real state behind this one may have no choice that stays in range, so may stop, while this one cannot tell.
    pub fn masked_steps(&self, state: &State, mask: &[bool]) -> (Vec<MaskedStep>, bool) {
        let stage = &self.stages[state[0] as usize];
        let judge = |rules: &[usize]| -> Vec<(usize, Option<bool>)> {
            rules.iter().map(|&rule| (rule, self.rules[rule].condition.evaluate_masked(state, mask))).filter(|(_, holds)| *holds != Some(false)).collect()
        };

        // A masked variable keeps its value: the abstract state does not track it.
        let step = |&(rule, holds): &(usize, Option<bool>), sure: bool| {
            let next = self.apply(&self.rules[rule].changes, state).map(|mut next| {
                mask.iter().enumerate().filter(|(_, masked)| **masked).for_each(|(v, _)| next[v + 1] = state[v + 1]);
                next
            });
            MaskedStep { rule, sure: sure && holds == Some(true), next }
        };

        // A real state takes the sure choices and some of the unsure ones; it stops when none of those stays in range.
        // So it may stop exactly when the sure choices all go out of range and some unsure choice could be what is left.
        let may_stop = |steps: &[MaskedStep]| steps.iter().any(|s| !s.sure) && !steps.iter().any(|s| s.sure && s.next.is_ok());

        let main = judge(&stage.rules);
        if main.iter().any(|(_, holds)| *holds == Some(true)) {
            let steps: Vec<MaskedStep> = main.iter().map(|c| step(c, true)).collect();
            let maybe_stop = may_stop(&steps);
            return (steps, maybe_stop);
        }

        // No main rule surely applies: fallback rules surely apply only when every main rule surely does not.
        let fallback = judge(&stage.fallback);
        let fallback_steps: Vec<MaskedStep> = fallback.iter().map(|c| step(c, main.is_empty())).collect();
        if main.is_empty() {
            let maybe_stop = may_stop(&fallback_steps);
            return (fallback_steps, maybe_stop);
        }

        // Some main rules may apply. A real state stops if those that do all go out of range,
        // or if none does and no fallback rule surely holds and stays in range.
        let mut out: Vec<MaskedStep> = main.iter().map(|c| step(c, true)).collect();
        let fallback_holds = fallback.iter().zip(&fallback_steps).any(|((_, holds), s)| *holds == Some(true) && s.next.is_ok());
        let maybe_stop = out.iter().any(|s| s.next.is_err()) || !fallback_holds;
        out.extend(fallback_steps);
        (out, maybe_stop)
    }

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
