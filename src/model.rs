use crate::diagnostic::Diagnostic;
use crate::parse::{Operator, Span};

// One step of a grounded expression. Steps work on a running number and on an answer, the last condition that was decided.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Op {
    // Adds this many times a variable.
    Add(i64, u32),
    AddConstant(i64),
    // Answers how the running number compares with a constant, and goes back to 0.
    Test(Operator, i64),
    // The same for one variable, without the running number.
    TestVariable(u32, Operator, i64),
    // Whether the play is in this stage, or whether it is not.
    Stage(u32, bool),
    Constant(bool),
    Flip,
    // Goes on at another step if the answer is this.
    SkipIf(bool, u32),
    // Puts the running number aside while a condition is decided, and `Count` takes it back, plus this much if the condition holds.
    Save,
    Count(i64),
}

// A grounded expression as a row of steps; parameters and consts are already filled in.
// A row in place of a tree: it is worked out in one loop, however deep the written expression nests.
#[derive(Debug, Clone)]
pub struct Code(pub Vec<Op>);

// Running numbers put aside; most expressions need very few at once.
#[derive(Default)]
struct Saved {
    few: [i64; 4],
    count: usize,
    more: Vec<i64>,
}

impl Saved {
    fn push(&mut self, number: i64) {
        match self.few.get_mut(self.count) {
            Some(place) => *place = number,
            None => self.more.push(number),
        }

        self.count += 1;
    }

    fn pop(&mut self) -> i64 {
        self.count -= 1;
        match self.few.get(self.count) {
            Some(number) => *number,
            None => self.more.pop().unwrap_or(0),
        }
    }
}

impl Code {
    // The value of a number.
    pub fn value(&self, state: &[i64]) -> i64 {
        self.run(state).0
    }

    // Whether a condition holds.
    pub fn holds(&self, state: &[i64]) -> bool {
        self.run(state).1
    }

    fn run(&self, state: &[i64]) -> (i64, bool) {
        let (mut number, mut answer, mut at) = (0, true, 0);
        let mut saved = Saved::default();
        while let Some(op) = self.0.get(at) {
            at += 1;
            match *op {
                Op::Add(times, variable) => number += times * state[variable as usize + 1],
                Op::AddConstant(n) => number += n,
                Op::Test(operator, n) => {
                    answer = operator.evaluate(number, n);
                    number = 0;
                }
                Op::TestVariable(variable, operator, n) => answer = operator.evaluate(state[variable as usize + 1], n),
                Op::Stage(stage, equal) => answer = (state[0] == i64::from(stage)) == equal,
                Op::Constant(constant) => answer = constant,
                Op::Flip => answer = !answer,
                Op::SkipIf(when, to) => {
                    if answer == when {
                        at = to as usize;
                    }
                }
                Op::Save => saved.push(std::mem::take(&mut number)),
                Op::Count(times) => number = saved.pop() + if answer { times } else { 0 },
            }
        }

        (number, answer)
    }

    // The variables it looks at, some of them more than once.
    pub fn reads(&self) -> impl Iterator<Item = usize> {
        self.0.iter().filter_map(|op| match op {
            Op::Add(_, variable) | Op::TestVariable(variable, ..) => Some(*variable as usize),
            _ => None,
        })
    }
}

// One step of a grounded effect.
#[derive(Debug, Clone)]
pub enum Change {
    Add { variable: usize, amount: Code, span: Span },
    Set { variable: usize, value: Code, span: Span },
    Move(usize),
    // Goes on at another step if the condition does not hold.
    Unless(Code, usize),
    Skip(usize),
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
    // Both in ascending order.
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
    pub condition: Code,
    // The counter of its `limit` and the most it may reach; the rule applies only below that.
    pub limit: Option<(usize, i64)>,
    pub changes: Vec<Change>,
    pub weight: u32,
    // The choice that turns an offer down, which does not count as the offer firing.
    pub declines: bool,
}

#[derive(Debug)]
pub struct NamedCondition {
    pub name: String,
    pub span: Span,
    pub condition: Code,
    // Top-level `&&` pieces with their source spans, for explaining an unreachable ending.
    pub parts: Vec<(Span, Code)>,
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
    pub always: Vec<Code>,
    pub sometimes: Vec<Code>,
    pub checkpoints: Vec<Checkpoint>,
}

// One step of a grounded `assert`: a claim about the search results, or what joins the claims before it.
#[derive(Debug, Clone)]
pub enum Check {
    Always(usize),
    Sometimes(usize),
    Reachable(usize),
    Fires(usize),
    Not,
    // This many claims before it.
    And(usize),
    Or(usize),
}

#[derive(Debug)]
pub struct Assert {
    pub name: String,
    pub span: Span,
    // Each `Not`, `And` and `Or` comes after what it applies to.
    pub checks: Vec<Check>,
}

impl Assert {
    pub fn evaluate(&self, claim: impl Fn(&Check) -> bool) -> bool {
        let mut answers = Vec::new();
        for check in &self.checks {
            let answer = match check {
                Check::Not => !answers.pop().unwrap_or(false),
                Check::And(count) => answers.drain(answers.len() - count..).all(|one| one),
                Check::Or(count) => answers.drain(answers.len() - count..).any(|one| one),
                _ => claim(check),
            };
            answers.push(answer);
        }

        answers.pop().unwrap_or(false)
    }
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

// What `Model::each_step` works in, kept between calls so no step needs memory of its own.
#[derive(Default)]
pub struct StepBuffers {
    // Rules that may apply, whether each is a main rule, and whether it surely applies.
    held: Vec<(usize, bool, bool)>,
    next: State,
}

impl Model {
    fn applies(&self, rule: usize, state: &[i64]) -> bool {
        let rule = &self.rules[rule];
        rule.limit.is_none_or(|(counter, most)| state[counter + 1] < most) && rule.condition.holds(state)
    }

    // The same without knowing the masked counters: None when it depends on one.
    // A masked counter is read by nothing but the `limit` of its rule.
    fn applies_masked(&self, rule: usize, state: &[i64], mask: &[bool]) -> Option<bool> {
        match self.rules[rule].limit {
            Some((counter, _)) if mask[counter] => if self.rules[rule].condition.holds(state) { None } else { Some(false) },
            _ => Some(self.applies(rule, state)),
        }
    }

    // What `rule` does in a real state if it is one of `steps`' choices there; None when it is not.
    pub fn step(&self, state: &State, rule: usize) -> Option<Result<State, RangeError>> {
        let stage = &self.stages[state[0] as usize];
        let holds = |r: &usize| self.applies(*r, state);
        let applies = holds(&rule) && (stage.rules.binary_search(&rule).is_ok() || (stage.fallback.binary_search(&rule).is_ok() && !stage.rules.iter().any(holds)));
        applies.then(|| self.apply(&self.rules[rule].changes, state))
    }

    // The choices of an abstract state, where the variables in `mask`, listed in `masked`, are unknown and stay at their start value.
    // `emit` gets each rule, whether it surely applies, and the next state: a sure rule is taken in every real state behind this one, another only in some.
    // Returns true when a real state behind this one may have no choice that stays in range, so may stop, while this one cannot tell.
    pub fn each_step(&self, state: &State, mask: &[bool], masked: &[usize], buffers: &mut StepBuffers, mut emit: impl FnMut(usize, bool, Result<&mut State, RangeError>)) -> bool {
        let stage = &self.stages[state[0] as usize];
        let StepBuffers { held, next } = buffers;
        held.clear();
        let mut judge = |rules: &[usize], main: bool| {
            let before = held.len();
            held.extend(rules.iter().filter_map(|&rule| match self.applies_masked(rule, state, mask) {
                Some(false) => None,
                holds => Some((rule, main, holds == Some(true))),
            }));
            held[before..].iter().any(|(_, _, holds)| *holds)
        };

        let main_applies = judge(&stage.rules, true);
        if !main_applies {
            judge(&stage.fallback, false);
        }

        // Fallback rules surely apply only when every main rule surely does not.
        let no_main = !held.iter().any(|(_, main, _)| *main);
        let (mut unsure, mut sure_goes_on, mut main_fails, mut fallback_goes_on) = (false, false, false, false);
        for &(rule, main, holds) in held.iter() {
            next.clone_from(state);
            let done = self.apply_into(&self.rules[rule].changes, next);
            // A masked variable keeps its value: the abstract state does not track it.
            masked.iter().for_each(|v| next[v + 1] = state[v + 1]);
            let sure = holds && (main || no_main);
            unsure |= !sure;
            sure_goes_on |= sure && done.is_ok();
            main_fails |= main && done.is_err();
            fallback_goes_on |= !main && holds && done.is_ok();
            emit(rule, sure, done.map(|()| &mut *next));
        }

        if main_applies || no_main {
            // A real state takes the sure choices and some of the unsure ones.
            // So it may stop exactly when the sure choices all go out of range and some unsure choice could be what is left.
            unsure && !sure_goes_on
        } else {
            // Some main rules may apply. A real state stops if those that do all go out of range,
            // or if none does and no fallback rule surely holds and stays in range.
            main_fails || !fallback_goes_on
        }
    }

    // Choices from a state: the stage's rules that apply, or its fallback rules when none do.
    pub fn steps(&self, state: &State) -> Vec<Step> {
        let stage = &self.stages[state[0] as usize];
        for group in [&stage.rules, &stage.fallback] {
            let out: Vec<Step> = group
                .iter()
                .filter(|&&rule| self.applies(rule, state))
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
        let mut at = 0;
        while let Some(change) = changes.get(at) {
            at += 1;
            let (variable, value, span) = match change {
                Change::Move(stage) => {
                    next[0] = *stage as i64;
                    continue;
                }
                Change::Unless(condition, to) => {
                    if !condition.holds(next) {
                        at = *to;
                    }

                    continue;
                }
                Change::Skip(to) => {
                    at = *to;
                    continue;
                }
                Change::Add { variable, amount, span } => (*variable, next[variable + 1] + amount.value(next), span),
                Change::Set { variable, value, span } => (*variable, value.value(next), span),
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

    pub fn ending(&self, state: &State) -> Option<usize> {
        self.endings.iter().position(|ending| ending.condition.holds(state))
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
