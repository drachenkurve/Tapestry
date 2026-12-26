use std::collections::HashMap;
use std::hash::BuildHasherDefault;
use std::sync::Arc;

use crate::diagnostic::Diagnostic;
use crate::store::FxHasher;
use crate::syntax::{Arithmetic, Bounded, Operator, Span};

// The label of a claim in a state where working out its condition failed; holding is 1 and not holding 0.
pub const LABEL_FAILED: i64 = 2;

// One step of a grounded expression. Steps work on a running number and on an answer, the last condition that was decided.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Op {
    // Adds this many times a variable.
    Add(i64, u32),
    AddConstant(i64),
    // Answers how the running number compares with a constant, and goes back to 0.
    Test(Operator, i64),
    // The same for one variable, without the running number.
    TestVariable(u32, Operator, i64),
    // Whether the claim in this place holds; where working out its condition failed, this fails.
    Claim(u32),
    // Works out the function in this place of `Code::calls`, its values starting as the kept values from this place on, this many:
    // what it gives is added to the running number, and its answer is the answer.
    Call(u32, u32, u32),
    // Takes the running number as a position in this many variables from this one on, and puts the value of that variable in its place.
    Index(u32, u32),
    // The same for the table in this place of `Code::tables`.
    Table(u32),
    // Whether the play is in this stage, or whether it is not.
    Stage(u32, bool),
    Constant(bool),
    Flip,
    // Goes on at another step if the answer is this.
    SkipIf(bool, u32),
    // Puts the running number aside while a condition is decided, and `Count` takes it back, plus this much if the condition holds.
    Save,
    Count(i64),
    // Makes one number of the one put aside last and the running number.
    Combine(Arithmetic),
    // The same for the last two put aside: the value, its low bound, and the running number as the high one.
    Clamp(Bounded),
    // Takes back the number put aside last, plus this many times the running number.
    Join(i64),
    // Keeps the running number in a place of its own, for a value of a function that can change, and goes back to 0.
    Store(u32),
    // Adds this many times the number kept in such a place.
    Load(i64, u32),
}

impl Op {
    // Whether the step looks at the state, at a kept value or into a function, so the steps around it are not one constant.
    pub fn looks(&self) -> bool {
        matches!(self, Op::Add(..) | Op::TestVariable(..) | Op::Claim(_) | Op::Stage(..) | Op::Load(..) | Op::Index(..) | Op::Call(..))
    }
}

// Why a number could not be worked out.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Reason {
    // A change that would push a variable outside its range, and the value it would get.
    Range(usize, i64),
    DivisionByZero,
    Overflow,
    // `math.clamp` or `math.wrap` with its low bound above its high one.
    EmptyRange(Bounded),
    // Two endings that match one end state.
    Endings(usize, usize),
    // A claim inside, in this place, whose condition failed where its answer is needed.
    Claim(u32),
}

// What goes wrong in a play, and where it is written.
#[derive(Debug, Clone)]
pub struct Fault {
    pub reason: Reason,
    pub span: Span,
}

impl Fault {
    // Where it is reported once: its place, and for two endings that match, also the first of them.
    pub fn place(&self) -> (usize, usize) {
        let other = if let Reason::Endings(first, _) = self.reason { first + 1 } else { 0 };
        (self.span.start, other)
    }
}

impl Fault {
    // In a few words, for a list of choices.
    pub fn brief(&self) -> &'static str {
        match self.reason {
            Reason::Range(..) => "goes out of range",
            Reason::DivisionByZero => "divides by zero",
            Reason::Overflow => "does not fit in 64 bits",
            Reason::EmptyRange(Bounded::Clamp) => "has an empty `math.clamp`",
            Reason::EmptyRange(Bounded::Wrap) => "has an empty `math.wrap`",
            Reason::Endings(..) => "matches two endings",
            Reason::Claim(_) => "reads a claim that cannot be worked out",
        }
    }

    // Only a range is about a variable of the model.
    pub fn diagnostic(&self, model: Option<&Model>) -> Diagnostic {
        let (message, label) = match (self.reason, model) {
            (Reason::Range(variable, value), Some(model)) => {
                let Variable { name, min, max, .. } = &model.variables[variable];
                (format!("`{name}` goes out of range [{min}, {max}]"), format!("would become {value}"))
            }
            (Reason::Range(..), None) => ("a variable goes out of range".to_string(), "here".to_string()),
            (Reason::DivisionByZero, _) => ("division by zero".to_string(), "divides by 0".to_string()),
            (Reason::Overflow, _) => ("number does not fit in 64 bits".to_string(), "too large".to_string()),
            (Reason::Endings(first, second), Some(model)) => (format!("endings `{}` and `{}` both match", model.endings[first].name, model.endings[second].name), "matches as well".to_string()),
            (Reason::Endings(..), None) => ("two endings match".to_string(), "matches as well".to_string()),
            (Reason::Claim(_), _) => ("a claim inside cannot be worked out".to_string(), "here".to_string()),
            (Reason::EmptyRange(bounded), _) => {
                let name = if bounded == Bounded::Clamp { "clamp" } else { "wrap" };
                (format!("`math.{name}` has its low bound above its high bound"), "no value fits".to_string())
            }
        };
        Diagnostic::error(message, self.span.clone(), label)
    }
}

// Division goes toward zero and the remainder has the sign of the left side, as in C#.
pub fn combine(arithmetic: Arithmetic, a: i64, b: i64) -> Result<i64, Reason> {
    let number = match arithmetic {
        Arithmetic::Add => a.checked_add(b),
        Arithmetic::Subtract => a.checked_sub(b),
        Arithmetic::Multiply => a.checked_mul(b),
        Arithmetic::Divide | Arithmetic::Remainder | Arithmetic::DivideUp | Arithmetic::DivideDown | Arithmetic::DivideNearest if b == 0 => return Err(Reason::DivisionByZero),
        Arithmetic::Divide => a.checked_div(b),
        Arithmetic::Remainder => Some(a.wrapping_rem(b)),
        Arithmetic::Min => Some(a.min(b)),
        Arithmetic::Max => Some(a.max(b)),
        Arithmetic::DivideUp | Arithmetic::DivideDown | Arithmetic::DivideNearest => a.checked_div(b).map(|quotient| {
            let (rest, same_signs) = (a.wrapping_rem(b), (a < 0) == (b < 0));
            let away = if same_signs { 1 } else { -1 };
            let step = match arithmetic {
                Arithmetic::DivideUp => rest != 0 && same_signs,
                Arithmetic::DivideDown => rest != 0 && !same_signs,
                _ => 2 * i128::from(rest).abs() >= i128::from(b).abs(),
            };
            if step { if arithmetic == Arithmetic::DivideDown { quotient - 1 } else { quotient + if arithmetic == Arithmetic::DivideUp { 1 } else { away } } } else { quotient }
        }),
        Arithmetic::Abs => a.checked_abs(),
    };
    number.ok_or(Reason::Overflow)
}

pub fn bound(bounded: Bounded, value: i64, low: i64, high: i64) -> Result<i64, Reason> {
    if low > high {
        return Err(Reason::EmptyRange(bounded));
    }

    Ok(match bounded {
        Bounded::Clamp => value.clamp(low, high),
        // The ring has `high - low + 1` numbers, which may not fit in 64 bits on the way.
        Bounded::Wrap => (i128::from(low) + (i128::from(value) - i128::from(low)).rem_euclid(i128::from(high) - i128::from(low) + 1)) as i64,
    })
}

// A grounded expression as a row of steps; parameters and consts are already filled in.
// A row in place of a tree: it is worked out in one loop, however deep the written expression nests.
#[derive(Clone)]
pub struct Code {
    pub steps: Vec<Op>,
    // Where it is written, if working it out can fail at all.
    pub places: Option<Box<Places>>,
    // The functions it calls, each compiled once and shared by every code that calls it.
    pub calls: Vec<Arc<Code>>,
    // The tables it reads by a position, each a value for every constant.
    pub tables: Vec<Arc<[i64]>>,
}

// A function or a table is made once and shared, so the same one is the same code: calls and tables are told apart by their address.
// Nothing here goes into the functions it calls, so a long chain of calls takes no more stack.
impl PartialEq for Code {
    fn eq(&self, other: &Self) -> bool {
        self.steps == other.steps
            && self.places == other.places
            && self.tables.len() == other.tables.len()
            && self.tables.iter().zip(&other.tables).all(|(a, b)| Arc::ptr_eq(a, b))
            && self.calls.len() == other.calls.len()
            && self.calls.iter().zip(&other.calls).all(|(a, b)| Arc::ptr_eq(a, b))
    }
}

impl Eq for Code {}

impl std::hash::Hash for Code {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.steps.hash(state);
        self.places.hash(state);
        self.tables.iter().for_each(|table| Arc::as_ptr(table).cast::<i64>().hash(state));
        self.calls.iter().for_each(|callee| Arc::as_ptr(callee).hash(state));
    }
}

impl std::fmt::Debug for Code {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Code").field("steps", &self.steps).field("places", &self.places).field("calls", &self.calls.len()).field("tables", &self.tables).finish()
    }
}

// The functions that no other code holds any more are taken apart from a list, not by one drop inside another.
impl Drop for Code {
    fn drop(&mut self) {
        let mut left = std::mem::take(&mut self.calls);
        while let Some(callee) = left.pop() {
            if let Ok(mut code) = Arc::try_unwrap(callee) {
                left.append(&mut code.calls);
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Places {
    pub whole: Span,
    // The steps that have a place of their own.
    pub steps: Vec<(usize, Span)>,
}

// The running number: 64 bits that wrap where no overflow is possible, exact 128 bits where one is.
// Sums and comparisons are exact; every other operation, and a number that leaves the steps, has to fit in 64 bits.
pub trait Running: Copy + Default + Ord + std::hash::Hash {
    fn of(number: i64) -> Self;
    // This plus `times` times `value`.
    fn plus(self, times: i64, value: Self) -> Result<Self, Reason>;
    fn combine(arithmetic: Arithmetic, a: Self, b: Self) -> Result<Self, Reason>;
    fn within(bounded: Bounded, value: Self, low: Self, high: Self) -> Result<Self, Reason>;
    fn finish(self) -> Result<i64, Reason>;
}

impl Running for i64 {
    fn of(number: i64) -> Self {
        number
    }

    fn plus(self, times: i64, value: Self) -> Result<Self, Reason> {
        Ok(self.wrapping_add(times.wrapping_mul(value)))
    }

    fn combine(arithmetic: Arithmetic, a: Self, b: Self) -> Result<Self, Reason> {
        combine(arithmetic, a, b)
    }

    fn within(bounded: Bounded, value: Self, low: Self, high: Self) -> Result<Self, Reason> {
        bound(bounded, value, low, high)
    }

    fn finish(self) -> Result<i64, Reason> {
        Ok(self)
    }
}

impl Running for i128 {
    fn of(number: i64) -> Self {
        i128::from(number)
    }

    fn plus(self, times: i64, value: Self) -> Result<Self, Reason> {
        i128::from(times).checked_mul(value).and_then(|more| self.checked_add(more)).ok_or(Reason::Overflow)
    }

    fn combine(arithmetic: Arithmetic, a: Self, b: Self) -> Result<Self, Reason> {
        match arithmetic {
            Arithmetic::Add => a.checked_add(b).ok_or(Reason::Overflow),
            Arithmetic::Subtract => a.checked_sub(b).ok_or(Reason::Overflow),
            _ => combine(arithmetic, a.finish()?, b.finish()?).map(i128::from),
        }
    }

    fn within(bounded: Bounded, value: Self, low: Self, high: Self) -> Result<Self, Reason> {
        bound(bounded, value.finish()?, low.finish()?, high.finish()?).map(i128::from)
    }

    fn finish(self) -> Result<i64, Reason> {
        i64::try_from(self).map_err(|_| Reason::Overflow)
    }
}

// Running numbers put aside; most expressions need very few at once.
#[derive(Default)]
struct Saved<N> {
    few: [N; 4],
    count: usize,
    more: Vec<N>,
}

impl<N: Running> Saved<N> {
    fn push(&mut self, number: N) {
        match self.few.get_mut(self.count) {
            Some(place) => *place = number,
            None => self.more.push(number),
        }

        self.count += 1;
    }

    fn pop(&mut self) -> N {
        self.count -= 1;
        match self.few.get(self.count) {
            Some(number) => *number,
            None => self.more.pop().unwrap_or_default(),
        }
    }
}

// Where working out steps failed: at a step of the steps given, or at a place inside a function they call.
pub enum Failed {
    Step(usize),
    Inside(Span),
}

// What steps call and read by a position: the functions and the tables of their code.
#[derive(Clone, Copy)]
pub struct Links<'c> {
    pub calls: &'c [Arc<Code>],
    pub tables: &'c [Arc<[i64]>],
}

impl Code {
    pub fn links(&self) -> Links<'_> {
        Links { calls: &self.calls, tables: &self.tables }
    }
}

// What each call gave, by the address of the function and the values it got.
// A function reads the state and changes nothing, so the same call gives the same, and a function that calls another one twice costs once, however long the chain is.
pub type GivenBefore<N> = HashMap<(usize, Vec<N>), (i64, bool), BuildHasherDefault<FxHasher>>;

// What the calls of the codes run on one state gave, so codes that call the same function there work it out once.
// It holds for one state only: `clear` it before the codes of another.
#[derive(Default)]
pub struct Memo {
    small: GivenBefore<i64>,
    large: GivenBefore<i128>,
}

impl Memo {
    pub fn clear(&mut self) {
        if !self.small.is_empty() {
            self.small.clear();
        }

        if !self.large.is_empty() {
            self.large.clear();
        }
    }
}

// The functions being worked out below the one that runs, and what each call gave in this run when no memo is given.
struct Calling<'c, N> {
    below: Vec<Frame<'c, N>>,
    given_before: GivenBefore<N>,
}

impl<N> Default for Calling<'_, N> {
    fn default() -> Self {
        Calling { below: Vec::new(), given_before: HashMap::default() }
    }
}

// A function being worked out, below the one it calls: where it goes on, and what it holds meanwhile.
struct Frame<'c, N> {
    steps: &'c [Op],
    links: Links<'c>,
    places: Option<&'c Places>,
    at: usize,
    number: N,
    saved: Saved<N>,
    kept: Vec<N>,
    // The function called, by its address, and the values it got.
    call: (usize, Vec<N>),
}

// Works out the steps from one on, with `i64` where no overflow is possible and `i128` where one is.
// Steps that call no function go without anything for calls, which most steps are once small functions are written in.
#[inline]
pub fn run<N: Running>(steps: &[Op], links: Links, from: usize, state: &[i64]) -> Result<(i64, bool), (Reason, Failed)> {
    run_with::<N>(steps, links, from, state, None)
}

// The same, with what calls gave before on this state, if that is kept.
#[inline]
pub fn run_with<N: Running>(steps: &[Op], links: Links, from: usize, state: &[i64], given_before: Option<&mut GivenBefore<N>>) -> Result<(i64, bool), (Reason, Failed)> {
    let worked = if links.calls.is_empty() { run_in::<N, false>(steps, links, from, state, given_before) } else { run_in::<N, true>(steps, links, from, state, given_before) };
    // Inside a function its own places tell where it failed.
    worked.map_err(|(reason, at, places)| match places {
        Some(places) => (reason, Failed::Inside(places.steps.iter().find(|(step, _)| *step == at).map_or(&places.whole, |(_, span)| span).clone())),
        None => (reason, Failed::Step(at)),
    })
}

// Why steps stopped, at which step, and the places of the function it is in, if it is in one.
type Stopped<'c> = (Reason, usize, Option<&'c Places>);

// A call goes on in the steps of the function, on a stack of frames, so a long chain of calls takes no more stack.
fn run_in<'c, N: Running, const CALLS: bool>(steps: &'c [Op], links: Links<'c>, from: usize, state: &[i64], mut given_before: Option<&mut GivenBefore<N>>) -> Result<(i64, bool), Stopped<'c>> {
    let (mut steps, mut links, mut places): (&[Op], Links, Option<&Places>) = (steps, links, None);
    let (mut number, mut answer, mut at) = (N::default(), true, from);
    let mut saved: Saved<N> = Saved::default();
    let mut kept: Vec<N> = Vec::new();
    // Made at the first call, so steps that call nothing pay nothing for it.
    let mut calling: Option<Box<Calling<N>>> = None;
    let add = |number: N, times: i64, value: i64| number.plus(times, N::of(value));

    loop {
        let Some(op) = steps.get(at) else {
            if !CALLS {
                break;
            }

            let Some(calls) = &mut calling else {
                break;
            };

            let Some(frame) = calls.below.pop() else {
                break;
            };

            // What the function gives goes back to the steps that called it, and has to fit in 64 bits.
            let given = number.finish().map_err(|reason| (reason, steps.len(), places))?;
            let call;
            Frame { steps, links, places, at, number, saved, kept, call } = frame;
            given_before.as_deref_mut().unwrap_or(&mut calls.given_before).insert(call, (given, answer));
            number = add(number, 1, given).map_err(|reason| (reason, at, places))?;
            at += 1;
            continue;
        };

        let failed = |reason: Reason| (reason, at, places);
        match *op {
            Op::Call(function, first, count) if CALLS => {
                let callee = &links.calls[function as usize];
                let given: Vec<N> = (first..first + count).map(|place| kept.get(place as usize).copied().unwrap_or_default()).collect();
                let call = (Arc::as_ptr(callee) as usize, given);
                let before = match &given_before {
                    Some(given_before) => given_before.get(&call),
                    None => calling.as_ref().and_then(|calls| calls.given_before.get(&call)),
                };
                if let Some(&(value, given_answer)) = before {
                    number = add(number, 1, value).map_err(failed)?;
                    answer = given_answer;
                    at += 1;
                    continue;
                }

                let given = call.1.clone();
                let calls = calling.get_or_insert_with(Box::default);
                calls.below.push(Frame { steps, links, places, at, number, saved: std::mem::take(&mut saved), kept: std::mem::replace(&mut kept, given), call });
                (steps, links, places) = (&callee.steps, callee.links(), Some(callee.places.as_deref().unwrap_or(&NOWHERE)));
                (number, answer, at) = (N::default(), true, 0);
                continue;
            }
            // A call has a function to call, so steps with one are worked out with calls.
            Op::Call(..) => unreachable!("steps that call a function have it among their calls"),
            Op::Index(first, _) => {
                let position = number.finish().map_err(failed)?;
                number = N::of(state[first as usize + position as usize + 1]);
            }
            Op::Table(table) => {
                let position = number.finish().map_err(failed)?;
                number = N::of(links.tables[table as usize][position as usize]);
            }
            Op::Add(times, variable) => number = add(number, times, state[variable as usize + 1]).map_err(failed)?,
            Op::AddConstant(n) => number = add(number, 1, n).map_err(failed)?,
            Op::Test(operator, n) => {
                answer = operator.evaluate(number, N::of(n));
                number = N::default();
            }
            Op::TestVariable(variable, operator, n) => answer = operator.evaluate(state[variable as usize + 1], n),
            Op::Claim(place) => match state[place as usize + 1] {
                LABEL_FAILED => return Err(failed(Reason::Claim(place))),
                label => answer = label == 1,
            },
            Op::Stage(stage, equal) => answer = (state[0] == i64::from(stage)) == equal,
            Op::Constant(constant) => answer = constant,
            Op::Flip => answer = !answer,
            Op::SkipIf(when, to) => {
                if answer == when {
                    at = to as usize;
                    continue;
                }
            }
            Op::Save => saved.push(std::mem::take(&mut number)),
            Op::Count(times) => number = add(saved.pop(), times, i64::from(answer)).map_err(failed)?,
            Op::Combine(arithmetic) => number = N::combine(arithmetic, saved.pop(), number).map_err(failed)?,
            Op::Clamp(bounded) => {
                let low = saved.pop();
                number = N::within(bounded, saved.pop(), low, number).map_err(failed)?;
            }
            Op::Join(times) => number = saved.pop().plus(times, number).map_err(failed)?,
            Op::Store(place) => {
                let place = place as usize;
                if kept.len() <= place {
                    kept.resize(place + 1, N::default());
                }

                let value = std::mem::take(&mut number);
                value.finish().map_err(failed)?;
                kept[place] = value;
            }
            Op::Load(times, place) => number = number.plus(times, kept.get(place as usize).copied().unwrap_or_default()).map_err(failed)?,
        }

        at += 1;
    }

    // The whole expression is the place of a number that does not fit when it leaves.
    Ok((number.finish().map_err(|reason| (reason, steps.len(), places))?, answer))
}

// The places of a function that cannot fail: none.
static NOWHERE: Places = Places { whole: 0..0, steps: Vec::new() };

impl Code {
    // Steps that cannot fail.
    pub fn new(steps: Vec<Op>) -> Self {
        Code { steps, places: None, calls: Vec::new(), tables: Vec::new() }
    }

    // The value of a number.
    pub fn value(&self, state: &[i64]) -> Result<i64, Box<Fault>> {
        self.run(state, None).map(|(number, _)| number)
    }

    // Whether a condition holds.
    pub fn holds(&self, state: &[i64]) -> Result<bool, Box<Fault>> {
        self.run(state, None).map(|(_, answer)| answer)
    }

    // The same, with what calls gave before on this state.
    pub fn value_in(&self, state: &[i64], memo: &mut Memo) -> Result<i64, Box<Fault>> {
        self.run(state, Some(memo)).map(|(number, _)| number)
    }

    pub fn holds_in(&self, state: &[i64], memo: &mut Memo) -> Result<bool, Box<Fault>> {
        self.run(state, Some(memo)).map(|(_, answer)| answer)
    }

    // Without a memo nothing is made for calls until one is called, as most codes call nothing.
    fn run(&self, state: &[i64], memo: Option<&mut Memo>) -> Result<(i64, bool), Box<Fault>> {
        let Some(places) = &self.places else {
            return Ok(run_with::<i64>(&self.steps, self.links(), 0, state, memo.map(|memo| &mut memo.small)).unwrap_or_default());
        };

        run_with::<i128>(&self.steps, self.links(), 0, state, memo.map(|memo| &mut memo.large)).map_err(|(reason, failed)| {
            let span = match failed {
                Failed::Step(at) => places.steps.iter().find(|(step, _)| *step == at).map_or(&places.whole, |(_, span)| span).clone(),
                Failed::Inside(span) => span,
            };
            Box::new(Fault { reason, span })
        })
    }

    // The places its own steps look at, some of them more than once; a function reads no claim, so these are all the claims it reads.
    pub fn own_reads(&self) -> Vec<usize> {
        let mut read = Vec::new();
        // A block read by a position many times is read once.
        let mut blocks = std::collections::HashSet::new();
        for op in &self.steps {
            match *op {
                Op::Add(_, variable) | Op::TestVariable(variable, ..) | Op::Claim(variable) => read.push(variable as usize),
                Op::Index(first, count) if blocks.insert(first) => read.extend(first as usize..(first + count) as usize),
                _ => {}
            }
        }

        read
    }
}

// What each function reads, also through the functions it calls, worked out once for all the codes that call it.
// A function that reads nothing of its own and calls one function shares what that one reads, so a long chain of calls holds one list.
#[derive(Default)]
pub struct ReadSets(HashMap<usize, Arc<[usize]>>);

impl ReadSets {
    // The variables a code looks at, some of them more than once, also through the functions it calls.
    pub fn of(&mut self, code: &Code) -> Vec<usize> {
        let mut read = code.own_reads();
        for callee in &code.calls {
            read.extend(self.function(callee).iter());
        }

        read
    }

    // What a function reads: the functions it calls are worked out first, on a stack.
    fn function(&mut self, function: &Code) -> Arc<[usize]> {
        let key = |code: &Code| std::ptr::from_ref(code) as usize;
        let mut left: Vec<(&Code, bool)> = vec![(function, false)];
        while let Some((code, callees_done)) = left.pop() {
            if self.0.contains_key(&key(code)) {
                continue;
            }

            if !callees_done {
                left.push((code, true));
                left.extend(code.calls.iter().filter(|callee| !self.0.contains_key(&key(callee))).map(|callee| (&**callee, false)));
                continue;
            }

            let own = code.own_reads();
            let mut lists: Vec<&Arc<[usize]>> = code.calls.iter().map(|callee| &self.0[&key(callee)]).collect();
            lists.sort_unstable_by_key(|list| Arc::as_ptr(list).cast::<usize>());
            lists.dedup_by(|a, b| Arc::ptr_eq(a, b));
            let read = match lists.as_slice() {
                [only] if own.is_empty() => Arc::clone(only),
                _ => {
                    let mut all = own;
                    lists.iter().for_each(|list| all.extend(list.iter()));
                    all.sort_unstable();
                    all.dedup();
                    all.into()
                }
            };
            self.0.insert(key(code), read);
        }

        self.0[&key(function)].clone()
    }
}

// A part of what `print` shows.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Part {
    Text(String),
    Value(Code, ValueKind),
    // The name of the stage the play is in.
    Stage,
}

// One step of a grounded effect.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Change {
    // Combines the old value with an amount, as `+=` does.
    Update { variable: usize, arithmetic: Arithmetic, amount: Code, span: Span },
    Set { variable: usize, value: Code, span: Span },
    Move(usize),
    // Goes on at another step if the condition does not hold.
    Unless(Code, usize),
    Skip(usize),
    // Puts a value in a place after the variables, until the changes are done.
    Keep(usize, Code),
    Print(Vec<Part>),
}

// The type of a value: a bool is stored as 0 or 1, an enum value as the position of its constant.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ValueKind {
    Bool,
    Int,
    // Index into `Model::enums`.
    Enum(usize),
    // The number of a stage, only where `print` shows it.
    Stage,
}

#[derive(Debug, Clone)]
pub struct Variable {
    pub name: String,
    pub kind: ValueKind,
    // Rule counters and the decisions of optional rules the grounder adds; never shown.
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

#[derive(Debug, Clone)]
pub struct Stage {
    pub name: String,
    pub span: Span,
    // Both in ascending order.
    pub rules: Vec<usize>,
    pub fallback: Vec<usize>,
}

// One rule as written; grounding may turn it into several Rule instances.
#[derive(Debug, Clone)]
pub struct Schema {
    pub name: String,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Rule {
    pub name: String,
    pub schema: usize,
    pub stage: usize,
    pub condition: Code,
    // The counter of its `limit` and the most it may reach; the rule applies only below that.
    pub limit: Option<(usize, i64)>,
    pub changes: Vec<Change>,
    // The choice that turns an optional rule down, which does not count as firing.
    pub declines: bool,
}

#[derive(Debug, Clone)]
pub struct Ending {
    pub name: String,
    pub span: Span,
    pub condition: Code,
    // Top-level `&&` pieces with their source spans, for explaining an unreachable ending.
    pub parts: Vec<(Span, Code)>,
    // The one that ends the plays that no other ending matches.
    pub fallback: bool,
    // Prints and what decides about them; nothing here changes a variable.
    pub report: Vec<Change>,
}

// A starting state; the first one comes from `start`, the others from `checkpoint`.
#[derive(Debug, Clone)]
pub struct Checkpoint {
    pub name: String,
    pub state: State,
    // What its statements print.
    pub printed: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct Model {
    // The constant names of each enum, in declaration order.
    pub enums: Vec<Vec<String>>,
    pub variables: Vec<Variable>,
    pub stages: Vec<Stage>,
    pub schemas: Vec<Schema>,
    pub rules: Vec<Rule>,
    pub endings: Vec<Ending>,
    pub asserts: Vec<Assert>,
    // Conditions of the outermost `invariably(...)` and `possibly(...)` of the asserts, indexed by Check.
    pub invariably: Vec<Code>,
    pub possibly: Vec<Code>,
    // The conditions inside the claims of `Model::claims`.
    pub nested: Vec<Code>,
    pub picks: Vec<Pick>,
    // The claims inside conditions, each worked out for every state once the search is done, after the ones it reads.
    // Each then stands behind the variables of the state.
    pub claims: Vec<Claim>,
    pub checkpoints: Vec<Checkpoint>,
}

// A rule schema, one instance of it, or the instance that indexes following the state name there, by its place in `Model::picks`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Fired {
    Schema(usize),
    Instance(usize),
    Picked(usize),
}

// How `fires(rule[value])` picks its instance in a state: the code gives a place in `rules`.
#[derive(Debug, Clone)]
pub struct Pick {
    pub code: Code,
    pub rules: Vec<usize>,
}

// A claim inside a condition, which holds or not in each state.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Claim {
    // `ends` or `ends(ending)`: the play has ended here, in any ending or in this one.
    Ends(Option<usize>),
    // `fires(rule)`: the rule can fire here.
    Fires(Fired),
    // `fires(rule, claim)`: some firing of the rule here leads to a state where this condition of `Model::nested` holds.
    FiresThen(Fired, usize),
    // This condition of `Model::nested` holds in every state on every play from here, in some state on some play, or comes on every play.
    Invariably(usize),
    Possibly(usize),
    Inevitably(usize),
}

// One step of a grounded `assert`: a claim about the search results, or what joins the claims before it.
#[derive(Debug, Clone)]
pub enum Check {
    Invariably(usize),
    Possibly(usize),
    // The place in `Model::claims` of an `inevitably`, asked from `start`.
    Inevitably(usize),
    Not,
    // This many claims before it.
    And(usize),
    Or(usize),
}

#[derive(Debug, Clone)]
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

pub struct Step {
    pub rule: usize,
    pub next: Result<State, Box<Fault>>,
}

// What `Model::each_step` works in, kept between calls so no step needs memory of its own.
#[derive(Default)]
pub struct StepBuffers {
    // Rules that may apply, whether each is a main rule, and whether it surely applies.
    held: Vec<(usize, bool, bool)>,
    next: State,
    memo: Memo,
}

impl Model {
    // A condition that cannot be worked out counts as one that holds, and taking the rule fails.
    fn applies(&self, rule: usize, state: &[i64], memo: &mut Memo) -> bool {
        let rule = &self.rules[rule];
        rule.limit.is_none_or(|(counter, most)| state[counter + 1] < most) && rule.condition.holds_in(state, memo).unwrap_or(true)
    }

    // The same without knowing the masked counters: None when it depends on one.
    // A masked counter is read by nothing but the `limit` of its rule.
    pub fn applies_masked(&self, rule: usize, state: &[i64], mask: &[bool], memo: &mut Memo) -> Option<bool> {
        match self.rules[rule].limit {
            Some((counter, _)) if mask[counter] => if self.rules[rule].condition.holds_in(state, memo).unwrap_or(true) { None } else { Some(false) },
            _ => Some(self.applies(rule, state, memo)),
        }
    }

    // What `rule` does in a real state if it is one of `steps`' choices there; None when it is not.
    pub fn step(&self, state: &State, rule: usize) -> Option<Result<State, Box<Fault>>> {
        let stage = &self.stages[state[0] as usize];
        let mut memo = Memo::default();
        let mut holds = |r: &usize| self.applies(*r, state, &mut memo);
        let applies = holds(&rule) && (stage.rules.binary_search(&rule).is_ok() || (stage.fallback.binary_search(&rule).is_ok() && !stage.rules.iter().any(&mut holds)));
        applies.then(|| {
            let mut next = state.clone();
            self.take(rule, &mut next).map(|()| next)
        })
    }

    // Changes a state as a rule does that applies there.
    pub fn take(&self, rule: usize, next: &mut State) -> Result<(), Box<Fault>> {
        let rule = &self.rules[rule];
        if rule.condition.places.is_some() {
            rule.condition.holds(next)?;
        }

        self.apply_into(&rule.changes, next, &mut |_, _, _| Ok(()))
    }

    // The choices of an abstract state, where the variables in `mask`, listed in `masked`, are unknown and stay at their start value.
    // `emit` gets each rule, whether it surely applies, and the next state: a sure rule is taken in every real state behind this one, another only in some.
    // Returns true when a real state behind this one may have no choice that stays in range, so may stop, while this one cannot tell.
    pub fn each_step(&self, state: &State, mask: &[bool], masked: &[usize], effects: &[Option<u32>], buffers: &mut StepBuffers, mut emit: impl FnMut(usize, bool, bool, Result<&mut State, Box<Fault>>)) -> bool {
        let stage = &self.stages[state[0] as usize];
        let StepBuffers { held, next, memo } = buffers;
        held.clear();
        memo.clear();
        let mut judge = |rules: &[usize], main: bool| {
            let before = held.len();
            held.extend(rules.iter().filter_map(|&rule| match self.applies_masked(rule, state, mask, memo) {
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
        let mut last = None;
        for &(rule, main, holds) in held.iter() {
            let effect = effects.get(rule).copied().flatten();
            let repeats = effect.is_some() && effect == last;
            let done = if repeats {
                Ok(())
            } else {
                next.clone_from(state);
                let done = self.take(rule, next);
                // A masked variable keeps its value: the abstract state does not track it.
                masked.iter().for_each(|v| next[v + 1] = state[v + 1]);
                last = effect.filter(|_| done.is_ok());
                done
            };
            let sure = holds && (main || no_main);
            unsure |= !sure;
            sure_goes_on |= sure && done.is_ok();
            main_fails |= main && done.is_err();
            fallback_goes_on |= !main && holds && done.is_ok();
            emit(rule, sure, repeats, done.map(|()| &mut *next));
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
        let mut memo = Memo::default();
        for group in [&stage.rules, &stage.fallback] {
            let out: Vec<Step> = group
                .iter()
                .filter(|&&rule| self.applies(rule, state, &mut memo))
                .map(|&rule| {
                    let mut next = state.clone();
                    Step { rule, next: self.take(rule, &mut next).map(|()| next) }
                })
                .collect();

            if !out.is_empty() {
                return out;
            }
        }

        Vec::new()
    }

    // Changes run in order; each one sees the state left by the ones before it.
    // `see` gets each `print` that is reached: its place among the changes, its parts, and the state there.
    pub fn apply_into(&self, changes: &[Change], next: &mut State, see: &mut impl FnMut(usize, &[Part], &State) -> Result<(), Box<Fault>>) -> Result<(), Box<Fault>> {
        let mut at = 0;
        while let Some(change) = changes.get(at) {
            at += 1;
            let (variable, value, span) = match change {
                Change::Move(stage) => {
                    next[0] = *stage as i64;
                    continue;
                }
                Change::Unless(condition, to) => {
                    if !condition.holds(next)? {
                        at = *to;
                    }

                    continue;
                }
                Change::Skip(to) => {
                    at = *to;
                    continue;
                }
                Change::Keep(place, code) => {
                    let value = code.value(next)?;
                    next.resize(next.len().max(place + 2), 0);
                    next[place + 1] = value;
                    continue;
                }
                Change::Print(parts) => {
                    // A value that cannot be worked out is an error whether or not anybody looks.
                    for part in parts {
                        if let Part::Value(code @ Code { places: Some(_), .. }, _) = part {
                            code.value(next)?;
                        }
                    }

                    see(at - 1, parts, next)?;
                    continue;
                }
                Change::Update { variable, arithmetic, amount, span } => {
                    let (old, amount) = (next[variable + 1], amount.value(next)?);
                    // What is clamped has no use for the digits past 64 bits, so it never fails, whatever the old value is.
                    let clamped = self.variables[*variable].clamp && *arithmetic == Arithmetic::Add;
                    let value = if clamped { Ok(old.saturating_add(amount)) } else { combine(*arithmetic, old, amount) };
                    (*variable, value.map_err(|reason| Box::new(Fault { reason, span: span.clone() }))?, span)
                }
                Change::Set { variable, value, span } => (*variable, value.value(next)?, span),
            };

            let declared = &self.variables[variable];
            let value = if declared.clamp { value.clamp(declared.min, declared.max) } else { value };
            if value < declared.min || value > declared.max {
                return Err(Box::new(Fault { reason: Reason::Range(variable, value), span: span.clone() }));
            }

            next[variable + 1] = value;
        }

        next.truncate(self.variables.len() + 1);
        Ok(())
    }

    // The lines that changes print from a state on, up to where they fail if they do.
    pub fn printed(&self, changes: &[Change], state: &State) -> Vec<String> {
        let mut lines = Vec::new();
        let mut next = state.clone();
        let _ = self.apply_into(changes, &mut next, &mut |_, parts, state| {
            let mut line = String::new();
            for part in parts {
                match part {
                    Part::Text(text) => line += text,
                    Part::Value(code, kind) => line += &self.format(*kind, code.value(state)?),
                    Part::Stage => line += &self.format(ValueKind::Stage, state[0]),
                }
            }

            lines.push(line);
            Ok(())
        });
        lines
    }

    pub fn format(&self, kind: ValueKind, value: i64) -> String {
        match kind {
            ValueKind::Bool => (value == 1).to_string(),
            ValueKind::Int => value.to_string(),
            ValueKind::Enum(enumeration) => self.enums[enumeration][value as usize].clone(),
            ValueKind::Stage => self.stages[value as usize].name.clone(),
        }
    }

    // The one ending whose condition holds, or else the fallback ending; two that hold are a fault at the second.
    pub fn ending(&self, state: &State) -> Result<Option<usize>, Box<Fault>> {
        let (ending, faults) = self.ending_and_faults(state);
        faults.into_iter().next().map_or(Ok(ending), |fault| Err(Box::new(fault)))
    }

    // The same, with every fault: each condition that fails, and each pair of endings that match together.
    // Every ending is worked out, so what is found does not depend on their order.
    pub fn ending_and_faults(&self, state: &State) -> (Option<usize>, Vec<Fault>) {
        let (mut matched, mut faults) = (Vec::new(), Vec::new());
        let mut memo = Memo::default();
        for (i, ending) in self.endings.iter().enumerate().filter(|(_, ending)| !ending.fallback) {
            match ending.condition.holds_in(state, &mut memo) {
                Ok(true) => matched.push(i),
                Ok(false) => {}
                Err(fault) => faults.push(*fault),
            }
        }

        for (at, &second) in matched.iter().enumerate() {
            faults.extend(matched[..at].iter().map(|&first| Fault { reason: Reason::Endings(first, second), span: self.endings[second].span.clone() }));
        }

        if !faults.is_empty() {
            return (None, faults);
        }

        (matched.first().copied().or_else(|| self.endings.iter().position(|ending| ending.fallback)), faults)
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

            out += &format!(", {} = {}", variable.name, self.format(variable.kind, *value));
        }

        out
    }

    // The stage and what differs from the start values, for a report.
    pub fn describe_changed(&self, state: &State) -> String {
        let (changed, all) = self.differing(state, &self.checkpoints[0].state, |now, _| format!(" = {now}"));
        let rest = if all { "" } else { " (the rest as at the start)" };
        format!("stage `{}`{changed}{rest}", self.stages[state[0] as usize].name)
    }

    // What a choice did to the state it was made in.
    pub fn describe_step(&self, before: &State, after: &State) -> String {
        let stages = [before, after].map(|state| &self.stages[state[0] as usize].name);
        let stage = if stages[0] == stages[1] { format!("stage `{}`", stages[1]) } else { format!("stage `{}` -> `{}`", stages[0], stages[1]) };
        stage + &self.differing(after, before, |now, before| format!(": {before} -> {now}")).0
    }

    // The shown variables that differ, and whether all of them do.
    // Instances of one index that `text` shows alike are put together: `gone[{dogmeat, fawkes}] = true`.
    fn differing(&self, state: &State, from: &State, text: impl Fn(&str, &str) -> String) -> (String, bool) {
        let mut groups: Vec<(&Variable, Vec<&str>, String)> = Vec::new();
        let mut all = true;
        for (i, variable) in self.variables.iter().enumerate().filter(|(_, variable)| !variable.hidden) {
            let (now, before) = (state[i + 1], from[i + 1]);
            if now == before {
                all = false;
                continue;
            }

            let shown = text(&self.format(variable.kind, now), &self.format(variable.kind, before));
            let index = variable.name.split_once('[').map(|(_, index)| index.trim_end_matches(']')).filter(|index| !index.contains(','));
            let alike = groups.iter_mut().rev().take_while(|(first, ..)| first.declaration == variable.declaration).find(|(_, _, text)| *text == shown);
            match (index, alike) {
                (Some(index), Some((_, indices, _))) => indices.push(index),
                _ => groups.push((variable, index.into_iter().collect(), shown)),
            }
        }

        let one = |(variable, indices, shown): &(&Variable, Vec<&str>, String)| match (indices.len(), variable.name.split_once('[')) {
            (2.., Some((name, _))) => format!(", {name}[{{{}}}]{shown}", indices.join(", ")),
            _ => format!(", {}{shown}", variable.name),
        };
        (groups.iter().map(one).collect(), all)
    }
}
