use super::*;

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
        matches!(
            self,
            Op::Add(..)
                | Op::TestVariable(..)
                | Op::Claim(_)
                | Op::Stage(..)
                | Op::Load(..)
                | Op::Index(..)
                | Op::Call(..)
        )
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
        let other = if let Reason::Endings(first, _) = self.reason {
            first + 1
        } else {
            0
        };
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
                (
                    format!("`{name}` goes out of range [{min}, {max}]"),
                    format!("would become {value}"),
                )
            }
            (Reason::Range(..), None) => (
                "a variable goes out of range".to_string(),
                "here".to_string(),
            ),
            (Reason::DivisionByZero, _) => {
                ("division by zero".to_string(), "divides by 0".to_string())
            }
            (Reason::Overflow, _) => (
                "number does not fit in 64 bits".to_string(),
                "too large".to_string(),
            ),
            (Reason::Endings(first, second), Some(model)) => (
                format!(
                    "endings `{}` and `{}` both match",
                    model.endings[first].name, model.endings[second].name
                ),
                "matches as well".to_string(),
            ),
            (Reason::Endings(..), None) => (
                "two endings match".to_string(),
                "matches as well".to_string(),
            ),
            (Reason::Claim(_), _) => (
                "a claim inside cannot be worked out".to_string(),
                "here".to_string(),
            ),
            (Reason::EmptyRange(bounded), _) => {
                let name = if bounded == Bounded::Clamp {
                    "clamp"
                } else {
                    "wrap"
                };
                (
                    format!("`math.{name}` has its low bound above its high bound"),
                    "no value fits".to_string(),
                )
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
        Arithmetic::Divide
        | Arithmetic::Remainder
        | Arithmetic::DivideUp
        | Arithmetic::DivideDown
        | Arithmetic::DivideNearest
            if b == 0 =>
        {
            return Err(Reason::DivisionByZero);
        }
        Arithmetic::Divide => a.checked_div(b),
        Arithmetic::Remainder => Some(a.wrapping_rem(b)),
        Arithmetic::Min => Some(a.min(b)),
        Arithmetic::Max => Some(a.max(b)),
        Arithmetic::DivideUp | Arithmetic::DivideDown | Arithmetic::DivideNearest => {
            a.checked_div(b).map(|quotient| {
                let (rest, same_signs) = (a.wrapping_rem(b), (a < 0) == (b < 0));
                let away = if same_signs { 1 } else { -1 };
                let step = match arithmetic {
                    Arithmetic::DivideUp => rest != 0 && same_signs,
                    Arithmetic::DivideDown => rest != 0 && !same_signs,
                    _ => 2 * i128::from(rest).abs() >= i128::from(b).abs(),
                };
                if step {
                    if arithmetic == Arithmetic::DivideDown {
                        quotient - 1
                    } else {
                        quotient
                            + if arithmetic == Arithmetic::DivideUp {
                                1
                            } else {
                                away
                            }
                    }
                } else {
                    quotient
                }
            })
        }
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
        Bounded::Wrap => {
            (i128::from(low)
                + (i128::from(value) - i128::from(low))
                    .rem_euclid(i128::from(high) - i128::from(low) + 1)) as i64
        }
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
            && self
                .tables
                .iter()
                .zip(&other.tables)
                .all(|(a, b)| Arc::ptr_eq(a, b))
            && self.calls.len() == other.calls.len()
            && self
                .calls
                .iter()
                .zip(&other.calls)
                .all(|(a, b)| Arc::ptr_eq(a, b))
    }
}

impl Eq for Code {}

impl std::hash::Hash for Code {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.steps.hash(state);
        self.places.hash(state);
        self.tables
            .iter()
            .for_each(|table| Arc::as_ptr(table).cast::<i64>().hash(state));
        self.calls
            .iter()
            .for_each(|callee| Arc::as_ptr(callee).hash(state));
    }
}

impl std::fmt::Debug for Code {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Code")
            .field("steps", &self.steps)
            .field("places", &self.places)
            .field("calls", &self.calls.len())
            .field("tables", &self.tables)
            .finish()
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
        i128::from(times)
            .checked_mul(value)
            .and_then(|more| self.checked_add(more))
            .ok_or(Reason::Overflow)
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
pub(super) struct Saved<N> {
    pub(super) few: [N; 4],
    pub(super) count: usize,
    pub(super) more: Vec<N>,
}

impl<N: Running> Saved<N> {
    pub(super) fn push(&mut self, number: N) {
        match self.few.get_mut(self.count) {
            Some(place) => *place = number,
            None => self.more.push(number),
        }

        self.count += 1;
    }

    pub(super) fn pop(&mut self) -> N {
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
        Links {
            calls: &self.calls,
            tables: &self.tables,
        }
    }
}

// What each call gave, by the address of the function and the values it got.
// A function reads the state and changes nothing, so the same call gives the same, and a function that calls another one twice costs once, however long the chain is.
pub type GivenBefore<N> = HashMap<(usize, Vec<N>), (i64, bool), BuildHasherDefault<FxHasher>>;

// What the calls of the codes run on one state gave, so codes that call the same function there work it out once.
// It holds for one state only: `clear` it before the codes of another.
#[derive(Default)]
pub struct Memo {
    pub(super) small: GivenBefore<i64>,
    pub(super) large: GivenBefore<i128>,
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
pub(super) struct Calling<'c, N> {
    pub(super) below: Vec<Frame<'c, N>>,
    pub(super) given_before: GivenBefore<N>,
}

impl<N> Default for Calling<'_, N> {
    fn default() -> Self {
        Calling {
            below: Vec::new(),
            given_before: HashMap::default(),
        }
    }
}

// A function being worked out, below the one it calls: where it goes on, and what it holds meanwhile.
pub(super) struct Frame<'c, N> {
    pub(super) steps: &'c [Op],
    pub(super) links: Links<'c>,
    pub(super) places: Option<&'c Places>,
    pub(super) at: usize,
    pub(super) number: N,
    pub(super) saved: Saved<N>,
    pub(super) kept: Vec<N>,
    // The function called, by its address, and the values it got.
    pub(super) call: (usize, Vec<N>),
}

// Works out the steps from one on, with `i64` where no overflow is possible and `i128` where one is.
// Steps that call no function go without anything for calls, which most steps are once small functions are written in.
#[inline]
pub fn run<N: Running>(
    steps: &[Op],
    links: Links,
    from: usize,
    state: &[i64],
) -> Result<(i64, bool), (Reason, Failed)> {
    run_with::<N>(steps, links, from, state, None)
}

// The same, with what calls gave before on this state, if that is kept.
#[inline]
pub fn run_with<N: Running>(
    steps: &[Op],
    links: Links,
    from: usize,
    state: &[i64],
    given_before: Option<&mut GivenBefore<N>>,
) -> Result<(i64, bool), (Reason, Failed)> {
    let worked = if links.calls.is_empty() {
        run_in::<N, false>(steps, links, from, state, given_before)
    } else {
        run_in::<N, true>(steps, links, from, state, given_before)
    };
    // Inside a function its own places tell where it failed.
    worked.map_err(|(reason, at, places)| match places {
        Some(places) => (
            reason,
            Failed::Inside(
                places
                    .steps
                    .iter()
                    .find(|(step, _)| *step == at)
                    .map_or(&places.whole, |(_, span)| span)
                    .clone(),
            ),
        ),
        None => (reason, Failed::Step(at)),
    })
}

// Why steps stopped, at which step, and the places of the function it is in, if it is in one.
pub(super) type Stopped<'c> = (Reason, usize, Option<&'c Places>);

// A call goes on in the steps of the function, on a stack of frames, so a long chain of calls takes no more stack.
pub(super) fn run_in<'c, N: Running, const CALLS: bool>(
    steps: &'c [Op],
    links: Links<'c>,
    from: usize,
    state: &[i64],
    mut given_before: Option<&mut GivenBefore<N>>,
) -> Result<(i64, bool), Stopped<'c>> {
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
            let given = number
                .finish()
                .map_err(|reason| (reason, steps.len(), places))?;
            let call;
            Frame {
                steps,
                links,
                places,
                at,
                number,
                saved,
                kept,
                call,
            } = frame;
            given_before
                .as_deref_mut()
                .unwrap_or(&mut calls.given_before)
                .insert(call, (given, answer));
            number = add(number, 1, given).map_err(|reason| (reason, at, places))?;
            at += 1;
            continue;
        };

        let failed = |reason: Reason| (reason, at, places);
        match *op {
            Op::Call(function, first, count) if CALLS => {
                let callee = &links.calls[function as usize];
                let given: Vec<N> = (first..first + count)
                    .map(|place| kept.get(place as usize).copied().unwrap_or_default())
                    .collect();
                let call = (Arc::as_ptr(callee) as usize, given);
                let before = match &given_before {
                    Some(given_before) => given_before.get(&call),
                    None => calling
                        .as_ref()
                        .and_then(|calls| calls.given_before.get(&call)),
                };
                if let Some(&(value, given_answer)) = before {
                    number = add(number, 1, value).map_err(failed)?;
                    answer = given_answer;
                    at += 1;
                    continue;
                }

                let given = call.1.clone();
                let calls = calling.get_or_insert_with(Box::default);
                calls.below.push(Frame {
                    steps,
                    links,
                    places,
                    at,
                    number,
                    saved: std::mem::take(&mut saved),
                    kept: std::mem::replace(&mut kept, given),
                    call,
                });
                (steps, links, places) = (
                    &callee.steps,
                    callee.links(),
                    Some(callee.places.as_deref().unwrap_or(&NOWHERE)),
                );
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
            Op::Add(times, variable) => {
                number = add(number, times, state[variable as usize + 1]).map_err(failed)?
            }
            Op::AddConstant(n) => number = add(number, 1, n).map_err(failed)?,
            Op::Test(operator, n) => {
                answer = operator.evaluate(number, N::of(n));
                number = N::default();
            }
            Op::TestVariable(variable, operator, n) => {
                answer = operator.evaluate(state[variable as usize + 1], n)
            }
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
            Op::Count(times) => {
                number = add(saved.pop(), times, i64::from(answer)).map_err(failed)?
            }
            Op::Combine(arithmetic) => {
                number = N::combine(arithmetic, saved.pop(), number).map_err(failed)?
            }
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
            Op::Load(times, place) => {
                number = number
                    .plus(times, kept.get(place as usize).copied().unwrap_or_default())
                    .map_err(failed)?
            }
        }

        at += 1;
    }

    // The whole expression is the place of a number that does not fit when it leaves.
    Ok((
        number
            .finish()
            .map_err(|reason| (reason, steps.len(), places))?,
        answer,
    ))
}

// The places of a function that cannot fail: none.
pub(super) static NOWHERE: Places = Places {
    whole: 0..0,
    steps: Vec::new(),
};

impl Code {
    // Steps that cannot fail.
    pub fn new(steps: Vec<Op>) -> Self {
        Code {
            steps,
            places: None,
            calls: Vec::new(),
            tables: Vec::new(),
        }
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
    pub(super) fn run(
        &self,
        state: &[i64],
        memo: Option<&mut Memo>,
    ) -> Result<(i64, bool), Box<Fault>> {
        let Some(places) = &self.places else {
            return Ok(run_with::<i64>(
                &self.steps,
                self.links(),
                0,
                state,
                memo.map(|memo| &mut memo.small),
            )
            .unwrap_or_default());
        };

        run_with::<i128>(
            &self.steps,
            self.links(),
            0,
            state,
            memo.map(|memo| &mut memo.large),
        )
        .map_err(|(reason, failed)| {
            let span = match failed {
                Failed::Step(at) => places
                    .steps
                    .iter()
                    .find(|(step, _)| *step == at)
                    .map_or(&places.whole, |(_, span)| span)
                    .clone(),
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
                Op::Add(_, variable) | Op::TestVariable(variable, ..) | Op::Claim(variable) => {
                    read.push(variable as usize)
                }
                Op::Index(first, count) if blocks.insert(first) => {
                    read.extend(first as usize..(first + count) as usize)
                }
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
    pub(super) fn function(&mut self, function: &Code) -> Arc<[usize]> {
        let key = |code: &Code| std::ptr::from_ref(code) as usize;
        let mut left: Vec<(&Code, bool)> = vec![(function, false)];
        while let Some((code, callees_done)) = left.pop() {
            if self.0.contains_key(&key(code)) {
                continue;
            }

            if !callees_done {
                left.push((code, true));
                left.extend(
                    code.calls
                        .iter()
                        .filter(|callee| !self.0.contains_key(&key(callee)))
                        .map(|callee| (&**callee, false)),
                );
                continue;
            }

            let own = code.own_reads();
            let mut lists: Vec<&Arc<[usize]>> = code
                .calls
                .iter()
                .map(|callee| &self.0[&key(callee)])
                .collect();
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
