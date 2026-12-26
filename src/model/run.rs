use super::*;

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
