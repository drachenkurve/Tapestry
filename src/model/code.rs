use super::*;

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
