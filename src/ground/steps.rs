use super::*;

// What a claim with a condition is, while its condition is being compiled.
#[derive(Clone, Copy)]
pub(super) enum Shape {
    Invariably,
    Possibly,
    Inevitably,
    FiresThen(Fired),
}

// The most steps of a function that is written in where it is called, instead of called.
pub(super) const INLINE_STEPS: usize = 64;

// The most steps of a kept value whose size is worked out before the search.
pub(super) const STORED_STEPS: usize = 256;

pub(super) fn not_a_claim(span: &Span) -> Diagnostic {
    Diagnostic::error("an `assert` is made of claims about the story", span.clone(), "not a claim")
        .note("claims are `invariably(...)`, `possibly(...)` and `inevitably(...)`, joined by `!`, `&&` and `||`; conditions, `ends` and `fires` stand inside them")
}

// The steps of one expression while they are put together.
#[derive(Default)]
pub(super) struct Steps {
    pub(super) steps: Vec<Op>,
    pub(super) places: Vec<(usize, Span)>,
    // Where each number starts that is not finished; one after `begin` starts with a `Save`.
    pub(super) starts: Vec<usize>,
    // Whether each variable can only be 0 or 1, so that it counts for its own value.
    pub(super) binary: Rc<Vec<bool>>,
    // The functions the steps call and the tables they read by a position.
    pub(super) calls: Vec<Arc<Code>>,
    // A step found to read the state, the last time steps were worked out to see whether they make one number.
    pub(super) read_at: Option<usize>,
    pub(super) tables: Vec<Arc<[i64]>>,
}

impl Steps {
    // The place of a function among those the steps call.
    pub(super) fn call(&mut self, code: &Arc<Code>) -> u32 {
        let place = self
            .calls
            .iter()
            .position(|known| Arc::ptr_eq(known, code))
            .unwrap_or_else(|| {
                self.calls.push(code.clone());
                self.calls.len() - 1
            });
        place as u32
    }

    // The place of a table among those the steps read.
    pub(super) fn table(&mut self, table: &Arc<[i64]>) -> u32 {
        let place = self
            .tables
            .iter()
            .position(|known| Arc::ptr_eq(known, table))
            .unwrap_or_else(|| {
                self.tables.push(table.clone());
                self.tables.len() - 1
            });
        place as u32
    }

    // Adds a step, or puts it together with the ones before it.
    pub(super) fn emit(&mut self, op: Op) {
        let out = &mut self.steps;
        match (op, out.as_mut_slice()) {
            (Op::AddConstant(more), [.., Op::AddConstant(n)]) if n.checked_add(more).is_some() => {
                *n += more
            }
            // Counted 0 times, the test only gives its answer, and the number is left as it was.
            (
                Op::Count(0),
                [
                    ..,
                    Op::Save,
                    test @ (Op::TestVariable(..) | Op::Constant(_)),
                ],
            ) => {
                let test = *test;
                out.truncate(out.len() - 2);
                out.push(test);
            }
            // A variable that is only ever 0 or 1 counts for its own value; an int or an enum does not.
            (Op::Count(times), [.., Op::Save, Op::TestVariable(variable, Operator::Equal, 1)])
                if self
                    .binary
                    .get(*variable as usize)
                    .copied()
                    .unwrap_or(false) =>
            {
                let add = Op::Add(times, *variable);
                out.truncate(out.len() - 2);
                out.push(add);
            }
            (Op::Count(times), [.., Op::Save, Op::Constant(on)]) => {
                let add = Op::AddConstant(if *on { times } else { 0 });
                out.truncate(out.len() - 2);
                self.emit(add);
            }
            _ => out.push(op),
        }
    }

    pub(super) fn begin(&mut self) {
        self.starts.push(self.steps.len());
        self.steps.push(Op::Save);
    }

    // The number that was begun last is finished.
    pub(super) fn join(&mut self, times: i64) {
        let start = self.starts.pop().unwrap_or(0);
        match scaled(&self.steps[start + 1..], times) {
            Some(sum) => {
                self.steps.truncate(start);
                sum.into_iter().for_each(|op| self.emit(op));
            }
            None => self.steps.push(Op::Join(times)),
        }
    }

    // Makes one number of the last two; the mistake if they are constants that cannot be combined.
    // `fits` says whether steps surely give a number within 64 bits.
    // Keeps the number worked out since the last start; where it may not fit in 64 bits, the step has its place.
    // A long value is taken to be one that may not, so that values kept inside values are not looked through again and again.
    pub(super) fn store(&mut self, place: u32, span: &Span, fits: &dyn Fn(&[Op], Links) -> bool) {
        let first = self.starts.last().map_or(0, |start| start + 1);
        if self.steps.len() - first > STORED_STEPS
            || !fits(
                &self.steps[first..],
                Links {
                    calls: &self.calls,
                    tables: &self.tables,
                },
            )
        {
            self.places.push((self.steps.len(), span.clone()));
        }

        self.steps.push(Op::Store(place));
    }

    pub(super) fn combine(
        &mut self,
        arithmetic: Arithmetic,
        span: &Span,
        fits: &dyn Fn(&[Op], Links) -> bool,
    ) -> Option<Reason> {
        let second = self.starts.pop().unwrap_or(0);
        let first = self.starts.last().map_or(0, |start| start + 1);
        let (left, right) = (&self.steps[first..second], &self.steps[second + 1..]);
        let sides = (constant(left), constant(right));
        let mut mistake = None;
        let simple = match (sides, arithmetic) {
            ((Some(a), Some(b)), _) => combine(arithmetic, a, b)
                .map_err(|reason| mistake = Some(reason))
                .ok()
                .map(|n| vec![Op::AddConstant(n)]),
            // Spread over a sum only where the product surely fits, so that it is still checked where it may not.
            ((Some(n), None), Arithmetic::Multiply) => scaled(right, n).filter(|steps| {
                fits(
                    steps,
                    Links {
                        calls: &self.calls,
                        tables: &self.tables,
                    },
                )
            }),
            ((None, Some(n)), Arithmetic::Multiply) => scaled(left, n).filter(|steps| {
                fits(
                    steps,
                    Links {
                        calls: &self.calls,
                        tables: &self.tables,
                    },
                )
            }),
            (
                (None, Some(0)),
                Arithmetic::Divide
                | Arithmetic::Remainder
                | Arithmetic::DivideUp
                | Arithmetic::DivideDown
                | Arithmetic::DivideNearest,
            ) => {
                mistake = Some(Reason::DivisionByZero);
                None
            }
            _ => None,
        };

        match simple {
            Some(steps) => {
                self.steps.truncate(first);
                self.steps.extend(steps);
            }
            None => {
                self.places.push((self.steps.len(), span.clone()));
                self.steps.push(Op::Combine(arithmetic));
            }
        }

        mistake
    }

    // The same for `math.clamp` or `math.wrap` and the last three numbers.
    pub(super) fn clamp(&mut self, bounded: Bounded, span: &Span) -> Option<Reason> {
        let high = self.starts.pop().unwrap_or(0);
        let low = self.starts.pop().unwrap_or(0);
        let value = self.starts.last().map_or(0, |start| start + 1);
        let parts = [value..low, low + 1..high, high + 1..self.steps.len()]
            .map(|part| constant(&self.steps[part]));
        let mut mistake = None;
        if let [_, Some(low), Some(high)] = parts {
            mistake = bound(bounded, low, low, high).err();
        }

        if let ([Some(n), Some(low), Some(high)], None) = (parts, mistake) {
            self.steps.truncate(value);
            self.steps
                .push(Op::AddConstant(bound(bounded, n, low, high).unwrap_or(n)));
        } else {
            self.places.push((self.steps.len(), span.clone()));
            self.steps.push(Op::Clamp(bounded));
        }

        mistake
    }

    // The end of a value that was begun only to see whether it fails.
    pub(super) fn attempt(&mut self) {
        let start = self.starts.pop().unwrap_or(0);
        if self.steps[start..]
            .iter()
            .any(|op| matches!(op, Op::Combine(_) | Op::Clamp(_)))
        {
            return self.steps.push(Op::Join(0));
        }

        self.steps.truncate(start);
    }

    // The end of a const or a call: if it reads nothing, its steps become its value.
    // A call looks at nothing only if the function reads nothing of the state; the values it gets are kept in these steps.
    pub(super) fn settle(
        &mut self,
        is_bool: bool,
        reads: &dyn Fn(&Arc<Code>) -> bool,
    ) -> Option<i64> {
        let start = if is_bool {
            self.starts.pop()?
        } else {
            self.starts.last()? + 1
        };
        // A step that reads the state keeps every number around it from being one; one found before is found again without a walk,
        // so calls nested in each other that read the state cost one walk in all.
        let reads_state = |op: &Op| match *op {
            Op::Call(function, ..) => reads(&self.calls[function as usize]),
            Op::Load(..) | Op::Store(_) => false,
            op => op.looks(),
        };
        if let Some(at) = self.read_at
            && at >= start
            && self.steps.get(at).is_some_and(reads_state)
        {
            return None;
        }

        let body = &self.steps[start..];
        // A kept value read here was put there by these steps, as the values of a function written in are.
        let mut stored = HashSet::new();
        for (at, op) in body.iter().enumerate() {
            let looks = match *op {
                Op::Store(place) => {
                    stored.insert(place);
                    false
                }
                Op::Load(_, place) => !stored.contains(&place),
                op => reads_state(&op),
            };
            if looks {
                if reads_state(op) {
                    self.read_at = Some(start + at);
                }

                return None;
            }
        }

        if body.is_empty() {
            return None;
        }

        // The kept places of nested calls go as deep as the nesting, so they are numbered again from 0 for this run, the values of one call still side by side.
        let mut slots: Vec<u32> = body
            .iter()
            .flat_map(|op| match *op {
                Op::Store(place) | Op::Load(_, place) => place..place + 1,
                Op::Call(_, first, count) => first..first + count,
                _ => 0..0,
            })
            .collect();
        slots.sort_unstable();
        slots.dedup();
        let dense: HashMap<u32, u32> = (0..).zip(&slots).map(|(at, &place)| (place, at)).collect();
        let steps: Vec<Op> = body
            .iter()
            .map(|op| match *op {
                Op::Store(place) => Op::Store(dense[&place]),
                Op::Load(times, place) => Op::Load(times, dense[&place]),
                Op::Call(function, first, count) => {
                    Op::Call(function, if count == 0 { 0 } else { dense[&first] }, count)
                }
                Op::SkipIf(when, to) => Op::SkipIf(when, to - start as u32),
                op => op,
            })
            .collect();
        let (number, answer) = run::<i128>(
            &steps,
            Links {
                calls: &self.calls,
                tables: &self.tables,
            },
            0,
            &[],
        )
        .ok()?;
        self.steps.truncate(start);
        self.places.retain(|(step, _)| *step < start);
        self.steps.push(if is_bool {
            Op::Constant(answer)
        } else {
            Op::AddConstant(number)
        });
        Some(if is_bool { i64::from(answer) } else { number })
    }

    // Compares the number worked out since its start with 0, in one step where it can be.
    pub(super) fn close(&mut self, operator: Operator) {
        let start = self.starts.pop().unwrap_or(0);
        let number = |op: &Op| {
            if let Op::AddConstant(n) = op {
                Some(*n)
            } else {
                None
            }
        };
        let is_sum = self.steps[start..]
            .iter()
            .all(|op| matches!(op, Op::Add(..) | Op::AddConstant(_)));
        let sum = self.steps[start..]
            .iter()
            .filter_map(number)
            .try_fold(0i64, i64::checked_add)
            .filter(|sum| *sum != i64::MIN);
        let (true, Some(sum)) = (is_sum, sum) else {
            return self.steps.push(Op::Test(operator, 0));
        };

        let variables: Vec<Op> = self
            .steps
            .drain(start..)
            .filter(|op| number(op).is_none())
            .collect();
        match variables.as_slice() {
            [] => self.steps.push(Op::Constant(operator.evaluate(sum, 0))),
            [Op::Add(1, variable)] => self.steps.push(Op::TestVariable(*variable, operator, -sum)),
            [Op::Add(-1, variable)] => {
                self.steps
                    .push(Op::TestVariable(*variable, operator.mirrored(), sum))
            }
            _ => {
                self.steps.extend(variables);
                self.steps.push(Op::Test(operator, -sum));
            }
        }
    }
}

// Puts a test in front of a condition: where it fails, the condition fails without working out the rest.
pub(super) fn put_first(condition: &mut Code, test: [Op; 1]) {
    let before = 2;
    for op in &mut condition.steps {
        if let Op::SkipIf(_, to) = op {
            *to += before as u32;
        }
    }

    if let Some(places) = &mut condition.places {
        places
            .steps
            .iter_mut()
            .for_each(|(step, _)| *step += before);
    }

    let end = (condition.steps.len() + before) as u32;
    condition
        .steps
        .splice(0..0, [test[0], Op::SkipIf(false, end)]);
}

pub(super) fn constant(steps: &[Op]) -> Option<i64> {
    if let [Op::AddConstant(n)] = steps {
        Some(*n)
    } else {
        None
    }
}

// A sum of variables and constants, this many times; None if it is anything else, or too large.
// A sum longer than this is not spread out, so that a sum that grows step by step is not copied again at every step.
pub(super) const SCALED_STEPS: usize = 256;

pub(super) fn scaled(steps: &[Op], times: i64) -> Option<Vec<Op>> {
    if steps.len() > SCALED_STEPS {
        return None;
    }

    let scale = |op: &Op| match op {
        Op::Add(n, variable) => Some(Op::Add(n.checked_mul(times)?, *variable)),
        Op::AddConstant(n) => Some(Op::AddConstant(n.checked_mul(times)?)),
        _ => None,
    };
    steps.iter().map(scale).collect()
}

// Makes the skip at `from` go on after the last change.
pub(super) fn land(changes: &mut [Change], from: usize) {
    let end = changes.len();
    if let Change::Unless(_, to) | Change::Skip(to) = &mut changes[from] {
        *to = end;
    }
}
