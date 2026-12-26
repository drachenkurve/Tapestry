use super::*;

// One `Save` that is not taken back yet, while numbers are folded.
pub(super) struct Open {
    // Where it was and went, whether the number was 0 there, where the sum around it began, and whether a skip lands inside from before it or leaves past its end.
    pub(super) written: usize,
    pub(super) at: usize,
    pub(super) zero: bool,
    pub(super) sum_from: Option<usize>,
    pub(super) crossed: bool,
    pub(super) farthest: usize,
}

// Takes back the innermost sum that is open: the one around it gets the skips that left it.
pub(super) fn close_sum(open: &mut Vec<Open>) -> Option<Open> {
    let closed = open.pop()?;
    if let Some(around) = open.last_mut() {
        around.farthest = around.farthest.max(closed.farthest);
    }

    Some(closed)
}

// Folds the numbers from `from` on, in one loop that follows where the number is surely 0:
// a sum worked out on its own and added some times is added that many times itself, a comparison of one variable and constants becomes one test of the variable,
// and a `Save` where the number is 0 goes with the step that takes it back, if that leaves the number as it is.
// A skip only goes forward, so whether the number is 0 where it lands is known when the step is met.
pub(super) fn fold_numbers(
    out: &mut Vec<Op>,
    placed: &mut Vec<(usize, Span)>,
    from: usize,
    unread: &[bool],
) {
    let tail: Vec<Op> = out[from..].to_vec();
    // Where each skip that lands on a step comes from, the first of them.
    let mut first_from: Vec<Option<usize>> = vec![None; tail.len() + 1];
    for (at, op) in tail.iter().enumerate() {
        if let Op::SkipIf(_, to) = op
            && let Some(to) = (*to as usize).checked_sub(from)
        {
            let first = &mut first_from[to.min(tail.len())];
            *first = Some(first.map_or(at, |first| first.min(at)));
        }
    }

    let mut done: Vec<Op> = Vec::with_capacity(tail.len());
    let mut gone: Vec<bool> = Vec::with_capacity(tail.len());
    let mut moved = Vec::with_capacity(tail.len() + 1);
    let mut zero_where: HashMap<usize, bool> = HashMap::new();
    let mut open: Vec<Open> = Vec::new();
    // Whether the number is surely 0, and where the sum since it last was began, if nothing but additions came since.
    let mut zero = true;
    let mut sum_from = Some(0);
    // Which step of before each one in `done` was, so the places of those that go can go too; one made anew was none.
    let mut origin: Vec<usize> = Vec::with_capacity(tail.len());
    let push =
        |done: &mut Vec<Op>, gone: &mut Vec<bool>, origin: &mut Vec<usize>, from: usize, op: Op| {
            done.push(op);
            gone.push(false);
            origin.push(from);
        };
    for (at, &op) in tail.iter().enumerate() {
        if let Some(first) = first_from[at] {
            zero &= zero_where.remove(&at).unwrap_or(true);
            sum_from = zero.then_some(done.len());
            // The sums opened after where the skip comes from are the last ones on the stack.
            open.iter_mut()
                .rev()
                .take_while(|open| first < open.written)
                .for_each(|open| open.crossed = true);
        }

        moved.push(done.len());
        match op {
            Op::Save => {
                open.push(Open {
                    written: at,
                    at: done.len(),
                    zero,
                    sum_from,
                    crossed: false,
                    farthest: 0,
                });
                push(&mut done, &mut gone, &mut origin, at, op);
                zero = true;
                sum_from = Some(done.len());
            }
            Op::Add(..) | Op::AddConstant(_) => {
                push(&mut done, &mut gone, &mut origin, at, op);
                zero = false;
            }
            Op::Join(times) => {
                let Some(started) = close_sum(&mut open) else {
                    push(&mut done, &mut gone, &mut origin, at, op);
                    zero = false;
                    sum_from = None;
                    continue;
                };

                let whole = !started.crossed && started.farthest <= at;
                let inside = &done[started.at + 1..];
                let linear = inside
                    .iter()
                    .all(|op| matches!(op, Op::Add(..) | Op::AddConstant(_)));
                let scaled: Option<Vec<Op>> = linear
                    .then(|| {
                        inside
                            .iter()
                            .map(|op| match *op {
                                Op::Add(n, variable) => {
                                    n.checked_mul(times).map(|n| Op::Add(n, variable))
                                }
                                Op::AddConstant(n) => n.checked_mul(times).map(Op::AddConstant),
                                op => Some(op),
                            })
                            .collect()
                    })
                    .flatten();
                match scaled {
                    Some(scaled) if whole => {
                        done.truncate(started.at);
                        origin.truncate(started.at);
                        gone.truncate(started.at);
                        let empty = scaled.is_empty();
                        for op in scaled {
                            push(&mut done, &mut gone, &mut origin, usize::MAX, op);
                        }

                        zero = started.zero && empty;
                        sum_from = started.sum_from;
                    }
                    // Added once, or as 0, to a number that was 0: the number is what it is.
                    _ if whole && started.zero && (times == 1 || zero) => gone[started.at] = true,
                    _ => {
                        push(&mut done, &mut gone, &mut origin, at, op);
                        zero = false;
                        sum_from = None;
                    }
                }
            }
            Op::Count(0) => match close_sum(&mut open) {
                Some(started)
                    if !started.crossed && started.farthest <= at && started.zero && zero =>
                {
                    gone[started.at] = true
                }
                started => {
                    push(&mut done, &mut gone, &mut origin, at, op);
                    zero = started.is_some_and(|started| started.zero);
                    sum_from = None;
                }
            },
            Op::Count(_) | Op::Combine(_) => {
                close_sum(&mut open);
                push(&mut done, &mut gone, &mut origin, at, op);
                zero = false;
                sum_from = None;
            }
            Op::Clamp(_) => {
                close_sum(&mut open);
                close_sum(&mut open);
                push(&mut done, &mut gone, &mut origin, at, op);
                zero = false;
                sum_from = None;
            }
            Op::Test(operator, n) => {
                let test = sum_from.and_then(|start| match done[start..] {
                    [] => Some(Op::Constant(operator.evaluate(0, n))),
                    [Op::AddConstant(k)] => Some(Op::Constant(operator.evaluate(k, n))),
                    [Op::Add(1, variable)] => Some(Op::TestVariable(variable, operator, n)),
                    [Op::Add(1, variable), Op::AddConstant(k)]
                    | [Op::AddConstant(k), Op::Add(1, variable)] => n
                        .checked_sub(k)
                        .map(|n| Op::TestVariable(variable, operator, n)),
                    [Op::Add(-1, variable)] => n
                        .checked_neg()
                        .map(|n| Op::TestVariable(variable, operator.mirrored(), n)),
                    [Op::Add(-1, variable), Op::AddConstant(k)]
                    | [Op::AddConstant(k), Op::Add(-1, variable)] => k
                        .checked_sub(n)
                        .map(|n| Op::TestVariable(variable, operator.mirrored(), n)),
                    _ => None,
                });
                match (test, sum_from) {
                    (Some(test), Some(start)) if !gone[start..].contains(&true) => {
                        done.truncate(start);
                        origin.truncate(start);
                        gone.truncate(start);
                        push(&mut done, &mut gone, &mut origin, at, test);
                    }
                    _ => push(&mut done, &mut gone, &mut origin, at, op),
                }

                zero = true;
                sum_from = Some(done.len());
            }
            // A value that nothing reads goes with the sum it keeps, if that began where the number was 0 and is of constants that fit:
            // the number is 0 after it either way, and the store finds nothing to report.
            Op::Store(_) => {
                let fits = |done: &[Op]| {
                    done.iter()
                        .try_fold(0i64, |sum, op| {
                            if let Op::AddConstant(n) = op {
                                sum.checked_add(*n)
                            } else {
                                None
                            }
                        })
                        .is_some()
                };
                match sum_from {
                    Some(start) if unread[at] && fits(&done[start..]) => {
                        done.truncate(start);
                        origin.truncate(start);
                        gone.truncate(start);
                    }
                    _ => push(&mut done, &mut gone, &mut origin, at, op),
                }

                zero = true;
                sum_from = Some(done.len());
            }
            Op::SkipIf(_, to) => {
                push(&mut done, &mut gone, &mut origin, at, op);
                let to = (to as usize).saturating_sub(from);
                let there = zero_where.entry(to).or_insert(true);
                *there &= zero;
                // Only the innermost sum takes it now; the ones around it take it when it closes.
                if let Some(top) = open.last_mut() {
                    top.farthest = top.farthest.max(to);
                }

                sum_from = zero.then_some(done.len());
            }
            // An answer leaves the number as it is; where that is 0, a sum starts after it.
            Op::TestVariable(..) | Op::Constant(_) | Op::Flip | Op::Stage(..) | Op::Claim(_) => {
                push(&mut done, &mut gone, &mut origin, at, op);
                if zero {
                    sum_from = Some(done.len());
                }
            }
            Op::Load(..) | Op::Call(..) | Op::Index(..) | Op::Table(_) => {
                push(&mut done, &mut gone, &mut origin, at, op);
                zero = false;
                sum_from = None;
            }
        }
    }

    moved.push(done.len());
    // The places the steps took in `done`, then where they are once the `Save`s that went are left out.
    let mut kept_at = Vec::with_capacity(done.len() + 1);
    let mut kept: Vec<Op> = Vec::with_capacity(done.len());
    let mut origins: Vec<usize> = Vec::with_capacity(done.len());
    for (at, &op) in done.iter().enumerate() {
        kept_at.push(from + kept.len());
        if !gone[at] {
            kept.push(op);
            origins.push(origin[at]);
        }
    }

    kept_at.push(from + kept.len());
    let place = |inside: usize| kept_at[moved[inside.min(moved.len() - 1)].min(kept_at.len() - 1)];
    for op in &mut kept {
        if let Op::SkipIf(_, to) = op
            && let Some(inside) = (*to as usize).checked_sub(from)
        {
            *to = place(inside) as u32;
        }
    }

    replace(placed, from, tail.len(), &origins);
    out.truncate(from);
    out.extend(kept);
}

// The skips that go to the step that comes next anyway, found from the end back, so one left out can leave the one before it with nothing to skip either.
pub(super) fn skips_to_next(tail: &[Op], from: usize) -> Vec<bool> {
    let mut gone = vec![false; tail.len()];
    // The first step from each one on that stays.
    let mut next = vec![tail.len(); tail.len() + 1];
    for at in (0..tail.len()).rev() {
        if let Op::SkipIf(_, to) = tail[at]
            && let Some(to) = (to as usize).checked_sub(from)
            && next[at + 1] == next[to.min(tail.len())]
        {
            gone[at] = true;
            next[at] = next[at + 1];
            continue;
        }

        next[at] = at;
    }

    gone
}

// The steps from `from` on without the ones marked gone; skips and places go where their steps went.
pub(super) fn drop_steps(
    out: &mut Vec<Op>,
    placed: &mut Vec<(usize, Span)>,
    from: usize,
    gone: &[bool],
) {
    if !gone.contains(&true) {
        return;
    }

    let mut moved = Vec::with_capacity(gone.len() + 1);
    let mut kept = Vec::with_capacity(gone.len());
    for (at, &op) in out[from..].iter().enumerate() {
        moved.push(from + kept.len());
        if !gone[at] {
            kept.push(op);
        }
    }

    moved.push(from + kept.len());
    for op in &mut kept {
        if let Op::SkipIf(_, to) = op
            && let Some(inside) = (*to as usize).checked_sub(from)
        {
            *to = moved[inside.min(moved.len() - 1)] as u32;
        }
    }

    let origins: Vec<usize> = (0..gone.len()).filter(|&at| !gone[at]).collect();
    replace(placed, from, gone.len(), &origins);
    out.truncate(from);
    out.extend(kept);
}

// A step of a function written in, with its kept values moved this far on and its functions and tables among those of the code.
pub(super) fn moved_op(
    op: Op,
    offset: u32,
    function: Option<&Code>,
    calls: &mut Vec<Arc<Code>>,
    tables: &mut Vec<Arc<[i64]>>,
) -> Op {
    let Some(function) = function else {
        return op;
    };

    match op {
        Op::Load(times, place) => Op::Load(times, place + offset),
        Op::Store(place) => Op::Store(place + offset),
        Op::Call(callee, first, count) => Op::Call(
            linked(calls, &function.calls[callee as usize]),
            first + offset,
            count,
        ),
        Op::Table(table) => Op::Table(linked(tables, &function.tables[table as usize])),
        op => op,
    }
}

// The place of a function or a table among those of the code, added if it is not there yet.
pub(super) fn linked<T: ?Sized>(list: &mut Vec<Arc<T>>, item: &Arc<T>) -> u32 {
    let place = list
        .iter()
        .position(|known| Arc::ptr_eq(known, item))
        .unwrap_or_else(|| {
            list.push(item.clone());
            list.len() - 1
        });
    place as u32
}

// How many kept places steps use.
pub(super) fn slots(steps: &[Op]) -> u32 {
    let used = steps.iter().map(|op| match *op {
        Op::Load(_, place) | Op::Store(place) => place + 1,
        Op::Call(_, first, count) => first + count,
        _ => 0,
    });
    used.max().unwrap_or(0)
}

// Where the steps that have a place of their own went; a step that became several keeps its place on each of them.
pub(super) fn place(
    placed: &mut Vec<(usize, Span)>,
    places: Option<&Places>,
    moved: &[usize],
    end: usize,
) {
    for (step, span) in places.iter().flat_map(|places| &places.steps) {
        let start = moved.get(*step).copied().unwrap_or(end);
        // The end of the steps keeps its place; a step that became nothing has none.
        let stop = moved.get(step + 1).copied().unwrap_or(start + 1);
        placed.extend((start..stop).map(|at| (at, span.clone())));
    }
}

// The places of the steps from `from` on, moved with them: `origins` says which step of before each one that stays was; the place of one that went goes too.
pub(super) fn replace(
    placed: &mut Vec<(usize, Span)>,
    from: usize,
    before: usize,
    origins: &[usize],
) {
    let mut now: HashMap<usize, usize> = HashMap::new();
    for (at, &origin) in origins.iter().enumerate() {
        now.entry(origin).or_insert(from + at);
    }

    placed.retain_mut(|(step, _)| {
        let Some(inside) = step.checked_sub(from) else {
            return true;
        };

        if inside >= before {
            *step = from + origins.len();
            return true;
        }

        match now.get(&inside) {
            Some(&at) => {
                *step = at;
                true
            }
            None => false,
        }
    });
}

// Leaves out the functions and tables that no step uses any more, and numbers the others again.
pub fn prune(steps: &mut [Op], calls: &mut Vec<Arc<Code>>, tables: &mut Vec<Arc<[i64]>>) {
    let (mut call_places, mut table_places) = (vec![None; calls.len()], vec![None; tables.len()]);
    let (mut used_calls, mut used_tables) = (Vec::new(), Vec::new());
    for op in steps.iter_mut() {
        match op {
            Op::Call(function, ..) => {
                let place = call_places[*function as usize].get_or_insert_with(|| {
                    used_calls.push(calls[*function as usize].clone());
                    used_calls.len() as u32 - 1
                });
                *function = *place;
            }
            Op::Table(table) => {
                let place = table_places[*table as usize].get_or_insert_with(|| {
                    used_tables.push(tables[*table as usize].clone());
                    used_tables.len() as u32 - 1
                });
                *table = *place;
            }
            _ => {}
        }
    }

    *calls = used_calls;
    *tables = used_tables;
}

// What a function gives for these values, worked out now; None if that fails.
pub(super) fn called(callee: &Arc<Code>, given: &[i64]) -> Option<(i64, bool)> {
    let mut steps = Vec::with_capacity(given.len() * 4 + 1);
    for (place, &value) in (0..).zip(given) {
        steps.extend([
            Op::Save,
            Op::AddConstant(value),
            Op::Store(place),
            Op::Join(0),
        ]);
    }

    steps.push(Op::Call(0, 0, given.len() as u32));
    let calls = [callee.clone()];
    run::<i128>(
        &steps,
        Links {
            calls: &calls,
            tables: &[],
        },
        0,
        &[],
    )
    .ok()
}
