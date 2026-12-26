use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;

use crate::model::{Code, Links, Op, Places, bound, combine, run};
use crate::syntax::Span;

mod clean;
mod fold;
mod known;

use clean::*;
pub use fold::*;
pub use known::*;

// What is known of the compiled functions: whether each reads the state, and how many steps calling it runs at most, its own and those of the functions it calls, each once.
// And whether what each gives surely fits in 64 bits, so it needs no check where it leaves it.
pub struct Functions<'f> {
    pub reads: &'f dyn Fn(&Arc<Code>) -> bool,
    pub cost: &'f dyn Fn(&Arc<Code>) -> usize,
    pub fits: &'f dyn Fn(&Arc<Code>) -> bool,
}

// The steps of one code being gone through: the code itself, or a function written in where it was called.
struct Frame {
    // The function, or None for the code itself.
    function: Option<Arc<Code>>,
    at: usize,
    // Where each step and the end went, and what waits for each step a skip goes to.
    moved: Vec<usize>,
    waiting: HashMap<usize, (Known, Mark)>,
    // The skips written out for it, which go to steps of its own.
    skips: Vec<usize>,
    // Its kept values are this many places further on.
    offset: u32,
    // For a function: how to go back to the call if what it comes to is larger than the function.
    back: Option<Back>,
}

// What was there before a function was written in: the call, its known values, where the steps and places ended, what was known and how many kept values had changed.
struct Back {
    call: Op,
    given: Vec<Option<i64>>,
    steps: usize,
    places: usize,
    body: usize,
    known: Known,
    kept: usize,
}

// The steps of a code with what is known put in: a kept value read as its number, a call of a function that reads nothing of the state with known values as what it gives,
// a comparison, a table or a position that is known as its result, and a function that gets a known value written in, so what it knows is put into it too.
// A step that no way reaches is left out, so what is written in is as long as what can run.
// A function written in stays only if it comes to no more steps than calling it runs: each step runs at most once, so it then costs no more than the call.
// A function and known values that came to more are remembered and called from then on, so each is tried once.
// A function changes nothing, so this is the same as working it out in the state; None when nothing is known that helps.
// One loop: a skip only goes forward, so what reaches a step is known when it is met, and the functions written in wait on a stack of frames.
pub fn propagate(
    code: &Code,
    calls: &mut Vec<Arc<Code>>,
    tables: &mut Vec<Arc<[i64]>>,
    functions: &Functions,
) -> Option<(Vec<Op>, Placed)> {
    let reads = functions.reads;
    let mut out: Vec<Op> = Vec::with_capacity(code.steps.len());
    let mut placed: Vec<(usize, Span)> = Vec::new();
    let mut larger: HashSet<(usize, Vec<Option<i64>>)> = HashSet::new();
    let mut free = slots(&code.steps);
    let mut frames = vec![Frame {
        function: None,
        at: 0,
        moved: Vec::with_capacity(code.steps.len() + 1),
        waiting: HashMap::new(),
        skips: Vec::new(),
        offset: 0,
        back: None,
    }];
    let mut known = Some(Known {
        number: Some(0),
        answer: Some(true),
        saved: Saved::default(),
    });
    let mut kept = Kept::default();
    let mut changed = false;
    while let Some(frame) = frames.last_mut() {
        let steps: &[Op] = frame
            .function
            .as_ref()
            .map_or(&code.steps, |function| &function.steps);
        let at = frame.at;
        known = match (known, frame.waiting.remove(&at)) {
            (Some(here), Some((there, mark))) => {
                kept.meet(&mark);
                Some(here.meet(&there)?)
            }
            (None, Some((there, mark))) => {
                kept.restore(&mark);
                Some(there)
            }
            (here, None) => here,
        };
        frame.moved.push(out.len());
        let Some(&op) = steps.get(at) else {
            // The end of a frame: its skips and places get where their steps went, and a function gives back what it worked out.
            let frame = frames.pop()?;
            for &skip in &frame.skips {
                if let Op::SkipIf(_, to) = &mut out[skip] {
                    *to = frame.moved[*to as usize] as u32;
                }
            }

            if let (Some(function), Some(back)) = (&frame.function, frame.back) {
                place(
                    &mut placed,
                    function.places.as_deref(),
                    &frame.moved,
                    out.len(),
                );
                clean(&mut out, &mut placed, back.body, frame.offset);
                if out.len() - back.body > (functions.cost)(function) {
                    out.truncate(back.steps);
                    placed.truncate(back.places);
                    larger.insert((Arc::as_ptr(function) as usize, back.given));
                    out.push(back.call);
                    kept.restore(&Mark {
                        at: back.kept,
                        unknown: HashSet::new(),
                    });
                    let mut now = back.known;
                    now.answer = None;
                    now.number = None;
                    known = Some(now);
                    continue;
                }

                // What it gives has to fit in 64 bits where it leaves it, as a call checks: kept for a moment and read back.
                if !(functions.fits)(function) {
                    let place = free;
                    free += 1;
                    placed.extend(
                        function
                            .places
                            .as_ref()
                            .map(|places| (out.len(), places.whole.clone())),
                    );
                    out.extend([Op::Store(place), Op::Load(1, place)]);
                }

                out.push(Op::Join(1));
                if let Some(now) = &mut known {
                    let saved = now.saved.pop()?;
                    now.number = saved
                        .zip(now.number)
                        .and_then(|(saved, number)| saved.checked_add(number));
                }

                continue;
            }

            place(&mut placed, code.places.as_deref(), &frame.moved, out.len());
            continue;
        };

        frame.at += 1;
        let offset = frame.offset;
        let Some(now) = &mut known else {
            continue;
        };

        let function = frame.function.clone();
        let op = moved_op(op, offset, function.as_deref(), calls, tables);
        let number = now.number;
        let mut after_number = None;
        match op {
            Op::Add(..) => out.push(op),
            Op::AddConstant(n) => {
                out.push(op);
                after_number = number.and_then(|number| number.checked_add(n));
            }
            Op::Test(operator, n) => match number
                .and_then(|number| number.checked_neg().map(|negative| (number, negative)))
            {
                Some((number, negative)) => {
                    let holds = operator.evaluate(number, n);
                    if number != 0 {
                        out.push(Op::AddConstant(negative));
                    }

                    out.push(Op::Constant(holds));
                    now.answer = Some(holds);
                    after_number = Some(0);
                    changed = true;
                }
                None => {
                    out.push(op);
                    now.answer = None;
                    after_number = Some(0);
                }
            },
            Op::TestVariable(..) | Op::Claim(_) | Op::Stage(..) => {
                out.push(op);
                now.answer = None;
                after_number = number;
            }
            Op::Constant(on) => {
                out.push(op);
                now.answer = Some(on);
                after_number = number;
            }
            Op::Flip => {
                out.push(op);
                now.answer = now.answer.map(|on| !on);
                after_number = number;
            }
            // One that never goes is left out.
            Op::SkipIf(when, _) if now.answer == Some(!when) => {
                after_number = number;
                changed = true;
            }
            Op::SkipIf(when, to) => {
                let frame = frames.last_mut()?;
                frame.skips.push(out.len());
                out.push(op);
                after_number = number;
                if now.answer != Some(!when) {
                    let mut there = now.clone();
                    there.number = number;
                    let met = match frame.waiting.remove(&(to as usize)) {
                        Some((waits, mark)) => (waits.meet(&there)?, kept.join(mark, kept.mark())),
                        None => (there, kept.mark()),
                    };
                    frame.waiting.insert(to as usize, met);
                }

                if now.answer == Some(when) {
                    known = None;
                    continue;
                }
            }
            Op::Save => {
                out.push(op);
                now.saved.push(number);
                after_number = Some(0);
            }
            Op::Count(times) => {
                out.push(op);
                let saved = now.saved.pop()?;
                after_number = saved
                    .zip(now.answer)
                    .and_then(|(saved, on)| saved.checked_add(if on { times } else { 0 }));
            }
            Op::Combine(arithmetic) => {
                out.push(op);
                let first = now.saved.pop()?;
                after_number = first
                    .zip(number)
                    .and_then(|(first, number)| combine(arithmetic, first, number).ok());
            }
            Op::Clamp(bounded) => {
                out.push(op);
                let low = now.saved.pop()?;
                let value = now.saved.pop()?;
                after_number = match (value, low, number) {
                    (Some(value), Some(low), Some(high)) => bound(bounded, value, low, high).ok(),
                    _ => None,
                };
            }
            Op::Join(times) => {
                out.push(op);
                let saved = now.saved.pop()?;
                after_number = saved.zip(number).and_then(|(saved, number)| {
                    number
                        .checked_mul(times)
                        .and_then(|more| saved.checked_add(more))
                });
            }
            Op::Store(place) => {
                out.push(op);
                kept.know(place, number);
                after_number = Some(0);
            }
            Op::Load(times, place) => {
                match kept.get(place).and_then(|value| value.checked_mul(times)) {
                    Some(more) => {
                        out.push(Op::AddConstant(more));
                        after_number = number.and_then(|number| number.checked_add(more));
                        changed = true;
                    }
                    None => out.push(op),
                }
            }
            Op::Call(function, first, count) => {
                let callee = calls[function as usize].clone();
                let given: Vec<Option<i64>> = (first..first + count)
                    .map(|place| kept.get(place))
                    .collect();
                let all: Option<Vec<i64>> = given.iter().copied().collect();
                if let Some((value, holds)) = all
                    .filter(|_| !reads(&callee))
                    .and_then(|all| called(&callee, &all))
                {
                    if value != 0 {
                        out.push(Op::AddConstant(value));
                    }

                    out.push(Op::Constant(holds));
                    now.answer = Some(holds);
                    now.number = number.and_then(|number| number.checked_add(value));
                    changed = true;
                    continue;
                }

                // A function that gets a known value goes on in a frame of its own, as if it were written here.
                let some = given.iter().any(Option::is_some);
                if some && !larger.contains(&(Arc::as_ptr(&callee) as usize, given.clone())) {
                    let mut back = Back {
                        call: op,
                        given: given.clone(),
                        steps: out.len(),
                        places: placed.len(),
                        body: 0,
                        known: now.clone(),
                        kept: kept.changes.len(),
                    };
                    back.known.number = number;
                    let offset = free;
                    free += slots(&callee.steps).max(count);
                    // Its values are kept in its places first, a known one as its number: where the function keeps another value there, one read after cannot be put in.
                    // What is never read is left out when the steps are cleaned.
                    for (place, (from, value)) in (offset..).zip((first..).zip(&given)) {
                        match value {
                            Some(value) => {
                                out.extend([
                                    Op::Save,
                                    Op::AddConstant(*value),
                                    Op::Store(place),
                                    Op::Join(0),
                                ]);
                                kept.know(place, Some(*value));
                            }
                            None => {
                                out.extend([
                                    Op::Save,
                                    Op::Load(1, from),
                                    Op::Store(place),
                                    Op::Join(0),
                                ]);
                                kept.know(place, None);
                            }
                        }
                    }

                    out.push(Op::Save);
                    now.saved.push(number);
                    now.number = Some(0);
                    back.body = out.len();
                    // A function starts with the answer true, and gives it back if it decides none.
                    out.push(Op::Constant(true));
                    now.answer = Some(true);

                    let size = callee.steps.len();
                    frames.push(Frame {
                        function: Some(callee),
                        at: 0,
                        moved: Vec::with_capacity(size + 1),
                        waiting: HashMap::new(),
                        skips: Vec::new(),
                        offset,
                        back: Some(back),
                    });
                    changed = true;
                    continue;
                }

                out.push(op);
                now.answer = None;
            }
            Op::Index(first, count) => {
                match number.filter(|&position| (0..i64::from(count)).contains(&position)) {
                    Some(position) => {
                        if position != 0 {
                            out.push(Op::AddConstant(-position));
                        }

                        out.push(Op::Add(1, first + position as u32));
                        changed = true;
                    }
                    None => out.push(op),
                }
            }
            Op::Table(table) => {
                let value = number.and_then(|position| {
                    tables[table as usize]
                        .get(usize::try_from(position).ok()?)
                        .copied()
                });
                match value.zip(number).and_then(|(value, position)| {
                    value.checked_sub(position).map(|more| (value, more))
                }) {
                    Some((value, more)) => {
                        out.push(Op::AddConstant(more));
                        after_number = Some(value);
                        changed = true;
                    }
                    None => out.push(op),
                }
            }
        }

        now.number = after_number;
    }

    // What is left over is cleaned up even where nothing was known.
    clean(&mut out, &mut placed, 0, 0);
    (changed || out != code.steps).then_some((out, placed))
}
