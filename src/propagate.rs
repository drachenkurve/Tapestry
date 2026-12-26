use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;

use crate::model::{Code, Links, Op, Places, bound, combine, run};
use crate::syntax::Span;

mod fold;

pub use fold::*;

// The steps that have a place of their own, each with where it is written.
pub type Placed = Vec<(usize, Span)>;

// What is known where steps are worked out: the running number, the answer and the numbers put aside.
// A skip copies it, so the numbers put aside are shared until one way changes them; the kept values are told apart by a `Mark`.
#[derive(Clone)]
struct Known {
    number: Option<i64>,
    answer: Option<bool>,
    saved: Saved,
}

impl Known {
    // What two ways into one step both know; None if they put aside different counts, which written steps never do.
    fn meet(mut self, other: &Known) -> Option<Known> {
        if self.number != other.number {
            self.number = None;
        }

        if self.answer != other.answer {
            self.answer = None;
        }

        self.saved = self.saved.meet(&other.saved)?;
        Some(self)
    }
}

// The kept values known on the way being worked out, with every change to them in order.
// A way that left before is told by how many changes there were then, so a skip copies nothing and a meeting looks only at what changed since.
#[derive(Default)]
struct Kept {
    values: HashMap<u32, i64>,
    // Each change: the place and what it held before.
    changes: Vec<(u32, Option<i64>)>,
    // Where the changes of each place are, in order.
    changed_at: HashMap<u32, Vec<usize>>,
}

// The kept values of a way that left: those known after the first `at` changes, less the places in `unknown`.
#[derive(Default)]
struct Mark {
    at: usize,
    unknown: HashSet<u32>,
}

impl Kept {
    fn get(&self, place: u32) -> Option<i64> {
        self.values.get(&place).copied()
    }

    // What a kept place holds from now on, known or not.
    fn know(&mut self, place: u32, value: Option<i64>) {
        let before = self.get(place);
        if before == value {
            return;
        }

        self.changed_at
            .entry(place)
            .or_default()
            .push(self.changes.len());
        self.changes.push((place, before));
        match value {
            Some(value) => self.values.insert(place, value),
            None => self.values.remove(&place),
        };
    }

    fn mark(&self) -> Mark {
        Mark {
            at: self.changes.len(),
            unknown: HashSet::new(),
        }
    }

    // What a place held after the first `at` changes.
    fn held(&self, place: u32, at: usize) -> Option<i64> {
        let changed = self
            .changed_at
            .get(&place)
            .and_then(|changed| changed.get(changed.partition_point(|&change| change < at)));
        match changed {
            Some(&change) => self.changes[change].1,
            None => self.get(place),
        }
    }

    // The places that held other values after the first `from` changes than after the first `to`.
    fn differ(&self, from: usize, to: usize) -> Vec<u32> {
        self.changes[from..to]
            .iter()
            .map(|&(place, _)| place)
            .filter(|&place| self.held(place, from) != self.held(place, to))
            .collect()
    }

    // The way being worked out meets a way that left: what they hold differently is unknown from here on.
    fn meet(&mut self, mark: &Mark) {
        for place in self.differ(mark.at, self.changes.len()) {
            self.know(place, None);
        }

        for &place in &mark.unknown {
            self.know(place, None);
        }
    }

    // The way being worked out goes on as a way that left.
    fn restore(&mut self, mark: &Mark) {
        let back: Vec<(u32, Option<i64>)> = self.changes[mark.at..]
            .iter()
            .map(|&(place, _)| (place, self.held(place, mark.at)))
            .collect();
        for (place, value) in back {
            self.know(place, value);
        }

        for &place in &mark.unknown {
            self.know(place, None);
        }
    }

    // What two ways that left both know, as the later one less what changed between them.
    // The places unknown go into the larger set, so many ways to one step cost as many as their changes.
    fn join(&self, first: Mark, second: Mark) -> Mark {
        let (earlier, later) = if first.at <= second.at {
            (first, second)
        } else {
            (second, first)
        };
        let (mut unknown, other) = if earlier.unknown.len() >= later.unknown.len() {
            (earlier.unknown, later.unknown)
        } else {
            (later.unknown, earlier.unknown)
        };
        unknown.extend(other);
        unknown.extend(self.differ(earlier.at, later.at));
        Mark {
            at: later.at,
            unknown,
        }
    }
}

// The numbers put aside, the last one first; the ones below are shared by every way that put the same ones aside.
#[derive(Clone, Default)]
struct Saved(Option<Rc<Put>>);

struct Put {
    value: Option<i64>,
    count: usize,
    below: Saved,
}

impl Saved {
    fn count(&self) -> usize {
        self.0.as_ref().map_or(0, |put| put.count)
    }

    fn push(&mut self, value: Option<i64>) {
        let count = self.count() + 1;
        let below = std::mem::take(self);
        *self = Saved(Some(Rc::new(Put {
            value,
            count,
            below,
        })));
    }

    fn pop(&mut self) -> Option<Option<i64>> {
        let put = self.0.take()?;
        let (value, below) = match Rc::try_unwrap(put) {
            Ok(mut put) => (put.value, std::mem::take(&mut put.below)),
            Err(shared) => (shared.value, shared.below.clone()),
        };
        *self = below;
        Some(value)
    }

    // What two ways both put aside: the same down to where they share it, and unknown where they differ above that.
    fn meet(&self, other: &Saved) -> Option<Saved> {
        if self.count() != other.count() {
            return None;
        }

        let (mut mine, mut theirs) = (self.clone(), other.clone());
        let mut above = Vec::new();
        while let (Some(a), Some(b)) = (&mine.0, &theirs.0) {
            if Rc::ptr_eq(a, b) {
                break;
            }

            above.push(if a.value == b.value { a.value } else { None });
            let (next_mine, next_theirs) = (a.below.clone(), b.below.clone());
            (mine, theirs) = (next_mine, next_theirs);
        }

        for value in above.into_iter().rev() {
            mine.push(value);
        }

        Some(mine)
    }
}

// A long row of numbers put aside is taken apart from a list, not by one drop inside another.
impl Drop for Saved {
    fn drop(&mut self) {
        let mut left = self.0.take();
        while let Some(put) = left {
            left = match Rc::try_unwrap(put) {
                Ok(mut put) => put.below.0.take(),
                Err(_) => None,
            };
        }
    }
}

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

// Leaves out, from `from` on, the values kept for nothing and the additions of nothing.
// A kept place below `read_after` may be read after the end; one at or above it is not.
// What is kept where is read is found from the end back: a skip only goes forward, so what the steps after need is known when a step is met.
fn clean(out: &mut Vec<Op>, placed: &mut Vec<(usize, Span)>, from: usize, read_after: u32) {
    let tail = &out[from..];
    let mut landing = vec![false; tail.len() + 1];
    for op in tail {
        if let Op::SkipIf(_, to) = op
            && let Some(to) = (*to as usize).checked_sub(from)
        {
            landing[to] = true;
        }
    }

    let unread = unread_stores(tail, from, read_after);

    // A value of nothing but constants kept for nobody goes, from its `Save` to its `Join(0)`, unless a skip lands inside.
    let mut gone = vec![false; tail.len()];
    for at in 0..tail.len() {
        if !unread[at] || tail.get(at + 1) != Some(&Op::Join(0)) {
            continue;
        }

        let mut start = at;
        while start > 0 && matches!(tail[start - 1], Op::AddConstant(_)) {
            start -= 1;
        }

        let fits = tail[start..at]
            .iter()
            .try_fold(0i64, |sum, op| {
                if let Op::AddConstant(n) = op {
                    sum.checked_add(*n)
                } else {
                    None
                }
            })
            .is_some();
        if !fits
            || start == 0
            || tail[start - 1] != Op::Save
            || (start..=at + 1).any(|inside| landing[inside])
        {
            continue;
        }

        gone[start - 1..=at + 1]
            .iter_mut()
            .for_each(|gone| *gone = true);
    }

    let mut kept: Vec<Op> = Vec::with_capacity(tail.len());
    let mut origins: Vec<usize> = Vec::with_capacity(tail.len());
    let mut moved = Vec::with_capacity(tail.len() + 1);
    // Whether a skip lands anywhere since the last step that stays: then the next one cannot be put together with it.
    let mut landed = false;
    for (at, &op) in tail.iter().enumerate() {
        moved.push(from + kept.len());
        landed |= landing[at];
        if gone[at] || op == Op::AddConstant(0) {
            continue;
        }

        if let (Op::AddConstant(more), Some(Op::AddConstant(n))) = (op, kept.last_mut())
            && !landed
            && let Some(sum) = n.checked_add(more)
        {
            *n = sum;
            continue;
        }

        // An answer that the next step turns over is the other answer; one that it decides again was for nothing.
        if let (Op::Flip, Some(Op::Constant(on))) = (op, kept.last_mut())
            && !landed
        {
            *on = !*on;
            continue;
        }

        if matches!(
            op,
            Op::Constant(_) | Op::Test(..) | Op::TestVariable(..) | Op::Claim(_) | Op::Stage(..)
        ) && matches!(kept.last(), Some(Op::Constant(_)))
            && !landed
        {
            // The steps that went since it were to be where the next one is, and that is one place earlier now.
            let end = from + kept.len();
            kept.pop();
            origins.pop();
            for place in moved.iter_mut().rev().take_while(|place| **place == end) {
                *place = end - 1;
            }
        }

        kept.push(op);
        origins.push(at);
        landed = false;
    }

    moved.push(from + kept.len());
    for op in &mut kept {
        if let Op::SkipIf(_, to) = op
            && let Some(inside) = (*to as usize).checked_sub(from)
        {
            *to = moved[inside] as u32;
        }
    }

    replace(placed, from, tail.len(), &origins);
    out.truncate(from);
    out.extend(kept);
    let unread = unread_stores(&out[from..], from, read_after);
    fold_numbers(out, placed, from, &unread);
    let skips = skips_to_next(&out[from..], from);
    drop_steps(out, placed, from, &skips);
}

// Which `Store`s keep a value that nothing reads, from `from` on; a kept place below `read_after` may be read after the end.
// Found from the end back: a skip only goes forward, so what the steps after need is known when a step is met.
fn unread_stores(tail: &[Op], from: usize, read_after: u32) -> Vec<bool> {
    let places = tail.iter().map(|op| match *op {
        Op::Load(_, place) | Op::Store(place) => place as usize + 1,
        Op::Call(_, first, count) => (first + count) as usize,
        _ => 0,
    });
    let words = places.max().unwrap_or(0).div_ceil(64);
    // How many skips still to be met go to each step: what is read where one lands is kept until the last of them takes it.
    let mut waiting = vec![0u32; tail.len() + 1];
    for op in tail {
        if let Op::SkipIf(_, to) = op
            && let Some(to) = (*to as usize).checked_sub(from)
        {
            waiting[to.min(tail.len())] += 1;
        }
    }

    // The kept places read before they are kept again, one bit for each, after each step and where a skip lands.
    let mut read = vec![0u64; words];
    let mut at_landing: HashMap<usize, Vec<u64>> = HashMap::new();
    let mut unread = vec![false; tail.len()];
    let bit = |place: u32| (place as usize / 64, 1u64 << (place % 64));
    for at in (0..tail.len()).rev() {
        match tail[at] {
            Op::Load(_, place) => {
                let (word, mask) = bit(place);
                read[word] |= mask;
            }
            Op::Call(_, first, count) => {
                for place in first..first + count {
                    let (word, mask) = bit(place);
                    read[word] |= mask;
                }
            }
            Op::Store(place) => {
                let (word, mask) = bit(place);
                unread[at] = place >= read_after && read[word] & mask == 0;
                read[word] &= !mask;
            }
            Op::SkipIf(_, to) => {
                if let Some(to) = (to as usize).checked_sub(from) {
                    if let Some(there) = at_landing.get(&to) {
                        read.iter_mut()
                            .zip(there)
                            .for_each(|(mine, theirs)| *mine |= theirs);
                    }

                    if let Some(left) = waiting.get_mut(to) {
                        *left -= 1;
                        if *left == 0 {
                            at_landing.remove(&to);
                        }
                    }
                }
            }
            _ => {}
        }

        if waiting[at] > 0 {
            at_landing.insert(at, read.clone());
        }
    }

    unread
}
