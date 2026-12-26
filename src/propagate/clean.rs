use super::*;

// Leaves out, from `from` on, the values kept for nothing and the additions of nothing.
// A kept place below `read_after` may be read after the end; one at or above it is not.
// What is kept where is read is found from the end back: a skip only goes forward, so what the steps after need is known when a step is met.
pub(super) fn clean(
    out: &mut Vec<Op>,
    placed: &mut Vec<(usize, Span)>,
    from: usize,
    read_after: u32,
) {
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
pub(super) fn unread_stores(tail: &[Op], from: usize, read_after: u32) -> Vec<bool> {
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
