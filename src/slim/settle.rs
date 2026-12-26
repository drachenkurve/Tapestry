use super::*;

pub(super) fn settle_rule(rule: &mut Rule, fixed: &[Option<i64>]) {
    settle_condition(&mut rule.condition, fixed);
    if rule.condition.steps == NEVER {
        rule.changes.clear();
        rule.limit = None;
        return;
    }

    for change in &mut rule.changes {
        match change {
            Change::Unless(condition, _) => settle_condition(condition, fixed),
            Change::Update { amount: code, .. }
            | Change::Set { value: code, .. }
            | Change::Keep(_, code) => settle(code, fixed),
            Change::Print(_) | Change::Move(_) | Change::Skip(_) => {}
        }
    }

    if rule.changes.iter().any(|change| matches!(change, Change::Unless(condition, _) if condition.steps == NEVER || condition.steps == ALWAYS)) {
        drop_untaken(&mut rule.changes);
    }
}

// Leaves out the blocks that are never taken, and the conditions of those that always are.
pub(super) fn drop_untaken(changes: &mut Vec<Change>) {
    let mut reached = vec![false; changes.len() + 1];
    reached[0] = true;
    let mut places = Vec::with_capacity(changes.len() + 1);
    let mut kept = Vec::new();
    for (at, change) in changes.drain(..).enumerate() {
        places.push(kept.len());
        if !reached[at] {
            continue;
        }

        match &change {
            Change::Unless(condition, to) if condition.steps == NEVER => {
                reached[*to] = true;
                continue;
            }
            Change::Unless(condition, _) if condition.steps == ALWAYS => {
                reached[at + 1] = true;
                continue;
            }
            Change::Skip(to) => reached[*to] = true,
            Change::Unless(_, to) => {
                reached[*to] = true;
                reached[at + 1] = true;
            }
            _ => reached[at + 1] = true,
        }

        kept.push(change);
    }

    places.push(kept.len());
    for change in &mut kept {
        if let Change::Unless(_, to) | Change::Skip(to) = change {
            *to = places[*to];
        }
    }

    *changes = kept;
}

pub(super) fn settle_condition(code: &mut Code, fixed: &[Option<i64>]) {
    settle(code, fixed);
    if code.places.is_some() {
        return;
    }

    let looks = code.steps.iter().any(Op::looks);
    let always = if looks {
        answers(&code.steps)[code.steps.len()].flatten()
    } else {
        code.holds(&[]).ok()
    };
    if let Some(on) = always {
        code.steps = vec![Op::Constant(on)];
    }
}

// Puts in the values of the fixed variables and drops the steps that decide nothing; one that can fail stays as it is.
pub(super) fn settle(code: &mut Code, fixed: &[Option<i64>]) {
    if code.places.is_some() {
        return;
    }

    let value = |variable: u32| fixed.get(variable as usize).copied().flatten();
    for op in &mut code.steps {
        *op = match *op {
            Op::Add(times, variable) => {
                value(variable).map_or(*op, |value| Op::AddConstant(times * value))
            }
            Op::TestVariable(variable, operator, n) => {
                value(variable).map_or(*op, |value| Op::Constant(operator.evaluate(value, n)))
            }
            op => op,
        };
    }

    code.steps = simplified(std::mem::take(&mut code.steps));
}

// What is known of the answer: nothing if no step gets there, else the answer if it is always the same.
pub(super) type Known = Option<Option<bool>>;

pub(super) fn either(one: Known, other: Known) -> Known {
    match (one, other) {
        (None, known) | (known, None) => known,
        (Some(a), Some(b)) => Some(if a == b { a } else { None }),
    }
}

// What is known of the answer before each step, and after the last one.
pub fn answers(steps: &[Op]) -> Vec<Known> {
    let mut known: Vec<Known> = vec![None; steps.len() + 1];
    known[0] = Some(Some(true));
    for (at, op) in steps.iter().enumerate() {
        let Some(answer) = known[at] else {
            continue;
        };

        let after = match *op {
            Op::Constant(on) => Some(Some(on)),
            Op::Flip => Some(answer.map(|on| !on)),
            Op::Test(..) | Op::TestVariable(..) | Op::Claim(_) | Op::Stage(..) | Op::Call(..) => {
                Some(None)
            }
            Op::SkipIf(when, to) => {
                if answer != Some(!when) {
                    known[to as usize] = either(known[to as usize], Some(Some(when)));
                }

                (answer != Some(when)).then_some(Some(!when))
            }
            _ => Some(answer),
        };
        known[at + 1] = either(known[at + 1], after);
    }

    known
}

// The same steps without the ones that decide nothing, for steps that cannot fail.
pub fn simplified(mut steps: Vec<Op>) -> Vec<Op> {
    // Where the play of the steps really goes on after it gets to each with the answer false or true: a skip leads to the next.
    let mut goes_on: Vec<[u32; 2]> = vec![[steps.len() as u32; 2]; steps.len() + 1];
    for at in (0..steps.len()).rev() {
        goes_on[at] = [at as u32; 2];
        if let Op::SkipIf(when, to) = &mut steps[at] {
            *to = goes_on[*to as usize][usize::from(*when)];
            goes_on[at][usize::from(*when)] = *to;
            goes_on[at][usize::from(!*when)] = goes_on[at + 1][usize::from(!*when)];
        }
    }

    let known = answers(&steps);
    let mut kept: Vec<Option<Op>> = vec![None; steps.len()];
    // Whether a later step looks at the answer, and the first step after this one that is kept.
    let (mut wanted, mut next) = (true, steps.len());
    for (at, op) in steps.iter().enumerate().rev() {
        let Some(answer) = known[at] else {
            continue;
        };

        let op = match (*op, answer) {
            (Op::Flip, Some(on)) => Op::Constant(!on),
            (op, _) => op,
        };
        let keep = match op {
            Op::Constant(on) => wanted && answer != Some(on),
            Op::TestVariable(..) | Op::Claim(_) | Op::Stage(..) | Op::Flip => wanted,
            Op::SkipIf(when, to) => answer != Some(!when) && to as usize > next,
            _ => true,
        };
        if !keep {
            continue;
        }

        match op {
            Op::Constant(_)
            | Op::Test(..)
            | Op::TestVariable(..)
            | Op::Claim(_)
            | Op::Stage(..) => wanted = false,
            Op::SkipIf(..) | Op::Count(_) => wanted = true,
            _ => {}
        }

        kept[at] = Some(op);
        next = at;
    }

    let mut places = Vec::with_capacity(steps.len() + 1);
    let mut place = 0;
    for op in &kept {
        places.push(place);
        place += u32::from(op.is_some());
    }

    places.push(place);
    let moved = |op| {
        if let Op::SkipIf(when, to) = op {
            Op::SkipIf(when, places[to as usize])
        } else {
            op
        }
    };
    kept.into_iter().flatten().map(moved).collect()
}
