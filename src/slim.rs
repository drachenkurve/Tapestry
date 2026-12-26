use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap, HashSet};
use std::sync::Arc;

use crate::model::{Change, Code, Model, Op, Part, ReadSets, Rule};

const NEVER: [Op; 1] = [Op::Constant(false)];
const ALWAYS: [Op; 1] = [Op::Constant(true)];

// The same story for the search, without what is settled before it starts: conditions that never change, rules that never apply
// and variables that keep their start value. Rules, stages, endings, asserts and checkpoints keep their numbers.
pub fn slim(model: &Model) -> Model {
    let mut model = model.clone();
    let count = model.variables.len();
    let mut writes = vec![0usize; count];
    let mut readers = vec![Vec::new(); count];
    let mut sets = ReadSets::default();
    for (index, rule) in model.rules.iter().enumerate() {
        written(rule).for_each(|variable| writes[variable] += 1);
        let mut read: Vec<usize> = rule_codes(rule).flat_map(|code| sets.of(code)).filter(|&variable| variable < count).collect();
        read.sort_unstable();
        read.dedup();
        read.into_iter().for_each(|variable| readers[variable].push(index));
    }

    let starts_fixed: Vec<bool> =
        model.variables.iter().enumerate().map(|(v, variable)| model.checkpoints.iter().all(|checkpoint| checkpoint.state[v + 1] == variable.initial)).collect();
    let mut fixed: Vec<Option<i64>> = (0..count).map(|v| (writes[v] == 0 && starts_fixed[v]).then_some(model.variables[v].initial)).collect();
    // A rule that never applies writes nothing, which can fix more variables, which can settle more rules.
    // Rules wait by their size, smallest first: a large rule that reads many variables settled one after another is settled once after them, not again for each.
    let size = |rule: &Rule| rule_codes(rule).map(|code| code.steps.len()).sum::<usize>();
    let mut waiting: BinaryHeap<Reverse<(usize, usize)>> = model.rules.iter().enumerate().map(|(index, rule)| Reverse((size(rule), index))).collect();
    let mut queued = vec![true; model.rules.len()];
    while let Some(Reverse((_, index))) = waiting.pop() {
        queued[index] = false;
        let rule = &mut model.rules[index];
        let before: Vec<usize> = written(rule).collect();
        settle_rule(rule, &fixed);
        written(rule).for_each(|variable| writes[variable] += 1);
        for variable in before {
            writes[variable] -= 1;
            if writes[variable] > 0 || !starts_fixed[variable] || fixed[variable].is_some() {
                continue;
            }

            fixed[variable] = Some(model.variables[variable].initial);
            for reader in std::mem::take(&mut readers[variable]) {
                if !queued[reader] {
                    queued[reader] = true;
                    waiting.push(Reverse((size(&model.rules[reader]), reader)));
                }
            }
        }
    }

    model.invariably.iter_mut().chain(&mut model.possibly).chain(&mut model.nested).for_each(|condition| settle_condition(condition, &fixed));
    let rules = &model.rules;
    for stage in &mut model.stages {
        for list in [&mut stage.rules, &mut stage.fallback] {
            list.retain(|&rule| rules[rule].condition.steps != NEVER);
        }
    }

    drop_unused(&mut model, &writes);
    model
}

// Leaves out the variables that nothing writes or reads any more, and numbers the others again.
fn drop_unused(model: &mut Model, writes: &[usize]) {
    let count = writes.len();
    let mut used: Vec<bool> = writes.iter().map(|&writes| writes > 0).collect();
    let mut sets = ReadSets::default();
    codes(model).into_iter().flat_map(|code| sets.of(code)).filter(|&v| v < count).for_each(|v| used[v] = true);
    for (v, used) in used.iter_mut().enumerate() {
        *used |= model.checkpoints.iter().any(|checkpoint| checkpoint.state[v + 1] != model.variables[v].initial);
    }

    let mut numbers = Vec::with_capacity(count);
    let mut kept = 0;
    for &used in &used {
        numbers.push(kept);
        kept += usize::from(used);
    }

    // The places after the variables, of the values of blocks and of the claims, move down with them.
    let number = |place: usize| if place < count { numbers[place] } else { place - count + kept };
    let renumber = |steps: &mut Vec<Op>| {
        for op in steps {
            // A block read by a position is used whole, so it stays in one piece.
            if let Op::Add(_, variable) | Op::TestVariable(variable, ..) | Op::Claim(variable) | Op::Index(variable, _) = op {
                *variable = number(*variable as usize) as u32;
            }
        }
    };
    let mut codes = codes(model);
    codes.iter_mut().for_each(|code| renumber(&mut code.steps));
    renumber_calls(&mut codes, renumber);

    for change in model.rules.iter_mut().flat_map(|rule| &mut rule.changes).chain(model.endings.iter_mut().flat_map(|ending| &mut ending.report)) {
        if let Change::Update { variable, .. } | Change::Set { variable, .. } | Change::Keep(variable, _) = change {
            *variable = number(*variable);
        }
    }

    for (counter, _) in model.rules.iter_mut().filter_map(|rule| rule.limit.as_mut()) {
        *counter = number(*counter);
    }

    for checkpoint in &mut model.checkpoints {
        let mut place = 0;
        checkpoint.state.retain(|_| {
            place += 1;
            place == 1 || used[place - 2]
        });
    }

    let mut left = used.iter();
    model.variables.retain(|_| left.next() == Some(&true));
}

// The functions the codes call, each numbered again once, the ones it calls first, and shared again by every code that calls it.
// They are found from a list, not by calls, so a long chain of calls takes no more stack.
fn renumber_calls(codes: &mut [&mut Code], renumber: impl Fn(&mut Vec<Op>)) {
    let mut order: Vec<Arc<Code>> = Vec::new();
    let mut seen = HashSet::new();
    let mut left: Vec<(Arc<Code>, bool)> = codes.iter().flat_map(|code| code.calls.iter().cloned()).map(|callee| (callee, false)).collect();
    while let Some((code, callees_first)) = left.pop() {
        if callees_first {
            order.push(code);
            continue;
        }

        if seen.insert(Arc::as_ptr(&code)) {
            left.push((code.clone(), true));
            left.extend(code.calls.iter().cloned().map(|callee| (callee, false)));
        }
    }

    let mut renumbered: HashMap<*const Code, Arc<Code>> = HashMap::new();
    for code in order {
        let mut copy = (*code).clone();
        renumber(&mut copy.steps);
        copy.calls = copy.calls.iter().map(|callee| renumbered[&Arc::as_ptr(callee)].clone()).collect();
        renumbered.insert(Arc::as_ptr(&code), Arc::new(copy));
    }

    for code in codes {
        code.calls = code.calls.iter().map(|callee| renumbered[&Arc::as_ptr(callee)].clone()).collect();
    }
}

// Every code of the model that looks at variables.
fn codes(model: &mut Model) -> Vec<&mut Code> {
    let picks = model.picks.iter_mut().map(|pick| &mut pick.code);
    let mut out: Vec<&mut Code> = model.invariably.iter_mut().chain(&mut model.possibly).chain(&mut model.nested).chain(picks).collect();
    for rule in &mut model.rules {
        out.push(&mut rule.condition);
        rule.changes.iter_mut().for_each(|change| change_codes(change, &mut out));
    }

    for ending in &mut model.endings {
        out.push(&mut ending.condition);
        out.extend(ending.parts.iter_mut().map(|(_, part)| part));
        ending.report.iter_mut().for_each(|change| change_codes(change, &mut out));
    }

    out
}

fn change_codes<'a>(change: &'a mut Change, out: &mut Vec<&'a mut Code>) {
    match change {
        Change::Unless(code, _) | Change::Update { amount: code, .. } | Change::Set { value: code, .. } | Change::Keep(_, code) => out.push(code),
        Change::Print(parts) => out.extend(parts.iter_mut().filter_map(|part| if let Part::Value(code, _) = part { Some(code) } else { None })),
        Change::Move(_) | Change::Skip(_) => {}
    }
}

// The codes of a rule that are settled; what it prints is left as it is.
fn rule_codes(rule: &Rule) -> impl Iterator<Item = &Code> {
    std::iter::once(&rule.condition).chain(rule.changes.iter().filter_map(settled_code))
}

fn settled_code(change: &Change) -> Option<&Code> {
    match change {
        Change::Unless(code, _) | Change::Update { amount: code, .. } | Change::Set { value: code, .. } | Change::Keep(_, code) => Some(code),
        Change::Print(_) | Change::Move(_) | Change::Skip(_) => None,
    }
}

fn written(rule: &Rule) -> impl Iterator<Item = usize> {
    rule.changes.iter().filter_map(|change| if let Change::Update { variable, .. } | Change::Set { variable, .. } = change { Some(*variable) } else { None })
}

fn settle_rule(rule: &mut Rule, fixed: &[Option<i64>]) {
    settle_condition(&mut rule.condition, fixed);
    if rule.condition.steps == NEVER {
        rule.changes.clear();
        rule.limit = None;
        return;
    }

    for change in &mut rule.changes {
        match change {
            Change::Unless(condition, _) => settle_condition(condition, fixed),
            Change::Update { amount: code, .. } | Change::Set { value: code, .. } | Change::Keep(_, code) => settle(code, fixed),
            Change::Print(_) | Change::Move(_) | Change::Skip(_) => {}
        }
    }

    if rule.changes.iter().any(|change| matches!(change, Change::Unless(condition, _) if condition.steps == NEVER || condition.steps == ALWAYS)) {
        drop_untaken(&mut rule.changes);
    }
}

// Leaves out the blocks that are never taken, and the conditions of those that always are.
fn drop_untaken(changes: &mut Vec<Change>) {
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

fn settle_condition(code: &mut Code, fixed: &[Option<i64>]) {
    settle(code, fixed);
    if code.places.is_some() {
        return;
    }

    let looks = code.steps.iter().any(Op::looks);
    let always = if looks { answers(&code.steps)[code.steps.len()].flatten() } else { code.holds(&[]).ok() };
    if let Some(on) = always {
        code.steps = vec![Op::Constant(on)];
    }
}

// Puts in the values of the fixed variables and drops the steps that decide nothing; one that can fail stays as it is.
fn settle(code: &mut Code, fixed: &[Option<i64>]) {
    if code.places.is_some() {
        return;
    }

    let value = |variable: u32| fixed.get(variable as usize).copied().flatten();
    for op in &mut code.steps {
        *op = match *op {
            Op::Add(times, variable) => value(variable).map_or(*op, |value| Op::AddConstant(times * value)),
            Op::TestVariable(variable, operator, n) => value(variable).map_or(*op, |value| Op::Constant(operator.evaluate(value, n))),
            op => op,
        };
    }

    code.steps = simplified(std::mem::take(&mut code.steps));
}

// What is known of the answer: nothing if no step gets there, else the answer if it is always the same.
type Known = Option<Option<bool>>;

fn either(one: Known, other: Known) -> Known {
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
            Op::Test(..) | Op::TestVariable(..) | Op::Claim(_) | Op::Stage(..) | Op::Call(..) => Some(None),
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
            Op::Constant(_) | Op::Test(..) | Op::TestVariable(..) | Op::Claim(_) | Op::Stage(..) => wanted = false,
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
    let moved = |op| if let Op::SkipIf(when, to) = op { Op::SkipIf(when, places[to as usize]) } else { op };
    kept.into_iter().flatten().map(moved).collect()
}
