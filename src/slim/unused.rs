use super::*;

// Leaves out the variables that nothing writes or reads any more, and numbers the others again.
pub(super) fn drop_unused(model: &mut Model, writes: &[usize]) {
    let count = writes.len();
    let mut used: Vec<bool> = writes.iter().map(|&writes| writes > 0).collect();
    let mut sets = ReadSets::default();
    codes(model)
        .into_iter()
        .flat_map(|code| sets.of(code))
        .filter(|&v| v < count)
        .for_each(|v| used[v] = true);
    for (v, used) in used.iter_mut().enumerate() {
        *used |= model
            .checkpoints
            .iter()
            .any(|checkpoint| checkpoint.state[v + 1] != model.variables[v].initial);
    }

    let mut numbers = Vec::with_capacity(count);
    let mut kept = 0;
    for &used in &used {
        numbers.push(kept);
        kept += usize::from(used);
    }

    // The places after the variables, of the values of blocks and of the claims, move down with them.
    let number = |place: usize| {
        if place < count {
            numbers[place]
        } else {
            place - count + kept
        }
    };
    let renumber = |steps: &mut Vec<Op>| {
        for op in steps {
            // A block read by a position is used whole, so it stays in one piece.
            if let Op::Add(_, variable)
            | Op::TestVariable(variable, ..)
            | Op::Claim(variable)
            | Op::Index(variable, _) = op
            {
                *variable = number(*variable as usize) as u32;
            }
        }
    };
    let mut codes = codes(model);
    codes.iter_mut().for_each(|code| renumber(&mut code.steps));
    renumber_calls(&mut codes, renumber);

    for change in model
        .rules
        .iter_mut()
        .flat_map(|rule| &mut rule.changes)
        .chain(
            model
                .endings
                .iter_mut()
                .flat_map(|ending| &mut ending.report),
        )
    {
        if let Change::Update { variable, .. }
        | Change::Set { variable, .. }
        | Change::Keep(variable, _) = change
        {
            *variable = number(*variable);
        }
    }

    for (counter, _) in model
        .rules
        .iter_mut()
        .filter_map(|rule| rule.limit.as_mut())
    {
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
pub(super) fn renumber_calls(codes: &mut [&mut Code], renumber: impl Fn(&mut Vec<Op>)) {
    let mut order: Vec<Arc<Code>> = Vec::new();
    let mut seen = HashSet::new();
    let mut left: Vec<(Arc<Code>, bool)> = codes
        .iter()
        .flat_map(|code| code.calls.iter().cloned())
        .map(|callee| (callee, false))
        .collect();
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
        copy.calls = copy
            .calls
            .iter()
            .map(|callee| renumbered[&Arc::as_ptr(callee)].clone())
            .collect();
        renumbered.insert(Arc::as_ptr(&code), Arc::new(copy));
    }

    for code in codes {
        code.calls = code
            .calls
            .iter()
            .map(|callee| renumbered[&Arc::as_ptr(callee)].clone())
            .collect();
    }
}

// Every code of the model that looks at variables.
pub(super) fn codes(model: &mut Model) -> Vec<&mut Code> {
    let picks = model.picks.iter_mut().map(|pick| &mut pick.code);
    let mut out: Vec<&mut Code> = model
        .invariably
        .iter_mut()
        .chain(&mut model.possibly)
        .chain(&mut model.nested)
        .chain(picks)
        .collect();
    for rule in &mut model.rules {
        out.push(&mut rule.condition);
        rule.changes
            .iter_mut()
            .for_each(|change| change_codes(change, &mut out));
    }

    for ending in &mut model.endings {
        out.push(&mut ending.condition);
        out.extend(ending.parts.iter_mut().map(|(_, part)| part));
        ending
            .report
            .iter_mut()
            .for_each(|change| change_codes(change, &mut out));
    }

    out
}

pub(super) fn change_codes<'a>(change: &'a mut Change, out: &mut Vec<&'a mut Code>) {
    match change {
        Change::Unless(code, _)
        | Change::Update { amount: code, .. }
        | Change::Set { value: code, .. }
        | Change::Keep(_, code) => out.push(code),
        Change::Print(parts) => out.extend(parts.iter_mut().filter_map(|part| {
            if let Part::Value(code, _) = part {
                Some(code)
            } else {
                None
            }
        })),
        Change::Move(_) | Change::Skip(_) => {}
    }
}

// The codes of a rule that are settled; what it prints is left as it is.
pub(super) fn written(rule: &Rule) -> impl Iterator<Item = usize> {
    rule.changes.iter().filter_map(|change| {
        if let Change::Update { variable, .. } | Change::Set { variable, .. } = change {
            Some(*variable)
        } else {
            None
        }
    })
}
