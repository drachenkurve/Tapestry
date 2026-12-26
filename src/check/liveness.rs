use super::*;

// For each stage, the variables that nothing reads from there on.
// Endings and asserts can look at any state, so what they read is forgotten in no stage where they read it.
// A variable every rule of a stage sets before it reads it is not needed when the play comes to that stage, whatever later stages read.
pub(super) fn forgotten_from(model: &Model) -> Vec<Bits> {
    let (count, stages) = (model.variables.len(), model.stages.len());
    let mut sets = ReadSets::default();
    let judged: Vec<&Code> = judging(model).collect();
    let mut live: Vec<Bits> = (0..stages)
        .map(|stage| {
            let mut read = Bits::new(count);
            for &code in &judged {
                mark(
                    model,
                    &mut sets,
                    std::iter::once(&*in_stage(code, stage)),
                    &mut read,
                );
            }

            read
        })
        .collect();
    let mut killed = vec![Bits::new(count); stages];
    let mut before = vec![Vec::new(); stages];
    for (at, stage) in model.stages.iter().enumerate() {
        // What every rule of the stage sets on every way through it, sorted.
        let mut set_by_all: Option<Vec<usize>> = None;
        for &rule in stage.rules.iter().chain(&stage.fallback) {
            let rule = &model.rules[rule];
            let set = mark_before_written(model, &mut sets, rule, &mut live[at]);
            set_by_all = Some(match set_by_all {
                None => set,
                Some(all) => all
                    .into_iter()
                    .filter(|v| set.binary_search(v).is_ok())
                    .collect(),
            });
            if let Some((counter, _)) = rule.limit {
                live[at].insert(counter);
            }

            moves_to(rule, at)
                .into_iter()
                .for_each(|later| before[later].push(at));
        }

        set_by_all
            .unwrap_or_default()
            .into_iter()
            .for_each(|v| killed[at].insert(v));
    }

    // What a later stage needs is needed here too, but for what every rule here sets first.
    // Each stage is looked at again when what a stage after it needs grows, which happens at most once for each variable.
    before.iter_mut().for_each(|before| {
        before.sort_unstable();
        before.dedup();
    });
    let mut queued = vec![true; stages];
    let mut queue: VecDeque<usize> = (0..stages).collect();
    while let Some(later) = queue.pop_front() {
        queued[later] = false;
        for &stage in &before[later] {
            let (here, there) = if stage < later {
                let (low, high) = live.split_at_mut(later);
                (&mut low[stage], &high[0])
            } else {
                let (low, high) = live.split_at_mut(stage);
                (&mut high[0], &low[later])
            };
            if here.join_except(there, &killed[stage]) && !queued[stage] {
                queued[stage] = true;
                queue.push_back(stage);
            }
        }
    }

    live.into_iter().map(|read| read.others(count)).collect()
}

// A code as it is in one stage: a test of the stage is settled, and what only another stage reads drops out.
// One that can fail stays whole, as dropping steps could drop a fault.
pub(super) fn in_stage(code: &Code, stage: usize) -> std::borrow::Cow<'_, Code> {
    if code.places.is_some() || !code.steps.iter().any(|op| matches!(op, Op::Stage(..))) {
        return std::borrow::Cow::Borrowed(code);
    }

    let steps = code
        .steps
        .iter()
        .map(|&op| {
            if let Op::Stage(at, equal) = op {
                Op::Constant((at as usize == stage) == equal)
            } else {
                op
            }
        })
        .collect();
    std::borrow::Cow::Owned(Code {
        steps: simplified(steps),
        places: None,
        calls: code.calls.clone(),
        tables: code.tables.clone(),
    })
}

// The stages a rule can leave its own for: on each way through its changes, the last `stage =`, not one a later one replaces.
pub(super) fn moves_to(rule: &Rule, own: usize) -> Vec<usize> {
    // For each place in the changes, the stages the play can be in on the ways there; None where no way leads yet.
    let mut stage_at: Vec<Option<Vec<usize>>> = vec![None; rule.changes.len() + 1];
    stage_at[0] = Some(vec![own]);
    for (at, change) in rule.changes.iter().enumerate() {
        let Some(mut here) = stage_at[at].take() else {
            continue;
        };

        if let Change::Move(stage) = change {
            here = vec![*stage];
        }

        for to in following(change, at).into_iter().flatten() {
            stage_at[to] = Some(match stage_at[to].take() {
                None => here.clone(),
                Some(mut there) => {
                    there.extend(&here);
                    there.sort_unstable();
                    there.dedup();
                    there
                }
            });
        }
    }

    stage_at[rule.changes.len()]
        .take()
        .unwrap_or_default()
        .into_iter()
        .filter(|&stage| stage != own)
        .collect()
}

// The places a change can go on at: the next one, or where a skip or a condition leads.
pub(super) fn following(change: &Change, at: usize) -> [Option<usize>; 2] {
    match change {
        Change::Unless(_, to) => [Some(at + 1), Some(*to)],
        Change::Skip(to) => [Some(*to), None],
        _ => [Some(at + 1), None],
    }
}

// Marks every variable the codes look at; the places after the variables are local consts.
pub(super) fn mark<'a>(
    model: &Model,
    sets: &mut ReadSets,
    codes: impl Iterator<Item = &'a Code>,
    read: &mut Bits,
) {
    codes
        .flat_map(|code| sets.of(code))
        .filter(|&variable| variable < model.variables.len())
        .for_each(|variable| read.insert(variable));
}

// Marks what a rule reads before it sets it on some way through its changes, so the value it had before the rule matters.
// A variable the rule sets first on every way needs no value kept for it; `+=` and the like keep needing the old one.
// The search needs what a rule prints only if working it out can fail.
// Gives what it sets on every way through, sorted.
pub(super) fn mark_before_written(
    model: &Model,
    sets: &mut ReadSets,
    rule: &Rule,
    read: &mut Bits,
) -> Vec<usize> {
    let count = model.variables.len();
    mark(model, sets, std::iter::once(&rule.condition), read);
    // For each place in the changes, the variables set on every way there, sorted; None where no way leads yet.
    // The ways only lead forward, so one pass sees every way into a place before the place.
    let mut set: Vec<Option<Vec<usize>>> = vec![None; rule.changes.len() + 1];
    set[0] = Some(Vec::new());
    for (at, change) in rule.changes.iter().enumerate() {
        let Some(mut here) = set[at].take() else {
            continue;
        };

        let mut reads: Vec<usize> = change_codes(change)
            .filter(|(code, printed)| !printed || code.places.is_some())
            .flat_map(|(code, _)| sets.of(code))
            .filter(|&v| v < count)
            .collect();
        // Whether the result stays in range depends on the old value, unless it is clamped.
        // Only of a sum does that make the old value matter no more: the rest can also fail at 0.
        if let Change::Update {
            variable,
            arithmetic,
            ..
        } = change
            && (*arithmetic != Arithmetic::Add || !model.variables[*variable].clamp)
        {
            reads.push(*variable);
        }

        reads
            .into_iter()
            .filter(|v| here.binary_search(v).is_err())
            .for_each(|v| read.insert(v));
        if let Change::Set { variable, .. } = change
            && let Err(place) = here.binary_search(variable)
        {
            here.insert(place, *variable);
        }

        for to in following(change, at).into_iter().flatten() {
            set[to] = Some(match set[to].take() {
                None => here.clone(),
                Some(there) => there
                    .into_iter()
                    .filter(|v| here.binary_search(v).is_ok())
                    .collect(),
            });
        }
    }

    set[rule.changes.len()].take().unwrap_or_default()
}

// The condition of a rule, and every number and condition in its effects.
// The search needs what a rule prints only if working it out can fail.
pub(super) fn rule_codes(rule: &Rule, prints: bool) -> impl Iterator<Item = &Code> {
    std::iter::once(&rule.condition).chain(
        rule.changes
            .iter()
            .flat_map(change_codes)
            .filter(move |(code, printed)| prints || !printed || code.places.is_some())
            .map(|(code, _)| code),
    )
}

// Each number and condition in an effect, and whether it is only printed.
pub(super) fn change_codes(change: &Change) -> impl Iterator<Item = (&Code, bool)> {
    let (code, parts): (Option<&Code>, &[Part]) = match change {
        Change::Update { amount: code, .. }
        | Change::Set { value: code, .. }
        | Change::Unless(code, _)
        | Change::Keep(_, code) => (Some(code), &[]),
        Change::Print(parts) => (None, parts),
        Change::Move(_) | Change::Skip(_) => (None, &[]),
    };
    let printed = parts.iter().filter_map(|part| {
        if let Part::Value(code, _) = part {
            Some((code, true))
        } else {
            None
        }
    });
    code.map(|code| (code, false)).into_iter().chain(printed)
}

// The conditions of endings and asserts, and what endings print.
pub(super) fn judging(model: &Model) -> impl Iterator<Item = &Code> {
    let reports = model
        .endings
        .iter()
        .flat_map(|e| &e.report)
        .flat_map(change_codes)
        .map(|(code, _)| code);
    let picks = model.picks.iter().map(|pick| &pick.code);
    model
        .endings
        .iter()
        .map(|e| &e.condition)
        .chain(&model.invariably)
        .chain(&model.possibly)
        .chain(&model.nested)
        .chain(picks)
        .chain(reports)
}

// Variables that nothing reads: no condition, effect amount, ending, assert or `print` looks at them.
pub(super) fn unread(model: &Model) -> Vec<Diagnostic> {
    let mut read = Bits::new(model.variables.len());
    mark(
        model,
        &mut ReadSets::default(),
        model
            .rules
            .iter()
            .flat_map(|rule| rule_codes(rule, true))
            .chain(judging(model)),
        &mut read,
    );

    // An indexed declaration counts as read if any of its instances is.
    let mut read_declarations = HashSet::new();
    read.iter().for_each(|variable| {
        read_declarations.insert(model.variables[variable].declaration.start);
    });

    let mut reported = HashSet::new();
    let mut out = Vec::new();
    for variable in model.variables.iter().filter(|v| !v.hidden) {
        let span = variable.declaration.clone();
        if read_declarations.contains(&span.start) || !reported.insert(span.start) {
            continue;
        }

        // The example condition holds once the first instance leaves its start value, so it type checks for every kind.
        let (name, instance) = (
            variable.name.split('[').next().unwrap_or(&variable.name),
            &variable.name,
        );
        let changed = match variable.kind {
            ValueKind::Bool if variable.initial == 1 => format!("!{instance}"),
            ValueKind::Bool => instance.clone(),
            _ => format!(
                "{instance} != {}",
                model.format(variable.kind, variable.initial)
            ),
        };

        out.push(Diagnostic::warning(format!("`{name}` is never read"), span, "no condition, ending or assert reads it")
            .note(format!("read it in an `assert`, for example `assert {name}_can_change possibly({changed})`, or remove it")));
    }

    out
}
