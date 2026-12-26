use super::*;

// The shortest way from a state through states that do not get to a target, to one where the play ends.
// Without one, every such state has a next one like it, so the way goes on until it comes back to a state on it; the flag says which.
pub(super) fn missed_way(edges: &Edges, inevitable: &[bool], from: usize) -> (Vec<usize>, bool) {
    let mut parent = HashMap::from([(from, from)]);
    let mut queue = VecDeque::from([from]);
    let next = |state: usize| {
        edges
            .of(state)
            .iter()
            .map(|&to| (to & !SURE) as usize)
            .filter(|&to| !inevitable[to])
            .collect::<Vec<usize>>()
    };
    while let Some(state) = queue.pop_front() {
        let after = next(state);
        if after.is_empty() {
            let mut way = vec![state];
            while *way.last().unwrap_or(&from) != from {
                way.push(parent[way.last().unwrap_or(&from)]);
            }

            way.reverse();
            return (way, true);
        }

        for to in after {
            if let Entry::Vacant(entry) = parent.entry(to) {
                entry.insert(state);
                queue.push_back(to);
            }
        }
    }

    let (mut way, mut seen) = (vec![from], HashSet::from([from]));
    while let Some(to) = way.last().and_then(|&at| next(at).first().copied()) {
        way.push(to);
        if !seen.insert(to) {
            break;
        }
    }

    (way, false)
}

// The states a way that misses an `inevitably` from a state stays out of: those where it holds.
// Where it surely does not hold there, also those where working it out failed, so the way shows it surely missed and not a failure.
pub(super) fn kept_out(labels: &[u8], from: usize) -> Vec<bool> {
    let sure = labels[from] == NO;
    labels
        .iter()
        .map(|&label| if sure { label != NO } else { label == YES })
        .collect()
}

// The rules that go from state to state along a way of the search, found by playing each one from the real state of its first.
pub(super) fn rules_of(
    model: &Model,
    search: &Search,
    graph: &Graph,
    mut real: State,
    way: &[usize],
) -> Vec<usize> {
    let mut rules = Vec::new();
    for pair in way.windows(2) {
        let wanted = graph.states.get(pair[1]);
        // Only the rules of the stage it is in can go on from it.
        let Some(stage) = usize::try_from(real[0])
            .ok()
            .and_then(|stage| model.stages.get(stage))
        else {
            break;
        };

        let mut rules_here: Vec<usize> =
            stage.rules.iter().chain(&stage.fallback).copied().collect();
        rules_here.sort_unstable();
        let found = rules_here.into_iter().find_map(|rule| {
            let next = model.step(&real, rule)?.ok()?;
            let mut seen = next.clone();
            forget(model, search, &mut seen);
            (seen == wanted).then_some((rule, next))
        });
        let Some((rule, next)) = found else {
            break;
        };

        rules.push(rule);
        real = next;
    }

    rules
}

// The search path to a state, with what the rules on it print.
pub fn trace(model: &Model, graph: &Graph, at: usize) -> String {
    trace_and(model, graph, at, None)
}

// The same with one more rule, which may fail.
pub(super) fn trace_and(model: &Model, graph: &Graph, at: usize, last: Option<usize>) -> String {
    let (root, mut steps) = path(graph, at);
    steps.extend(last);
    trace_of(model, root, steps)
}

// Where `invariably` breaks because an `inevitably` inside it does not hold, how a play goes on from there without it.
// Only an `inevitably` that would make the condition hold there, had it held, is why it broke.
pub(super) fn missed_after(
    model: &Model,
    search: &Search,
    graph: &Graph,
    findings: &Findings,
    condition: usize,
    at: usize,
) -> Vec<String> {
    let code = &model.invariably[condition];
    let reads: HashSet<usize> = code.own_reads().into_iter().collect();
    // The state as the condition reads it: the values, then what each claim is there.
    let variables = graph.states.width() - 1;
    let mut state = vec![0; variables + 1 + findings.labels.len()];
    graph.states.read_front(at, &mut state);
    findings
        .labels
        .iter()
        .enumerate()
        .for_each(|(claim, labels)| state[variables + 1 + claim] = i64::from(labels[at]));
    let mut notes = Vec::new();
    for (claim, inevitable) in findings
        .labels
        .iter()
        .enumerate()
        .filter(|(claim, _)| matches!(model.claims[*claim], Claim::Inevitably(_)))
    {
        if !reads.contains(&(model.variables.len() + claim)) || inevitable[at] == YES {
            continue;
        }

        let before = std::mem::replace(&mut state[variables + 1 + claim], i64::from(YES));
        let to_blame = matches!(code.holds(&state), Ok(true));
        state[variables + 1 + claim] = before;
        if !to_blame {
            continue;
        }

        let (way, ends) = missed_way(&findings.edges, &kept_out(inevitable, at), at);
        let rules = rules_of(model, search, graph, played(model, graph, at), &way);
        let then = if ends {
            "and then, without the condition of `inevitably`, until the play ends"
        } else {
            "and then, without the condition of `inevitably`, around forever"
        };
        let steps: Vec<String> = rules.iter().map(|&rule| model.rule_label(rule)).collect();
        notes.push(format!(
            "{then}: {}",
            if steps.is_empty() {
                "nothing applies".to_string()
            } else {
                steps.join(" -> ")
            }
        ));
    }

    notes
}

// The rules from a checkpoint on, with what they print.
pub(super) fn trace_of(model: &Model, root: usize, steps: Vec<usize>) -> String {
    let checkpoint = &model.checkpoints[root];
    let mut out = if root == 0 {
        format!(
            "trace: start `{}`",
            model.stages[checkpoint.state[0] as usize].name
        )
    } else {
        format!("trace: checkpoint `{}`", checkpoint.name)
    };

    let quote = |lines: Vec<String>| {
        if lines.is_empty() {
            String::new()
        } else {
            format!(" (\"{}\")", lines.join("\", \""))
        }
    };
    out += &quote(checkpoint.printed.clone());
    let prints = steps.iter().any(|&rule| {
        model.rules[rule]
            .changes
            .iter()
            .any(|change| matches!(change, Change::Print(_)))
    });
    let mut state = prints.then(|| checkpoint.state.clone());
    let mut shown: Vec<String> = Vec::new();
    for rule in steps {
        shown.push(
            model.rule_label(rule)
                + &state.as_ref().map_or_else(String::new, |state| {
                    quote(model.printed(&model.rules[rule].changes, state))
                }),
        );
        state = state.and_then(|state| model.step(&state, rule)?.ok());
    }

    // The same step many times in a row is written once.
    for same in shown.chunk_by(|a, b| a == b) {
        out += &format!(" -> {}", same[0]);
        if same.len() > 1 {
            out += &format!(" x{}", same.len());
        }
    }

    out
}

// The checkpoint a search path starts from, and the rules on it.
pub(super) fn path(graph: &Graph, mut at: usize) -> (usize, Vec<usize>) {
    let mut rules = Vec::new();
    while let Some((previous, rule)) = graph.parent(at) {
        rules.push(rule);
        at = previous;
    }

    rules.reverse();
    (graph.checkpoint(at), rules)
}
