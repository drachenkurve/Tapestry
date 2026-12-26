use super::*;

// Judges the conditions that ask whether a play can still get somewhere, in every state from `start`.
// False if the abstract search cannot tell.
// Also false once the search is called off.
// Why a claim cannot be told for sure: choices in these states, or these rules, are not sure.
pub(super) enum Unsure {
    States(Vec<usize>),
    Rules(Vec<usize>),
}

pub(super) fn judge_claims(
    model: &Model,
    graph: &Graph,
    findings: &mut Findings,
    search: &Search,
) -> Result<(), Unsure> {
    let threads = search.threads;
    let (count, states) = (findings.from_start, graph.states.len());
    let abstracted = findings.edges.to.iter().any(|to| to & SURE == 0);
    let from_start: Vec<bool> = (0..states).map(|at| at < count).collect();
    let mut claims: Vec<Vec<u8>> = Vec::with_capacity(model.claims.len());
    let back = Back::default();
    for (claim, asked) in model.claims.iter().enumerate() {
        if (search.stop)(0) {
            return Err(Unsure::States(Vec::new()));
        }

        // What an abstract state gives may differ from what the real states behind it give; only where both agree from `start` is it the answer.
        let (may, sure) = match *asked {
            Claim::Ends(_) | Claim::Fires(_) => {
                let there = &findings.holds_at[claim];
                let mut may = vec![NO; states];
                there.iter().for_each(|&(at, _)| may[at] = YES);
                let mut sure = vec![NO; states];
                there
                    .iter()
                    .filter(|(_, sure)| *sure)
                    .for_each(|&(at, _)| sure[at] = YES);
                // Where the instance could not be picked the claim fails, and why is the pick itself.
                for &at in &findings.picks_failed[claim] {
                    (may[at], sure[at]) = (FAILED, FAILED);
                }

                (may, sure)
            }
            Claim::FiresThen(_, condition) => {
                // Its condition matters only where a firing from `start` leads.
                let mut wanted = vec![false; states];
                let firings = &findings.firings[findings.firings_of[claim]];
                firings.iter().for_each(|&(_, to, _)| wanted[to] = true);
                let holds = holding(graph, &model.nested[condition], &claims, threads, &wanted);
                let picks_failed = &findings.firings_failed[findings.firings_of[claim]];
                let mut may = vec![NO; states];
                let mut sure = vec![NO; states];
                for &(from, to, certain) in &findings.firings[findings.firings_of[claim]] {
                    may[from] = either(may[from], holds[to]);
                    if certain {
                        sure[from] = either(sure[from], holds[to]);
                    }
                }

                // Where the instance could not be picked the claim fails.
                for &at in picks_failed {
                    (may[at], sure[at]) = (FAILED, FAILED);
                }

                (may, sure)
            }
            Claim::Possibly(condition) | Claim::Invariably(condition) => {
                let invariably = matches!(asked, Claim::Invariably(_));
                let holds = holding(
                    graph,
                    &model.nested[condition],
                    &claims,
                    threads,
                    &from_start,
                );
                // `invariably(c)` is `!possibly(!c)`.
                let target: Vec<u8> = if invariably {
                    holds.into_iter().map(negated).collect()
                } else {
                    holds
                };
                let may = reach(&findings.edges, &target, false, &back, search.stop);
                let sure = if abstracted {
                    reach(&findings.edges, &target, true, &back, search.stop)
                } else {
                    may.clone()
                };
                let flip = |found: Vec<u8>| found.into_iter().map(negated).collect::<Vec<u8>>();
                if invariably {
                    (flip(sure), flip(may))
                } else {
                    (may, sure)
                }
            }
            // Every play is about the real edges: an abstract state could have more or fewer.
            Claim::Inevitably(condition) => {
                if abstracted {
                    return Err(Unsure::States(unsure_from(
                        &findings.edges,
                        0..count,
                        search.stop,
                    )));
                }

                let holds = holding(
                    graph,
                    &model.nested[condition],
                    &claims,
                    threads,
                    &from_start,
                );
                let yes = findings.edges.inevitable(
                    &holds
                        .iter()
                        .map(|&label| label == YES)
                        .collect::<Vec<bool>>(),
                    &back,
                    search.stop,
                );
                let inevitable = if holds.contains(&FAILED) {
                    let maybe = findings.edges.inevitable(
                        &holds
                            .iter()
                            .map(|&label| label != NO)
                            .collect::<Vec<bool>>(),
                        &back,
                        search.stop,
                    );
                    yes.iter()
                        .zip(&maybe)
                        .map(|(&yes, &maybe)| answer(yes, maybe))
                        .collect()
                } else {
                    yes.into_iter().map(u8::from).collect::<Vec<u8>>()
                };
                (inevitable.clone(), inevitable)
            }
        };

        if may[..count] != sure[..count] {
            // Whether its rule fires is unsure only where that rule is; elsewhere it is the edges on the way.
            return Err(match *asked {
                Claim::Fires(fired) | Claim::FiresThen(fired, _) => {
                    Unsure::Rules(rules_of_fired(model, fired))
                }
                _ => Unsure::States(unsure_from(
                    &findings.edges,
                    (0..count).filter(|&at| may[at] != sure[at]),
                    search.stop,
                )),
            });
        }

        claims.push(may);
    }

    // The way of a play that misses an `inevitably`, for each that an assert asks about from `start` and that does not hold there.
    // Where it cannot be worked out at `start`, why is shown.
    // In the order of the claims, and each fault from its first state, so the output is the same every time.
    let asked: BTreeSet<usize> = model
        .asserts
        .iter()
        .flat_map(|assert| &assert.checks)
        .filter_map(|check| {
            if let Check::Inevitably(claim) = check {
                Some(*claim)
            } else {
                None
            }
        })
        .collect();
    for &claim in &asked {
        if count > 0 && claims[claim][0] != YES {
            findings.missed[claim] =
                Some(missed_way(&findings.edges, &kept_out(&claims[claim], 0), 0));
        }

        if count > 0
            && claims[claim][0] == FAILED
            && let Some((at, fault)) = claim_fault(model, graph, findings, &claims, claim, 0)
        {
            let kept = findings
                .judging_faults
                .entry(fault.place())
                .or_insert((at, fault.clone()));
            if at < kept.0 {
                *kept = (at, fault);
            }
        }
    }

    // The states go by in blocks, each shared out among the threads, and between blocks it asks whether to go on.
    let codes = [&model.invariably, &model.possibly];
    // No more threads than the search itself uses, and none without a block of states to judge.
    let threads = threads.min(SHARDS).min(count.div_ceil(BLOCK)).max(1);
    let mut shares: Vec<Share> = (0..threads)
        .map(|_| Share {
            range: 0..0,
            hits: codes.map(|codes| vec![None; codes.len()]),
            faults: Vec::new(),
            seen: HashSet::new(),
        })
        .collect();
    let later = &findings.later;
    for block in (0..count).step_by(BLOCK * shares.len()) {
        if (search.stop)(0) {
            return Err(Unsure::States(Vec::new()));
        }

        let end = (block + BLOCK * shares.len()).min(count);
        let each = (end - block).div_ceil(shares.len()).max(1);
        for (i, share) in shares.iter_mut().enumerate() {
            share.range = (block + i * each).min(end)..(block + (i + 1) * each).min(end);
        }

        judge_block(&mut shares, graph, &claims, codes, later);
    }

    // Each share has the first state of its own; the first of all is the least.
    for share in shares {
        for (found, hits) in [&mut findings.invariably_broken, &mut findings.possibly_at]
            .into_iter()
            .zip(share.hits)
        {
            found.iter_mut().zip(hits).for_each(|(found, hit)| {
                *found = match (*found, hit) {
                    (Some(a), Some(b)) => Some(a.min(b)),
                    (a, b) => a.or(b),
                }
            });
        }

        for (kind, i, at, fault) in share.faults {
            keep_fault(&mut findings.condition_faults[kind][i], at, fault);
        }
    }

    findings.labels = claims;
    Ok(())
}

// The label of a claim in a state: it does not hold, it holds, or working out its condition failed there.
pub(super) const NO: u8 = 0;

pub(super) const YES: u8 = 1;

pub(super) const FAILED: u8 = crate::model::LABEL_FAILED as u8;

// From whether a play can get to where it holds, and to where it holds or fails: one that can hold holds, else one that can fail fails.
pub(super) fn answer(yes: bool, maybe: bool) -> u8 {
    if yes {
        YES
    } else if maybe {
        FAILED
    } else {
        NO
    }
}

// One of two ways: holding wins over failing, and failing over not holding.
pub(super) fn either(a: u8, b: u8) -> u8 {
    answer(a == YES || b == YES, a != NO || b != NO)
}

pub(super) fn negated(label: u8) -> u8 {
    match label {
        NO => YES,
        YES => NO,
        _ => FAILED,
    }
}

// Where some play gets to a state where the label holds, or else to one where it fails.
pub(super) fn reach(
    edges: &Edges,
    labels: &[u8],
    only_sure: bool,
    back: &Back,
    stop: &Stop,
) -> Vec<u8> {
    let yes = edges.can_stop(
        &labels
            .iter()
            .map(|&label| label == YES)
            .collect::<Vec<bool>>(),
        only_sure,
        back,
        stop,
    );
    if !labels.contains(&FAILED) {
        return yes.into_iter().map(u8::from).collect();
    }

    let maybe = edges.can_stop(
        &labels
            .iter()
            .map(|&label| label != NO)
            .collect::<Vec<bool>>(),
        only_sure,
        back,
        stop,
    );
    yes.iter()
        .zip(&maybe)
        .map(|(&yes, &maybe)| answer(yes, maybe))
        .collect()
}

// The fault behind one that reads a claim whose condition failed, through every claim on the way, with the state where it came up.
// Each claim is followed from the state where it was read, to a state a play from there gets to where its condition failed.
pub(super) fn behind(
    model: &Model,
    graph: &Graph,
    findings: &Findings,
    mut at: usize,
    mut fault: Box<Fault>,
) -> (usize, Box<Fault>) {
    for _ in 0..model.claims.len() {
        let Reason::Claim(place) = fault.reason else {
            break;
        };

        let Some(inner) = (place as usize)
            .checked_sub(model.variables.len())
            .and_then(|claim| claim_fault(model, graph, findings, &findings.labels, claim, at))
        else {
            break;
        };

        (at, fault) = inner;
    }

    (at, fault)
}

// Why a claim failed where it was read: the fault in the state that explains it, worked out again there.
// It is looked for only when it is shown, so nothing is kept for it in every state.
pub(super) fn claim_fault(
    model: &Model,
    graph: &Graph,
    findings: &Findings,
    labels: &[Vec<u8>],
    claim: usize,
    at: usize,
) -> Option<(usize, Box<Fault>)> {
    let variables = graph.states.width() - 1;
    // Whether a condition holds in a state, with the claims it reads behind the variables.
    let holds_there = |code: &Code, there: usize| {
        let read = claims_read(code, variables);
        let mut state = vec![0; variables + 1 + read.last().map_or(0, |&claim| claim + 1)];
        graph.states.read_front(there, &mut state);
        read.iter().for_each(|&claim| {
            state[variables + 1 + claim] = labels
                .get(claim)
                .map_or(0, |labels| i64::from(labels[there]))
        });
        code.holds(&state)
    };
    // Where working out which instance is picked fails, why is the pick itself.
    let picked = |fired: Fired| {
        let Fired::Picked(pick) = fired else {
            return None;
        };

        let mut state = vec![0; graph.states.width()];
        graph.states.read_front(at, &mut state);
        model.picks[pick]
            .code
            .value(&state)
            .err()
            .map(|fault| (at, fault))
    };

    match model.claims[claim] {
        Claim::Ends(_) => None,
        Claim::Fires(fired) => picked(fired),
        Claim::FiresThen(fired, condition) => picked(fired).or_else(|| {
            let code = &model.nested[condition];
            let firings = &findings.firings[findings.firings_of[claim]];
            firings
                .iter()
                .filter(|&&(from, _, _)| from == at)
                .find_map(|&(_, to, _)| holds_there(code, to).err().map(|fault| (to, fault)))
        }),
        Claim::Possibly(condition)
        | Claim::Invariably(condition)
        | Claim::Inevitably(condition) => {
            // The nearest state a play from here gets to where the condition fails.
            // For `inevitably` a play stops where the condition holds, so a failure past such a state explains nothing.
            let past_holding = !matches!(model.claims[claim], Claim::Inevitably(_));
            let code = &model.nested[condition];
            let (mut seen, mut queue) = (HashSet::from([at]), VecDeque::from([at]));
            while let Some(state) = queue.pop_front() {
                match holds_there(code, state) {
                    Err(fault) => return Some((state, fault)),
                    Ok(true) if !past_holding => {}
                    Ok(_) => queue.extend(
                        findings
                            .edges
                            .of(state)
                            .iter()
                            .map(|&to| (to & !SURE) as usize)
                            .filter(|&to| seen.insert(to)),
                    ),
                }
            }

            None
        }
    }
}

// The places among the claims of those a code reads.
pub(super) fn claims_read(code: &Code, variables: usize) -> Vec<usize> {
    let mut read: Vec<usize> = code
        .own_reads()
        .into_iter()
        .filter_map(|place| place.checked_sub(variables))
        .collect();
    read.sort_unstable();
    read.dedup();
    read
}

// The claim that a condition is and nothing else, as in `possibly(fires(rule))`.
pub(super) fn alone(model: &Model, code: &Code) -> Option<Claim> {
    match code.steps.as_slice() {
        [Op::TestVariable(place, Operator::Equal, 1)] => (*place as usize)
            .checked_sub(model.variables.len())
            .and_then(|claim| model.claims.get(claim).copied()),
        _ => None,
    }
}

// The rules a claim about firing names.
pub(super) fn rules_of_fired(model: &Model, fired: Fired) -> Vec<usize> {
    match fired {
        Fired::Schema(schema) => (0..model.rules.len())
            .filter(|&rule| model.rules[rule].schema == schema)
            .collect(),
        Fired::Instance(rule) => vec![rule],
        Fired::Picked(pick) => model.picks[pick].rules.clone(),
    }
}

// The states where a condition holds, with the claims worked out before it behind the variables.
// Where it fails it does not hold; the first fault of each place is kept, of those in states where its answer matters.
pub(super) fn holding(
    graph: &Graph,
    code: &Code,
    claims: &[Vec<u8>],
    threads: usize,
    wanted: &[bool],
) -> Vec<u8> {
    // The claims it reads, by their place among the claims: only those are put behind the variables.
    let variables = graph.states.width() - 1;
    let read = claims_read(code, variables);
    struct Slice {
        range: std::ops::Range<usize>,
        holds: Vec<u8>,
    }

    let states = graph.states.len();
    // A slice is worth a thread of its own only with a block of states in it.
    let each = states.div_ceil(threads.max(1)).max(BLOCK);
    let mut parts: Vec<Slice> = (0..states.div_ceil(each))
        .map(|i| Slice {
            range: i * each..((i + 1) * each).min(states),
            holds: Vec::new(),
        })
        .collect();
    // Long enough for the last claim it reads, and no longer: there can be many claims.
    let width = variables + 1 + read.last().map_or(0, |&claim| claim + 1);
    on_threads(&mut parts, |_, part| {
        let mut state = vec![0; width];
        for at in part.range.clone() {
            // Elsewhere its answer is never asked for.
            if !wanted[at] {
                part.holds.push(NO);
                continue;
            }

            graph.states.read_front(at, &mut state);
            read.iter()
                .for_each(|&claim| state[variables + 1 + claim] = i64::from(claims[claim][at]));
            let label = match code.holds(&state) {
                Ok(holds) => u8::from(holds),
                Err(_) => FAILED,
            };
            part.holds.push(label);
        }
    });

    let mut holds = Vec::with_capacity(states);
    for part in parts {
        holds.extend(part.holds);
    }

    holds
}
