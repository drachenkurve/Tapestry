use std::cell::RefCell;
use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::hash::Hasher;
use std::time::{Duration, Instant};

use crate::diagnostic::Diagnostic;
use crate::memory;
use crate::model::{
    Assert, Change, Check, Claim, Code, Fault, Fired, Memo, Model, Op, Part, ReadSets, Reason,
    Rule, State, StepBuffers, ValueKind,
};
use crate::profile::{self, Judged};
use crate::report::Report;
use crate::search::{Choices, Graph, Search, Stop, Visit, explore, forget, on_threads, real_state};
use crate::slim::{simplified, slim};
use crate::store::{Bits, FxHasher, SHARDS, States, held};
use crate::syntax::{Arithmetic, Operator, Span};

mod claims;
mod counters;
mod edges;
mod findings;
mod liveness;

use claims::*;
use counters::*;
use edges::*;
pub use findings::*;
use liveness::*;

pub struct Summary {
    pub states: usize,
    pub reached: Vec<String>,
    // For each reached ending, how many different end states from `start` land on it, told apart by what the endings read.
    pub end_states: Vec<usize>,
    // What it prints, with the range of each value over all plays from `start`.
    pub prints: Vec<Vec<String>>,
    // Whether the search saw every state.
    pub complete: bool,
    // Where the time went, if that was asked for.
    pub profile: Option<String>,
}

// CEGAR: search first without the rule counters that only their own `limit` reads.
// Every finding the abstract search makes is replayed with real counters; a replay that fails brings the counters it needed back.
// Once nothing is masked, the search is the plain one, so the answer is always the same as without abstraction.
#[cfg(test)]
pub fn check(
    model: &Model,
    threads: usize,
    limit: usize,
    profile: bool,
) -> (Vec<Diagnostic>, Summary) {
    check_until(model, threads, limit, profile, &|_| false)
        .unwrap_or_else(|| unreachable!("nobody calls it off"))
}

// After this many searches, each one brings back twice as many counters more, so there are never many.
// Those come back without a reason found for them, and the profile says how many did, apart from those brought back when no reason was found at all.
const PATIENCE: u32 = 8;

// The same, or None if `stop` says so before it is done.
pub fn check_until(
    model: &Model,
    threads: usize,
    limit: usize,
    profile: bool,
    stop: &Stop,
) -> Option<(Vec<Diagnostic>, Summary)> {
    let slimmed = slim(model);
    let owners = counter_owners(&slimmed);
    let forgotten = forgotten_from(&slimmed);
    let mut mask: Vec<bool> = owners.iter().map(Option::is_some).collect();
    let (mut searches, mut past_patience, mut unexplained) = (0u32, 0usize, 0usize);
    let mut earlier = Duration::ZERO;
    loop {
        let search = Search {
            mask: &mask,
            forgotten: &forgotten,
            limit,
            threads,
            profile,
            stop,
        };
        let started = Instant::now();
        let result = check_masked(model, &slimmed, &search, &owners);
        if stop(0) {
            return None;
        }

        match result {
            Ok((diagnostics, mut summary)) => {
                if let Some(profile) = &mut summary.profile {
                    let mut why = String::new();
                    if past_patience > 0 {
                        why += &format!(
                            ", {past_patience} more counters brought back after {PATIENCE} searches"
                        );
                    }

                    if unexplained > 0 {
                        why +=
                            &format!(", {unexplained} counters brought back with no reason found");
                    }

                    *profile = format!(
                        "{:8.2} s  earlier searches ({searches}{why})\n{profile}",
                        earlier.as_secs_f64()
                    );
                }

                return Some((diagnostics, summary));
            }
            Err(_) if !mask.contains(&true) => {
                unreachable!("with nothing masked every choice is sure and every state is real")
            }
            Err(needed) => {
                let before = mask.iter().filter(|&&m| m).count();
                needed.into_iter().for_each(|v| mask[v] = false);
                let left = mask.iter().filter(|&&m| m).count();
                if left == before {
                    unexplained += left;
                    mask.fill(false);
                }

                searches += 1;
                earlier += started.elapsed();
                let more = (1usize << searches.saturating_sub(PATIENCE).min(31)) - 1;
                let mut brought = 0;
                mask.iter_mut().filter(|m| **m).take(more).for_each(|m| {
                    *m = false;
                    brought += 1;
                });
                past_patience += brought;
            }
        }
    }
}

// The search with nothing settled before it, masked or forgotten, on one thread; tests compare `check` with it.
#[cfg(test)]
pub fn check_unmasked(model: &Model) -> (Vec<Diagnostic>, Summary) {
    let nothing = vec![false; model.variables.len()];
    let search = Search {
        mask: &nothing,
        forgotten: &vec![Bits::default(); model.stages.len()],
        limit: crate::search::STATE_LIMIT,
        threads: 1,
        profile: false,
        stop: &|_| false,
    };
    check_masked(model, model, &search, &vec![None; model.variables.len()])
        .unwrap_or_else(|_| unreachable!("nothing is masked"))
}

// The first state where each condition comes out so that it decides, and what failed on the way.
#[derive(Default)]
struct Share {
    range: std::ops::Range<usize>,
    hits: [Vec<Option<usize>>; 2],
    faults: Vec<(usize, usize, usize, Box<Fault>)>,
    // The kind, condition and place of each of those, so a fault that comes back is not looked for among all of them.
    seen: HashSet<(usize, usize, Span)>,
}

// Judges one block of states, each share on a thread of its own.
fn judge_block(
    shares: &mut [Share],
    graph: &Graph,
    claims: &[Vec<u8>],
    codes: [&Vec<Code>; 2],
    later: &[Vec<bool>; 2],
) {
    let variables = graph.states.width() - 1;
    let mut read: Vec<usize> = codes
        .iter()
        .flat_map(|codes| codes.iter())
        .flat_map(|code| claims_read(code, variables))
        .collect();
    read.sort_unstable();
    read.dedup();
    let width = variables + 1 + read.last().map_or(0, |&claim| claim + 1);
    on_threads(shares, |_, share| {
        let mut state = vec![0; width];
        for at in share.range.clone() {
            graph.states.read_front(at, &mut state);
            read.iter()
                .for_each(|&claim| state[variables + 1 + claim] = i64::from(claims[claim][at]));
            for (kind, codes) in codes.iter().enumerate() {
                for (i, code) in codes.iter().enumerate().filter(|(i, _)| later[kind][*i]) {
                    if share.hits[kind][i].is_some() {
                        continue;
                    }

                    match code.holds(&state) {
                        // `invariably` is decided by a state where it does not hold, `possibly` by one where it does.
                        Ok(holds) if holds == (kind == 1) => share.hits[kind][i] = Some(at),
                        Ok(_) => {}
                        Err(fault) => {
                            if share.seen.insert((kind, i, fault.span.clone())) {
                                share.faults.push((kind, i, at, fault));
                            }
                        }
                    }
                }
            }
        }
    });
}

// Keeps the first fault of each place.
fn keep_fault(faults: &mut Faults, at: usize, fault: Box<Fault>) {
    match faults
        .iter_mut()
        .find(|(_, known)| known.span == fault.span)
    {
        Some(known) if at < known.0 => *known = (at, fault),
        Some(_) => {}
        None => faults.push((at, fault)),
    }
}

// The state at the end of the search path to `at`, with the values the search forgot, for showing it.
fn played(model: &Model, graph: &Graph, at: usize) -> State {
    let (root, rules) = path(graph, at);
    rules.iter().fold(
        model.checkpoints[root].state.clone(),
        |state, &rule| match model.step(&state, rule) {
            Some(Ok(next)) => next,
            _ => unreachable!("every step of a search path can be played"),
        },
    )
}

// `whole` is the story as it is written, for what is said about it; `model` is the one to search.
fn check_masked(
    whole: &Model,
    model: &Model,
    search: &Search,
    owners: &[Option<usize>],
) -> Result<(Vec<Diagnostic>, Summary), Vec<usize>> {
    let mask = search.mask;
    let mut ending_reads = Bits::new(model.variables.len());
    mark(
        model,
        &mut ReadSets::default(),
        model.endings.iter().map(|e| &e.condition),
        &mut ending_reads,
    );
    let told_apart: Vec<usize> = ending_reads.iter().collect();
    let (mut graph, mut findings) = explore(model, search, || Findings::new(model, &told_apart));
    // What comes after the search takes long in a large one too, so it asks between its parts whether to go on.
    // Whatever it gives back then is dropped: the caller asks too.
    let called_off = || (search.stop)(0);
    if called_off() {
        return Err(Vec::new());
    }

    // Judging the claims needs, for each, two flags per state, and the edges turned around.
    let claims = model.claims.len();
    let firings: usize = findings
        .firings
        .iter()
        .map(|firings| firings.len() * std::mem::size_of::<(usize, usize, bool)>())
        .sum();
    let after = graph.states.len() * (2 * claims + 24) + findings.edges.to.len() * 4 + firings;
    // Finding endless loops turns the edges around as well, so this is needed without claims too.
    if graph.truncated.is_none() && memory::available() < after {
        graph.truncated = Some(format!(
            "memory ran short after {} states, before judging what is still reachable",
            graph.states.len()
        ));
    }

    let complete = graph.truncated.is_none() && graph.undecided.is_none();
    let endless_at = if complete {
        endless(&findings.edges, &findings.terminal, search.stop)
    } else {
        Ok(None)
    };

    // The abstract search over-approximates: what it rules out is ruled out.
    // What it finds is real: every abstract state has a real one behind it, and a rule that fires is checked there.
    // With nothing masked none of this can fail.
    // Everything one search finds missing comes back at once, so that few searches are needed.
    if graph.undecided.is_some() || !findings.unsure.is_empty() {
        let mut needed = counters_of(mask, owners, &findings.unsure);
        needed.extend(
            graph
                .undecided
                .iter()
                .flat_map(|&(at, rule)| blamed(model, mask, owners, &graph.states.get(at), rule)),
        );
        return Err(needed);
    }

    // Only the counters behind the choices that keep a play from surely stopping come back first; failing that, all of them.
    if let Err(states) = &endless_at {
        let mut needed: Vec<usize> = states
            .iter()
            .flat_map(|&at| undecided(model, mask, owners, &graph.states.get(at)))
            .collect();
        needed.sort_unstable();
        needed.dedup();
        return Err(if needed.is_empty() {
            (0..mask.len()).filter(|&v| mask[v]).collect()
        } else {
            needed
        });
    }

    if called_off() {
        return Err(Vec::new());
    }

    // Only the counters behind the choices that left a claim unsure come back first; failing that, all of them.
    let claims_judged = if complete && !model.claims.is_empty() {
        judge_claims(model, &graph, &mut findings, search)
    } else {
        Ok(())
    };
    if let Err(unsure) = claims_judged {
        let mut needed: Vec<usize> = match unsure {
            Unsure::States(states) => states
                .iter()
                .flat_map(|&at| undecided(model, mask, owners, &graph.states.get(at)))
                .collect(),
            Unsure::Rules(rules) => counters_of(mask, owners, &rules.into_iter().collect()),
        };
        needed.sort_unstable();
        needed.dedup();
        return Err(if needed.is_empty() {
            (0..mask.len()).filter(|&v| mask[v]).collect()
        } else {
            needed
        });
    }

    let applied = findings
        .applied
        .iter()
        .flatten()
        .map(|&(at, rule, in_range)| (at, rule, in_range));
    let fired = findings
        .fired
        .iter()
        .flatten()
        .map(|&(at, rule)| (at, rule, true));
    let faults = findings
        .faults
        .iter()
        .enumerate()
        .flat_map(|(rule, hits)| hits.iter().map(move |(at, _)| (*at, rule, false)));
    // Each rule that fires in an abstract state is checked for real in the real state behind it: it applies, and goes through or fails.
    // Every abstract state already has a real one behind it, so reaching it needs no check.
    // The same one is checked once, and the real state is made once for all the rules checked there.
    let mut witnesses: Vec<(usize, usize, bool)> = applied.chain(fired).chain(faults).collect();
    witnesses.sort_unstable();
    witnesses.dedup();
    let masked: Vec<usize> = (0..mask.len()).filter(|&v| mask[v]).collect();
    let (mut failed, mut real): (Vec<usize>, Option<(usize, State)>) = (Vec::new(), None);
    for (i, &(at, rule, in_range)) in witnesses.iter().enumerate() {
        // Asking costs a turn in the editor, so it asks once for many witnesses.
        if i.is_multiple_of(WITNESSES) && called_off() {
            break;
        }

        if real.as_ref().is_none_or(|(there, _)| *there != at) {
            real = Some((at, real_state(&graph, &masked, at)));
        }

        let goes = real.as_ref().is_some_and(
            |(_, state)| matches!(model.step(state, rule), Some(next) if next.is_ok() == in_range),
        );
        if !goes {
            failed.extend(blamed(model, mask, owners, &graph.states.get(at), rule));
        }
    }

    if !failed.is_empty() {
        return Err(failed);
    }

    let endless_at = endless_at.unwrap_or(None);
    let mut diagnostics = Vec::new();
    if let Some(stopped) = &graph.truncated {
        diagnostics.push(
            Diagnostic::error(stopped, 0..0, "search stopped")
                .note("narrow int ranges or split the story into smaller files"),
        );
    }

    // Many findings can end in one state, whose way there is walked and played once.
    let (traces, states) = (
        RefCell::new(HashMap::<usize, String>::new()),
        RefCell::new(HashMap::<usize, String>::new()),
    );
    let trace_at = |at: usize| {
        traces
            .borrow_mut()
            .entry(at)
            .or_insert_with(|| trace(model, &graph, at))
            .clone()
    };
    let describe = |at: usize| {
        states
            .borrow_mut()
            .entry(at)
            .or_insert_with(|| {
                format!(
                    "state: {}",
                    whole.describe_changed(&played(whole, &graph, at))
                )
            })
            .clone()
    };
    if let Some(at) = findings.dead_end {
        let stage = &model.stages[graph.states.get(at)[0] as usize];
        diagnostics.push(
            Diagnostic::error(
                "dead end: no rule applies and no ending matches",
                stage.span.clone(),
                "play gets stuck in this stage",
            )
            .note(trace_at(at))
            .note(describe(at)),
        );
    }

    if let Some(at) = endless_at {
        let stage = &model.stages[graph.states.get(at)[0] as usize];
        diagnostics.push(
            Diagnostic::error(
                "endless loop: no ending can be reached from here",
                stage.span.clone(),
                "play loops forever in this stage",
            )
            .note(trace_at(at))
            .note(describe(at)),
        );
    }

    if graph.truncated.is_none() {
        for assert in &model.asserts {
            let holds = |leaf: &Check| match leaf {
                Check::Invariably(i) => findings.invariably_broken[*i].is_none(),
                Check::Possibly(i) => findings.possibly_at[*i].is_some(),
                Check::Inevitably(claim) => findings.missed[*claim].is_none(),
                _ => unreachable!(),
            };

            if assert.evaluate(holds) {
                continue;
            }

            let mut diagnostic = Diagnostic::error(
                format!("assert `{}` failed", assert.name),
                assert.span.clone(),
                "does not hold",
            );
            for leaf in &assert.checks {
                diagnostic = match leaf {
                    Check::Invariably(i) => match findings.invariably_broken[*i] {
                        Some(at) => {
                            let diagnostic = diagnostic
                                .note("`invariably` is broken")
                                .note(trace_at(at))
                                .note(describe(at));
                            missed_after(model, search, &graph, &findings, *i, at)
                                .into_iter()
                                .fold(diagnostic, Diagnostic::note)
                        }
                        None => diagnostic
                            .note("`invariably` holds in every state reached from `start`"),
                    },
                    Check::Possibly(i) => {
                        match (alone(model, &model.possibly[*i]), findings.possibly_at[*i]) {
                            (Some(Claim::Ends(Some(e))), Some(at)) => diagnostic
                                .note(format!("ending `{}` is reached", model.endings[e].name))
                                .note(trace_at(at)),
                            (Some(Claim::Ends(Some(e))), None) => diagnostic.note(format!(
                                "ending `{}` is never reached",
                                model.endings[e].name
                            )),
                            (
                                Some(Claim::Fires(fired @ (Fired::Schema(_) | Fired::Instance(_)))),
                                found,
                            ) => {
                                let (name, firing) = match fired {
                                    Fired::Schema(schema) => {
                                        (model.schemas[schema].name.clone(), findings.fired[schema])
                                    }
                                    Fired::Instance(rule) => {
                                        (model.rule_label(rule), found.map(|at| (at, rule)))
                                    }
                                    Fired::Picked(_) => {
                                        unreachable!("a picked instance gets the plain notes")
                                    }
                                };
                                match firing.filter(|_| found.is_some()) {
                                    Some((at, rule)) => diagnostic
                                        .note(format!("rule `{name}` fires"))
                                        .note(trace_and(model, &graph, at, Some(rule))),
                                    None => diagnostic.note(format!(
                                        "rule `{name}` never fires in a play from `start`"
                                    )),
                                }
                            }
                            (_, Some(at)) => diagnostic.note("`possibly` holds").note(trace_at(at)),
                            (_, None) => {
                                diagnostic.note("`possibly` never holds in a play from `start`")
                            }
                        }
                    }
                    Check::Inevitably(claim) => match &findings.missed[*claim] {
                        Some((way, ends)) => {
                            let rules = rules_of(
                                model,
                                search,
                                &graph,
                                model.checkpoints[0].state.clone(),
                                way,
                            );
                            let state = rules.iter().fold(
                                whole.checkpoints[0].state.clone(),
                                |state, &rule| {
                                    whole
                                        .step(&state, rule)
                                        .and_then(Result::ok)
                                        .unwrap_or(state)
                                },
                            );
                            let broken = if *ends {
                                "`inevitably` is broken: this play ends without it"
                            } else {
                                "`inevitably` is broken: this play comes back to a state it was in, in everything the story still reads, so it can go around forever without it"
                            };
                            diagnostic
                                .note(broken)
                                .note(trace_of(model, 0, rules))
                                .note(format!("state: {}", whole.describe_changed(&state)))
                        }
                        None => diagnostic
                            .note("`inevitably` holds: every play from `start` comes to it"),
                    },
                    _ => diagnostic,
                };
            }

            diagnostics.push(diagnostic);
        }
    }

    // One report per written effect, not per grounded rule instance: the one met first, whose trace is the shortest.
    let mut reported = HashSet::new();
    let mut hits: Vec<(usize, &(usize, Box<Fault>))> = findings
        .faults
        .iter()
        .enumerate()
        .flat_map(|(rule, hits)| hits.iter().map(move |hit| (rule, hit)))
        .collect();
    hits.sort_by_key(|&(rule, (at, _))| (*at, rule));
    for (rule, (at, fault)) in hits {
        if !reported.insert((model.rules[rule].schema, fault.span.start)) {
            continue;
        }

        diagnostics.push(
            fault
                .diagnostic(Some(model))
                .note(trace_and(model, &graph, *at, Some(rule)))
                .note(describe(*at)),
        );
    }

    findings.settle_condition_faults();
    // A fault in reading a claim is shown as the fault inside it, once however many read it.
    let mut shown = BTreeMap::new();
    for (at, fault) in findings.judging_faults.values() {
        let (at, fault) = behind(model, &graph, &findings, *at, fault.clone());
        let kept = shown.entry(fault.place()).or_insert((at, fault.clone()));
        if at < kept.0 {
            *kept = (at, fault);
        }
    }

    for (at, fault) in shown.values() {
        diagnostics.push(
            fault
                .diagnostic(Some(model))
                .note(trace_at(*at))
                .note(describe(*at)),
        );
    }

    if graph.truncated.is_none() {
        // Whether the condition of each ending not reached, and each of its parts, holds at some end of play; each end is read once for all of them.
        // Where one failed to be worked out, that is reported instead, so it is not said to never hold.
        let unreached: Vec<usize> = (0..model.endings.len())
            .filter(|&ending| {
                findings.ending_at[ending].is_none() && !model.endings[ending].fallback
            })
            .collect();
        let mut holds = vec![false; model.endings.len()];
        let mut parts_hold: Vec<Vec<bool>> = model
            .endings
            .iter()
            .map(|ending| vec![false; ending.parts.len()])
            .collect();
        if !unreached.is_empty() {
            let mut state = State::new();
            for &at in &findings.ends_from_start {
                graph.states.read(at, &mut state);
                for &ending in &unreached {
                    let target = &model.endings[ending];
                    holds[ending] = holds[ending] || target.condition.holds(&state).unwrap_or(true);
                    for (part, (_, code)) in target.parts.iter().enumerate() {
                        parts_hold[ending][part] =
                            parts_hold[ending][part] || code.holds(&state).unwrap_or(true);
                    }
                }
            }
        }

        for (index, (ending, at)) in model.endings.iter().zip(&findings.ending_at).enumerate() {
            // Where its condition holds at an end, another ending matches as well, and that is reported instead.
            if at.is_none() && (ending.fallback || !holds[index]) {
                diagnostics.push(Diagnostic::error(
                    format!("ending `{}` is unreachable", ending.name),
                    ending.span.clone(),
                    "no play from `start` reaches this ending",
                ));
                diagnostics.extend(explain_unreachable(
                    model,
                    findings.ends_from_start.is_empty(),
                    &parts_hold[index],
                    index,
                ));
            }
        }

        for (schema, applied) in model.schemas.iter().zip(&findings.applied) {
            if applied.is_none() {
                diagnostics.push(Diagnostic::warning(
                    format!("rule `{}` never fires", schema.name),
                    schema.span.clone(),
                    "it never applies in a play from `start`",
                ));
            }
        }
    }

    diagnostics.extend(unread(whole));
    if graph.truncated.is_none() {
        diagnostics.extend(counter_cost(model, &graph, search.threads, search.stop));
    }

    let reached: Vec<usize> = (0..model.endings.len())
        .filter(|&e| findings.ending_at[e].is_some())
        .collect();
    let summary = Summary {
        states: graph.states.len(),
        reached: reached
            .iter()
            .map(|&e| model.endings[e].name.clone())
            .collect(),
        end_states: reached
            .iter()
            .map(|&e| findings.end_states[e].as_ref().map_or(0, States::len))
            .collect(),
        // After a search that stopped early the ranges could still grow.
        prints: reached
            .iter()
            .map(|&e| {
                if graph.truncated.is_none() {
                    findings.report.ranges(model, e)
                } else {
                    Vec::new()
                }
            })
            .collect(),
        complete: graph.truncated.is_none(),
        profile: search.profile.then(|| {
            profile::describe(
                model,
                search,
                &graph,
                findings.bytes(),
                &judged(model, &graph, &findings),
                &findings.labels,
            )
        }),
    };

    Ok((diagnostics, summary))
}

// The conditions of the asserts, and how many states each was worked out for: up to the one that settled it.
fn judged(model: &Model, graph: &Graph, findings: &Findings) -> Vec<Judged> {
    let states = |settled: Option<usize>| settled.map_or(graph.states.len(), |at| at + 1);
    let of = |assert: &Assert, check: &Check| match check {
        Check::Invariably(i) => Some(Judged {
            name: assert.name.clone(),
            invariably: true,
            condition: *i,
            states: states(findings.invariably_broken[*i]),
        }),
        Check::Possibly(i) => Some(Judged {
            name: assert.name.clone(),
            invariably: false,
            condition: *i,
            states: states(findings.possibly_at[*i]),
        }),
        _ => None,
    };
    model
        .asserts
        .iter()
        .flat_map(|assert| {
            assert
                .checks
                .iter()
                .filter_map(move |check| of(assert, check))
        })
        .collect()
}

// Why an ending is never reached: a fallback that every end matches without, a part that never holds, or parts that never hold together.
fn explain_unreachable(
    model: &Model,
    no_ends: bool,
    parts_hold: &[bool],
    ending: usize,
) -> Vec<Diagnostic> {
    let target = &model.endings[ending];
    if no_ends {
        return vec![Diagnostic::information(
            "no play from `start` ever ends",
            target.span.clone(),
            "nothing to reach",
        )];
    }

    // Where its condition holds at an end, it is reached or another ending matches too, which is reported; so it never holds there.
    if target.fallback {
        return vec![Diagnostic::information(
            "every play from `start` that ends matches another ending",
            target.span.clone(),
            "never needed",
        )];
    }

    if target.parts.is_empty() {
        return vec![Diagnostic::information(
            "its condition never holds when a play from `start` ends",
            target.span.clone(),
            "never true at an end of play",
        )];
    }

    let never: Vec<Diagnostic> = target
        .parts
        .iter()
        .zip(parts_hold)
        .filter(|(_, holds)| !**holds)
        .map(|((span, _), _)| {
            Diagnostic::information(
                "this part never holds when a play from `start` ends",
                span.clone(),
                "never true at an end of play",
            )
        })
        .collect();

    if !never.is_empty() {
        return never;
    }

    vec![Diagnostic::information(
        "every part holds at the end of some play, but never all at once",
        target.span.clone(),
        "parts never hold together",
    )]
}

// First state, in search order, from which no terminal state (ending, dead end or stuck) can be reached.
// Dead ends are reported on their own, so a state that can still fall into one is not counted here.
// Over abstract states an edge that is not sure may not exist for every real state behind it:
// a state that can stop only through such edges is undecided, and that is an error the caller resolves by masking less.
// The error holds the states such a way leaves by an edge that is not sure into a state that surely can stop, so only the counters of those edges come back.
// Every such way has one, since a terminal state surely stops; once it is sure, the next search finds the one before it.
fn endless(edges: &Edges, terminal: &[bool], stop: &Stop) -> Result<Option<usize>, Vec<usize>> {
    let back = Back::default();
    let may = edges.can_stop(terminal, false, &back, stop);
    if edges.to.iter().any(|to| to & SURE == 0) {
        let sure = edges.can_stop(terminal, true, &back, stop);
        if may != sure {
            let into_sure = |at: usize| {
                edges
                    .of(at)
                    .iter()
                    .any(|&to| to & SURE == 0 && sure[(to & !SURE) as usize])
            };
            return Err((0..may.len())
                .filter(|&at| may[at] && !sure[at] && into_sure(at))
                .collect());
        }
    }

    Ok(may.iter().position(|&stops| !stops))
}
