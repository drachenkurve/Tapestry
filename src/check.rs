use std::collections::HashSet;
use std::hash::Hasher;

use crate::diagnostic::Diagnostic;
use crate::model::{Change, Check, Condition, Model, Number, RangeError, State, ValueKind};
use crate::parse::Span;
use crate::store::{FxHasher, States};

// Stops the search before memory runs out on a model that is too loose.
const STATE_LIMIT: usize = 10_000_000;

pub struct Summary {
    pub states: usize,
    pub reached: Vec<String>,
    // For each reached ending, how many different end states from `start` land on it, told apart by what the endings read.
    pub end_states: Vec<usize>,
}

// What one visited state offers: the rule, whether it surely applies, and either the next state's index or the range error it hits.
// Without masked counters every choice is sure.
pub type Choices = [(usize, bool, Result<usize, RangeError>)];

// Every abstract state reachable from any checkpoint, with the shortest way it was first reached.
// An abstract state is a real one with the masked counters left out; with nothing masked the two are the same.
// Edges are not kept: callers collect what they need from the choices they visit.
pub struct Graph {
    pub states: States,
    // For each state, the one before it and the rule between them, or `ROOT` and its checkpoint.
    steps: Vec<(u32, u32)>,
    pub truncated: bool,
    // The masked counters of a real state behind each abstract one, reached by playing its search path with real counters.
    // One array for all states, each with as many counters as are masked; with nothing masked the abstract state is the real one.
    pub real: Vec<i64>,
    // The abstract state where a step that found a new state could not be played for real; the search stops there.
    pub undecided: Option<usize>,
}

const ROOT: u32 = u32::MAX;

impl Graph {
    // The state before `at` on its search path, and the rule that led on.
    pub fn parent(&self, at: usize) -> Option<(usize, usize)> {
        let (previous, rule) = self.steps[at];
        (previous != ROOT).then_some((previous as usize, rule as usize))
    }
}

// The distinct edges of the search, grouped by the state they leave.
#[derive(Default)]
struct Edges {
    // Where each state's edges end in `to`; they start where those of the state before end.
    end: Vec<u32>,
    // The state an edge leads to, with `SURE` set when it exists for every real state behind the abstract one.
    to: Vec<u32>,
}

const SURE: u32 = 1 << 31;

impl Edges {
    // The edges of the next state, in search order.
    fn add(&mut self, choices: &Choices) {
        let first = self.to.len();
        for (_, sure, next) in choices {
            let Ok(next) = next else {
                continue;
            };

            // Many rules can lead to the same next state; the loop check needs each pair once, sure if any of them is.
            let (next, sure) = (*next as u32, if *sure { SURE } else { 0 });
            match self.to[first..].iter_mut().find(|to| **to & !SURE == next) {
                Some(to) => *to |= sure,
                None => self.to.push(next | sure),
            }
        }

        self.end.push(u32::try_from(self.to.len()).expect("the edges of a search fit in 32 bits"));
    }

    fn of(&self, state: usize) -> &[u32] {
        let start = if state == 0 { 0 } else { self.end[state - 1] };
        &self.to[start as usize..self.end[state] as usize]
    }

    // Which states can reach a terminal one, by any edge or only by sure ones.
    fn can_stop(&self, terminal: &[bool], only_sure: bool) -> Vec<bool> {
        let follows = |to: u32| !only_sure || to & SURE != 0;
        let mut can_stop = terminal.to_vec();
        // Most edges lead to a state found later, so one pass from the back settles nearly every story.
        for state in (0..terminal.len()).rev() {
            can_stop[state] = can_stop[state] || self.of(state).iter().any(|&to| follows(to) && can_stop[(to & !SURE) as usize]);
        }

        if can_stop.iter().all(|&stops| stops) {
            return can_stop;
        }

        // The rest needs the edges by the state they lead to.
        let mut start = vec![0u32; terminal.len() + 1];
        self.to.iter().filter(|to| follows(**to)).for_each(|to| start[(to & !SURE) as usize + 1] += 1);
        for i in 0..terminal.len() {
            start[i + 1] += start[i];
        }

        let mut fill = start.clone();
        let mut back = vec![0u32; start[terminal.len()] as usize];
        for from in 0..terminal.len() {
            for to in self.of(from).iter().filter(|to| follows(**to)) {
                let place = &mut fill[(to & !SURE) as usize];
                back[*place as usize] = from as u32;
                *place += 1;
            }
        }

        let mut queue: Vec<usize> = (0..terminal.len()).filter(|&i| can_stop[i]).collect();
        while let Some(state) = queue.pop() {
            for &previous in &back[start[state] as usize..start[state + 1] as usize] {
                if !can_stop[previous as usize] {
                    can_stop[previous as usize] = true;
                    queue.push(previous as usize);
                }
            }
        }

        can_stop
    }
}

#[derive(Default)]
struct Findings {
    dead_end: Option<usize>,
    ending_at: Vec<Option<usize>>,
    // Different end states from `start` per ending, told apart only by what the endings read.
    end_states: Vec<States>,
    // First state from `start` that breaks each `always`, and that satisfies each `sometimes`.
    always_broken: Vec<Option<usize>>,
    sometimes_at: Vec<Option<usize>>,
    // First state from `start` where a rule schema fires, and the rule instance.
    fired: Vec<Option<(usize, usize)>>,
    range_hits: Vec<Option<(usize, RangeError)>>,
    // First state from `start` where a rule schema applies, the rule instance, and whether it stays in range.
    applied: Vec<Option<(usize, usize, bool)>>,
    terminal: Vec<bool>,
    // First abstract state where some real state behind it might stop while it cannot tell; the mask is too coarse there.
    maybe_stop: Option<usize>,
    // States from `start` where the play is over, whatever ending they reach.
    ends_from_start: Vec<usize>,
}

// Breadth-first, so each reported trace is a shortest one.
// The `start` checkpoint is explored first; only it decides whether an ending is reachable.
// `mask` has one entry per variable; `visit` also learns whether a real state behind the abstract one may stop while it cannot tell.
// `forgotten` lists, for each stage, the variables nothing reads from there on: they go back to their start value, so states that differ only in them are one.
pub fn explore(model: &Model, mask: &[bool], forgotten: &[Vec<usize>], limit: usize, mut visit: impl FnMut(usize, &State, &Choices, bool, bool)) -> Graph {
    let mut graph = Graph { states: States::new(model), steps: Vec::new(), truncated: false, real: Vec::new(), undecided: None };
    let masked: Vec<usize> = (0..mask.len()).filter(|&v| mask[v]).collect();
    let forget = |state: &mut State| forgotten[state[0] as usize].iter().for_each(|&v| state[v + 1] = model.variables[v].initial);
    let mut head = 0;
    for (checkpoint_index, checkpoint) in model.checkpoints.iter().enumerate() {
        let mut first = checkpoint.state.clone();
        forget(&mut first);
        if graph.states.find(&first).is_none() {
            graph.states.push(&first);
            graph.steps.push((ROOT, checkpoint_index as u32));
            graph.real.extend(masked.iter().map(|&v| checkpoint.state[v + 1]));
        }

        while head < graph.states.len() {
            if graph.states.len() > limit {
                graph.truncated = true;
                return graph;
            }

            let at = head;
            head += 1;

            let current = graph.states.get(at);
            let (steps, maybe_stop) = model.masked_steps(&current, mask, &masked);

            let mut choices = Vec::new();
            for step in steps {
                let next = match step.next {
                    Ok(mut next) => {
                        forget(&mut next);
                        next
                    }
                    Err(error) => {
                        choices.push((step.rule, step.sure, Err(error)));
                        continue;
                    }
                };

                let next_index = match graph.states.find(&next) {
                    Some(known) => known,
                    None => {
                        // A new abstract state gets a real one behind it, or the counters were masked too early.
                        // A sure rule never reads or changes a masked counter, so its real step keeps the counters as they were.
                        if step.sure {
                            graph.real.extend_from_within(at * masked.len()..(at + 1) * masked.len());
                        } else {
                            let real = model.step(&real_state(&graph, &masked, at), step.rule).map(|real| {
                                real.map(|mut real| {
                                    forget(&mut real);
                                    real
                                })
                            });
                            match real {
                                Some(Ok(real)) if real[0] == next[0] && (0..mask.len()).all(|v| mask[v] || real[v + 1] == next[v + 1]) => {
                                    graph.real.extend(masked.iter().map(|&v| real[v + 1]));
                                }
                                _ => {
                                    graph.undecided = Some(at);
                                    return graph;
                                }
                            }
                        }

                        graph.steps.push((at as u32, step.rule as u32));
                        graph.states.push(&next)
                    }
                };

                choices.push((step.rule, step.sure, Ok(next_index)));
            }

            visit(at, &current, &choices, checkpoint_index == 0, maybe_stop);
        }
    }

    graph
}

pub fn trace(model: &Model, graph: &Graph, mut at: usize) -> String {
    let mut steps = Vec::new();
    while let Some((previous, rule)) = graph.parent(at) {
        steps.push(model.rule_label(rule));
        at = previous;
    }

    steps.reverse();
    let root = graph.steps[at].1 as usize;
    let checkpoint = &model.checkpoints[root];
    let mut out = if root == 0 {
        format!("trace: start `{}`", model.stages[checkpoint.state[0] as usize].name)
    } else {
        format!("trace: checkpoint `{}`", checkpoint.name)
    };

    for step in steps {
        out += &format!(" -> {step}");
    }

    out
}

// CEGAR: search first without the rule counters that only their own `limit` reads.
// Every finding the abstract search makes is replayed with real counters; a replay that fails brings the counters it needed back.
// Once nothing is masked, the search is the plain one, so the answer is always the same as without abstraction.
pub fn check(model: &Model) -> (Vec<Diagnostic>, Summary) {
    let owners = counter_owners(model);
    let forgotten = forgotten_from(model);
    let mut mask: Vec<bool> = owners.iter().map(Option::is_some).collect();
    loop {
        match check_masked(model, &mask, &forgotten, &owners) {
            Ok(result) => return result,
            Err(_) if !mask.contains(&true) => unreachable!("with nothing masked every choice is sure and every state is real"),
            Err(needed) => {
                let before = mask.iter().filter(|&&m| m).count();
                needed.into_iter().for_each(|v| mask[v] = false);
                if mask.iter().filter(|&&m| m).count() == before {
                    mask.fill(false);
                }
            }
        }
    }
}

// The search with nothing masked and nothing forgotten; tests compare `check` with it.
#[cfg(test)]
pub fn check_unmasked(model: &Model) -> (Vec<Diagnostic>, Summary) {
    let nothing = vec![false; model.variables.len()];
    check_masked(model, &nothing, &vec![Vec::new(); model.stages.len()], &vec![None; model.variables.len()]).unwrap_or_else(|_| unreachable!("nothing is masked"))
}

// For each stage, the variables that nothing reads from there on.
// Endings and asserts can look at any state, so what they read is never forgotten.
fn forgotten_from(model: &Model) -> Vec<Vec<usize>> {
    fn follow(changes: &[Change], model: &Model, read: &mut [usize], next: &mut HashSet<usize>) {
        for change in changes {
            match change {
                // Whether the result stays in range depends on the old value.
                Change::Add { variable, .. } if !model.variables[*variable].clamp => read[*variable] += 1,
                Change::Move(stage) => {
                    next.insert(*stage);
                }
                Change::If(_, then, otherwise) => {
                    follow(then, model, read, next);
                    follow(otherwise, model, read, next);
                }
                _ => {}
            }
        }
    }

    let mut everywhere = vec![0; model.variables.len()];
    for c in model.endings.iter().map(|e| &e.condition).chain(&model.always).chain(&model.sometimes) {
        count_condition(c, &mut everywhere);
    }

    let mut read = vec![everywhere; model.stages.len()];
    let mut next = vec![HashSet::new(); model.stages.len()];
    for (at, stage) in model.stages.iter().enumerate() {
        for &rule in stage.rules.iter().chain(&stage.fallback) {
            let rule = &model.rules[rule];
            count_condition(&rule.condition, &mut read[at]);
            count_changes(&rule.changes, &mut read[at]);
            follow(&rule.changes, model, &mut read[at], &mut next[at]);
        }
    }

    // What a later stage reads is still needed here.
    let mut settled = false;
    while !settled {
        settled = true;
        for at in 0..next.len() {
            for &later in &next[at] {
                for v in 0..model.variables.len() {
                    if read[later][v] > 0 && read[at][v] == 0 {
                        read[at][v] = 1;
                        settled = false;
                    }
                }
            }
        }
    }

    read.iter().map(|read| (0..read.len()).filter(|&v| read[v] == 0).collect()).collect()
}

// For each variable, the rule whose `limit` is the only thing that reads it, if any.
fn counter_owners(model: &Model) -> Vec<Option<usize>> {
    let reads = reads(model);
    let mut owners = vec![None; model.variables.len()];
    for (index, rule) in model.rules.iter().enumerate() {
        for change in &rule.changes {
            if let Change::Add { variable, .. } = change
                && model.variables[*variable].hidden
                && model.variables[*variable].name.starts_with("times(")
                && reads[*variable] == 1
                && condition_reads(&rule.condition, *variable)
            {
                owners[*variable] = Some(index);
            }
        }
    }

    owners
}

fn condition_reads(condition: &Condition, variable: usize) -> bool {
    let mut read = vec![0; variable + 1];
    count_condition(condition, &mut read);
    read[variable] > 0
}

// Counters behind the choices of an abstract state that it could not decide.
fn undecided(model: &Model, mask: &[bool], owners: &[Option<usize>], state: &State) -> Vec<usize> {
    let masked: Vec<usize> = (0..mask.len()).filter(|&v| mask[v]).collect();
    let (steps, _) = model.masked_steps(state, mask, &masked);
    let unsure: HashSet<usize> = steps.iter().filter(|s| !s.sure).map(|s| s.rule).collect();
    let of = |rules: &HashSet<usize>| -> Vec<usize> { (0..owners.len()).filter(|&v| mask[v] && owners[v].is_some_and(|r| rules.contains(&r))).collect() };
    let counters = of(&unsure);
    if !counters.is_empty() {
        return counters;
    }

    // A rule that failed although the abstract state was sure about it: keep every counter of this stage.
    let stage = &model.stages[state[0] as usize];
    of(&stage.rules.iter().chain(&stage.fallback).copied().collect())
}

// The state at the end of the search path to `at`, with the values the search forgot, for showing it.
fn played(model: &Model, graph: &Graph, mut at: usize) -> State {
    let mut rules = Vec::new();
    while let Some((previous, rule)) = graph.parent(at) {
        rules.push(rule);
        at = previous;
    }

    rules.iter().rev().fold(model.checkpoints[graph.steps[at].1 as usize].state.clone(), |state, &rule| match model.step(&state, rule) {
        Some(Ok(next)) => next,
        _ => unreachable!("every step of a search path can be played"),
    })
}

// The real state behind abstract state `at`: the abstract one with its masked counters filled in.
fn real_state(graph: &Graph, masked: &[usize], at: usize) -> State {
    let mut real = graph.states.get(at);
    masked.iter().zip(&graph.real[at * masked.len()..]).for_each(|(&v, &value)| real[v + 1] = value);
    real
}

// Checks for real that `rule` applies in the real state behind abstract state `at`, with the given range outcome.
// Every abstract state already has a real one behind it, so reaching it needs no check.
fn witness(model: &Model, graph: &Graph, mask: &[bool], owners: &[Option<usize>], at: usize, rule: usize, in_range: bool) -> Result<(), Vec<usize>> {
    let masked: Vec<usize> = (0..mask.len()).filter(|&v| mask[v]).collect();
    match model.step(&real_state(graph, &masked, at), rule) {
        Some(next) if next.is_ok() == in_range => Ok(()),
        _ => Err(undecided(model, mask, owners, &graph.states.get(at))),
    }
}

fn check_masked(model: &Model, mask: &[bool], forgotten: &[Vec<usize>], owners: &[Option<usize>]) -> Result<(Vec<Diagnostic>, Summary), Vec<usize>> {
    let mut ending_reads = vec![0; model.variables.len()];
    model.endings.iter().for_each(|e| count_condition(&e.condition, &mut ending_reads));
    let told_apart: Vec<usize> = (0..ending_reads.len()).filter(|&v| ending_reads[v] > 0).collect();
    let mut findings = Findings {
        ending_at: vec![None; model.endings.len()],
        end_states: model.endings.iter().map(|_| States::of(model, told_apart.iter().copied())).collect(),
        always_broken: vec![None; model.always.len()],
        sometimes_at: vec![None; model.sometimes.len()],
        range_hits: vec![None; model.rules.len()],
        applied: vec![None; model.schemas.len()],
        fired: vec![None; model.schemas.len()],
        ..Findings::default()
    };

    let mut edges = Edges::default();
    let graph = explore(model, mask, forgotten, STATE_LIMIT, |at, state, choices, from_start, maybe_stop| {
        // A state whose every choice goes out of range is stuck, and that is reported as a range error.
        let stuck = choices.iter().all(|(_, _, next)| next.is_err());
        findings.terminal.push(stuck);
        if maybe_stop {
            findings.maybe_stop.get_or_insert(at);
        }

        for (i, condition) in model.always.iter().enumerate() {
            if from_start && findings.always_broken[i].is_none() && !condition.evaluate(state) {
                findings.always_broken[i] = Some(at);
            }
        }

        for (i, condition) in model.sometimes.iter().enumerate() {
            if from_start && findings.sometimes_at[i].is_none() && condition.evaluate(state) {
                findings.sometimes_at[i] = Some(at);
            }
        }

        edges.add(choices);
        for (rule, _, next) in choices {
            let schema = model.rules[*rule].schema;
            if from_start && !model.rules[*rule].declines {
                findings.applied[schema].get_or_insert((at, *rule, next.is_ok()));
                if next.is_ok() {
                    findings.fired[schema].get_or_insert((at, *rule));
                }
            }

            if let Err(error) = next {
                findings.range_hits[*rule].get_or_insert((at, error.clone()));
            }
        }

        if !choices.is_empty() {
            return;
        }

        // No rule applies: the play is over, so it must land on an ending.
        if from_start {
            findings.ends_from_start.push(at);
        }

        match model.ending(state) {
            Some(ending) if from_start => {
                findings.ending_at[ending].get_or_insert(at);
                findings.end_states[ending].insert(&std::iter::once(state[0]).chain(told_apart.iter().map(|&v| state[v + 1])).collect());
            }
            Some(_) => {}
            None => {
                findings.dead_end.get_or_insert(at);
            }
        }
    });

    let complete = !graph.truncated && graph.undecided.is_none();
    let endless_at = if complete { endless(&edges, &findings.terminal) } else { Ok(None) };

    // The abstract search over-approximates: what it rules out is ruled out.
    // What it finds is real: every abstract state has a real one behind it, and a rule that fires is checked there.
    // With nothing masked none of this can fail.
    if let Some(at) = graph.undecided.or(findings.maybe_stop) {
        return Err(undecided(model, mask, owners, &graph.states.get(at)));
    }

    if endless_at.is_err() {
        return Err((0..mask.len()).filter(|&v| mask[v]).collect());
    }

    let applied = findings.applied.iter().flatten().map(|&(at, rule, in_range)| (at, rule, in_range));
    let fired = findings.fired.iter().flatten().map(|&(at, rule)| (at, rule, true));
    let range_hits = findings.range_hits.iter().enumerate().filter_map(|(rule, hit)| hit.as_ref().map(|(at, _)| (*at, rule, false)));
    for (at, rule, in_range) in applied.chain(fired).chain(range_hits) {
        witness(model, &graph, mask, owners, at, rule, in_range)?;
    }

    let endless_at = endless_at.unwrap_or(None);
    let mut diagnostics = Vec::new();
    if graph.truncated {
        diagnostics.push(Diagnostic::error(format!("state space is larger than {STATE_LIMIT} states"), 0..0, "search stopped")
            .note("narrow int ranges or split the story into smaller files"));
    }

    let describe = |at: usize| format!("state: {}", model.describe_state(&played(model, &graph, at)));
    if let Some(at) = findings.dead_end {
        let stage = &model.stages[graph.states.get(at)[0] as usize];
        diagnostics.push(Diagnostic::error("dead end: no rule applies and no ending matches", stage.span.clone(), "play gets stuck in this stage")
            .note(trace(model, &graph, at))
            .note(describe(at)));
    }

    if let Some(at) = endless_at {
        let stage = &model.stages[graph.states.get(at)[0] as usize];
        diagnostics.push(Diagnostic::error("endless loop: no ending can be reached from here", stage.span.clone(), "play loops forever in this stage")
            .note(trace(model, &graph, at))
            .note(describe(at)));
    }

    // Rules and endings an assert talks about keep quiet about never firing or being unreachable; the assert decides.
    let (mut asserted_rules, mut asserted_endings) = (HashSet::new(), HashSet::new());
    for assert in &model.asserts {
        for leaf in assert.check.leaves() {
            match leaf {
                Check::Fires(schema) => {
                    asserted_rules.insert(*schema);
                }
                Check::Reachable(ending) => {
                    asserted_endings.insert(*ending);
                }
                _ => {}
            }
        }
    }

    if !graph.truncated {
        for assert in &model.asserts {
            let holds = |leaf: &Check| match leaf {
                Check::Always(i) => findings.always_broken[*i].is_none(),
                Check::Sometimes(i) => findings.sometimes_at[*i].is_some(),
                Check::Reachable(e) => findings.ending_at[*e].is_some(),
                Check::Fires(s) => findings.fired[*s].is_some(),
                _ => unreachable!(),
            };

            if assert.check.evaluate(&holds) {
                continue;
            }

            let mut diagnostic = Diagnostic::error(format!("assert `{}` failed", assert.name), assert.span.clone(), "does not hold");
            for leaf in assert.check.leaves() {
                diagnostic = match leaf {
                    Check::Always(i) => match findings.always_broken[*i] {
                        Some(at) => diagnostic.note("`always` is broken").note(trace(model, &graph, at)).note(describe(at)),
                        None => diagnostic.note("`always` holds in every state reached from `start`"),
                    },
                    Check::Sometimes(i) => match findings.sometimes_at[*i] {
                        Some(at) => diagnostic.note("`sometimes` holds").note(trace(model, &graph, at)),
                        None => diagnostic.note("`sometimes` never holds in a play from `start`"),
                    },
                    Check::Reachable(e) => match findings.ending_at[*e] {
                        Some(at) => diagnostic.note(format!("ending `{}` is reached", model.endings[*e].name)).note(trace(model, &graph, at)),
                        None => diagnostic.note(format!("ending `{}` is never reached", model.endings[*e].name)),
                    },
                    Check::Fires(s) => match findings.fired[*s] {
                        Some((at, rule)) => diagnostic
                            .note(format!("rule `{}` fires", model.schemas[*s].name))
                            .note(format!("{} -> {}", trace(model, &graph, at), model.rule_label(rule))),
                        None => diagnostic.note(format!("rule `{}` never fires in a play from `start`", model.schemas[*s].name)),
                    },
                    _ => diagnostic,
                };
            }

            diagnostics.push(diagnostic);
        }
    }

    // One report per written effect, not per grounded rule instance.
    let mut reported = HashSet::new();
    for (rule, hit) in findings.range_hits.iter().enumerate() {
        let Some((at, error)) = hit else {
            continue;
        };

        if !reported.insert((model.rules[rule].schema, error.span.start)) {
            continue;
        }

        diagnostics.push(error.diagnostic(model).note(format!("{} -> {}", trace(model, &graph, *at), model.rule_label(rule))).note(describe(*at)));
    }

    if !graph.truncated {
        for (index, (ending, at)) in model.endings.iter().zip(&findings.ending_at).enumerate() {
            if at.is_none() && !asserted_endings.contains(&index) {
                diagnostics.push(Diagnostic::error(format!("ending `{}` is unreachable", ending.name), ending.span.clone(), "no play from `start` reaches this ending"));
                diagnostics.extend(explain_unreachable(model, &graph, &findings.ends_from_start, index));
            }
        }

        for (index, (schema, applied)) in model.schemas.iter().zip(&findings.applied).enumerate() {
            if applied.is_none() && !asserted_rules.contains(&index) {
                diagnostics.push(Diagnostic::warning(format!("rule `{}` never fires", schema.name), schema.span.clone(), "its condition never holds"));
            }
        }
    }

    diagnostics.extend(unread(model));
    if !graph.truncated {
        diagnostics.extend(counter_cost(model, &graph));
    }

    let reached: Vec<usize> = (0..model.endings.len()).filter(|&e| findings.ending_at[e].is_some()).collect();
    let summary = Summary {
        states: graph.states.len(),
        reached: reached.iter().map(|&e| model.endings[e].name.clone()).collect(),
        end_states: reached.iter().map(|&e| findings.end_states[e].len()).collect(),
    };

    Ok((diagnostics, summary))
}

// Below this many states a search is fast whatever splits it.
const COSTLY_STATES: usize = if cfg!(test) { 100_000 } else { 1_000_000 };
// Hidden counters that multiply the states by at least this much are worth a hint.
const COSTLY_FACTOR: f64 = 4.0;

// Rule counters (`limit`, `offer`) that split one declared state into many.
// Worth knowing, because a model that does not need how often a rule fired can drop the `limit` and check far faster.
fn counter_cost(model: &Model, graph: &Graph) -> Option<Diagnostic> {
    let distinct_without = |skip: &dyn Fn(usize) -> bool| {
        let hash = |state: State| {
            let mut hasher = FxHasher::default();
            for (variable, value) in state[1..].iter().enumerate() {
                if !skip(variable) {
                    hasher.write_i64(*value);
                }
            }

            hasher.write_i64(state[0]);
            hasher.finish()
        };

        // Sorted instead of put in a set, which would take several times the memory.
        let mut seen: Vec<u64> = Vec::with_capacity(graph.states.len());
        seen.extend(graph.states.iter().map(hash));
        seen.sort_unstable();
        seen.dedup();
        seen.len()
    };

    let states = graph.states.len();
    if states < COSTLY_STATES || !model.variables.iter().any(|v| v.hidden) {
        return None;
    }

    let visible = distinct_without(&|v| model.variables[v].hidden);
    let factor = states as f64 / visible as f64;
    if factor < COSTLY_FACTOR {
        return None;
    }

    // How much each rule's counters alone split the states, worst first; a hidden counter's declaration is its rule.
    let mut rules: Vec<&Span> = model.variables.iter().filter(|v| v.hidden).map(|v| &v.declaration).collect();
    rules.dedup();
    let mut costs: Vec<(f64, &Span)> = rules
        .into_iter()
        .map(|rule| (states as f64 / distinct_without(&|v| model.variables[v].declaration == *rule) as f64, rule))
        .filter(|(cost, _)| *cost > 1.0)
        .collect();
    costs.sort_by(|a, b| b.0.total_cmp(&a.0));
    let (_, worst) = *costs.first()?;

    let mut diagnostic = Diagnostic::hint(
        format!("rule counters multiply the states by {factor:.0}x ({visible} declared states, {states} in all)"),
        worst.clone(),
        "its `limit` splits the states the most",
    );
    for (cost, rule) in costs.iter().take(5) {
        let name = model.schemas.iter().find(|s| s.span == **rule).map_or("?", |s| s.name.as_str());
        diagnostic = diagnostic.note(format!("`{name}` alone: x{cost:.1}"));
    }

    Some(diagnostic.note("states that differ only in how often a rule fired are searched apart; if no check needs that, drop the `limit`"))
}

fn count_number(n: &Number, read: &mut [usize]) {
    match n {
        Number::Constant(_) => {}
        Number::Variable(v) => {
            if let Some(count) = read.get_mut(*v) {
                *count += 1;
            }
        }
        Number::Sum(terms) => terms.iter().for_each(|(_, t)| count_number(t, read)),
        Number::Count(conditions) => conditions.iter().for_each(|c| count_condition(c, read)),
    }
}

fn count_condition(c: &Condition, read: &mut [usize]) {
    match c {
        Condition::Constant(_) | Condition::Stage(..) => {}
        Condition::Compare(left, _, right) => {
            count_number(left, read);
            count_number(right, read);
        }
        Condition::Not(inner) => count_condition(inner, read),
        Condition::And(parts) | Condition::Or(parts) => parts.iter().for_each(|p| count_condition(p, read)),
    }
}

fn count_changes(list: &[Change], read: &mut [usize]) {
    for change in list {
        match change {
            Change::Add { amount: n, .. } | Change::Set { value: n, .. } => count_number(n, read),
            Change::Move(_) => {}
            Change::If(c, then, otherwise) => {
                count_condition(c, read);
                count_changes(then, read);
                count_changes(otherwise, read);
            }
        }
    }
}

// How often each variable is read by rules, endings and asserts.
fn reads(model: &Model) -> Vec<usize> {
    let mut read = vec![0; model.variables.len()];
    for rule in &model.rules {
        count_condition(&rule.condition, &mut read);
        count_changes(&rule.changes, &mut read);
    }

    for c in model.endings.iter().map(|e| &e.condition).chain(&model.always).chain(&model.sometimes) {
        count_condition(c, &mut read);
    }

    read
}

// Variables that nothing reads: no condition, effect amount, ending or assert looks at them.
fn unread(model: &Model) -> Vec<Diagnostic> {
    let read: Vec<bool> = reads(model).into_iter().map(|n| n > 0).collect();

    // An indexed declaration counts as read if any of its instances is.
    let mut read_declarations = HashSet::new();
    for (variable, read) in model.variables.iter().zip(&read) {
        if *read {
            read_declarations.insert(variable.declaration.start);
        }
    }

    let mut reported = HashSet::new();
    let mut out = Vec::new();
    for variable in model.variables.iter().filter(|v| !v.hidden) {
        let span = variable.declaration.clone();
        if read_declarations.contains(&span.start) || !reported.insert(span.start) {
            continue;
        }

        // The example condition holds once the first instance leaves its start value, so it type checks for every kind.
        let (name, instance) = (variable.name.split('[').next().unwrap_or(&variable.name), &variable.name);
        let changed = match variable.kind {
            ValueKind::Bool if variable.initial == 1 => format!("!{instance}"),
            ValueKind::Bool => instance.clone(),
            _ => format!("{instance} != {}", model.format(variable.kind, variable.initial)),
        };

        out.push(Diagnostic::warning(format!("`{name}` is never read"), span, "no condition, ending or assert reads it")
            .note(format!("read it in an `assert`, for example `assert {name}_can_change: sometimes({changed})`, or remove it")));
    }

    out
}

// Why an ending is never reached: an earlier ending wins, a part never holds, or the parts never hold together.
fn explain_unreachable(model: &Model, graph: &Graph, ends: &[usize], ending: usize) -> Vec<Diagnostic> {
    let target = &model.endings[ending];
    if ends.is_empty() {
        return vec![Diagnostic::information("no play from `start` ever ends", target.span.clone(), "nothing to reach")];
    }

    let holds_at = |state: usize| target.condition.evaluate(&graph.states.get(state));
    if let Some(&shadowed) = ends.iter().find(|&&s| holds_at(s)) {
        let winner = model.ending(&graph.states.get(shadowed)).unwrap_or(ending);
        return vec![
            Diagnostic::hint(format!("ending `{}` always matches first", model.endings[winner].name), model.endings[winner].span.clone(), "earlier ending")
                .note(format!("move `{}` above it, or narrow its condition", target.name)),
        ];
    }

    if target.parts.is_empty() {
        return vec![Diagnostic::information("its condition never holds when a play from `start` ends", target.span.clone(), "never true at an end of play")];
    }

    let never: Vec<Diagnostic> = target
        .parts
        .iter()
        .filter(|(_, part)| !ends.iter().any(|&s| part.evaluate(&graph.states.get(s))))
        .map(|(span, _)| Diagnostic::information("this part never holds when a play from `start` ends", span.clone(), "never true at an end of play"))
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
fn endless(edges: &Edges, terminal: &[bool]) -> Result<Option<usize>, ()> {
    let may = edges.can_stop(terminal, false);
    if edges.to.iter().any(|to| to & SURE == 0) && may != edges.can_stop(terminal, true) {
        return Err(());
    }

    Ok(may.iter().position(|&stops| !stops))
}
