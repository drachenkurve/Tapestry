use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::hash::Hasher;
use std::time::{Duration, Instant};

use crate::diagnostic::Diagnostic;
use crate::memory;
use crate::model::{Assert, Change, Check, Code, Fault, Goal, Model, Part, Rule, State, StepBuffers, ValueKind};
use crate::profile::{self, Judged};
use crate::report::Report;
use crate::search::{Choices, Graph, Search, Stop, Visit, explore, forget, on_threads, real_state};
use crate::slim::slim;
use crate::store::{Bits, FxHasher, SHARDS, States, held};
use crate::syntax::{Arithmetic, Span};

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

// The distinct edges of the search, grouped by the state they leave.
#[derive(Default)]
struct Edges {
    // Where the edges of each group of states start in `to`.
    start: Vec<usize>,
    // How many edges each state has: at most one to every state, so 32 bits hold it.
    count: Vec<u32>,
    // The state an edge leads to, with `SURE` set when it exists for every real state behind the abstract one.
    // An array holds at most 2^63 - 1 bytes, which is 2^61 - 1 edges.
    to: Vec<u32>,
}

const SURE: u32 = 1 << 31;
// States gone through between two questions whether to go on.
const BLOCK: usize = 1 << 16;
// Witnesses replayed between two such questions.
const WITNESSES: usize = 1 << 10;
// States that share one place in `Edges::start`; the counts before a state in its group are added up to find its own.
const GROUP: usize = 16;
// From here on, sorting the edges of a state is faster than comparing each with the others.
const MANY_CHOICES: usize = 32;

impl Edges {
    // The edges of the next state.
    fn add(&mut self, choices: &Choices) {
        let first = self.to.len();
        let edges = choices.iter().filter_map(|(_, sure, next)| next.as_ref().ok().map(|&next| (next as u32, if *sure { SURE } else { 0 })));
        // Many rules can lead to the same next state; the loop check needs each pair once, sure if any of them is.
        if choices.len() > MANY_CHOICES {
            let mut different: Vec<u32> = edges.map(|(next, sure)| next | sure).collect();
            different.dedup();
            different.sort_unstable_by_key(|to| (to & !SURE, to & SURE == 0));
            different.dedup_by_key(|to| *to & !SURE);
            self.to.extend(different);
            self.finish(first);
            return;
        }

        for (next, sure) in edges {
            match self.to[first..].iter_mut().find(|to| **to & !SURE == next) {
                Some(to) => *to |= sure,
                None => self.to.push(next | sure),
            }
        }

        self.finish(first);
    }

    // The next state has the edges from `first` on.
    fn finish(&mut self, first: usize) {
        self.push(first, (self.to.len() - first) as u32);
    }

    fn push(&mut self, first: usize, count: u32) {
        if self.count.len().is_multiple_of(GROUP) {
            self.start.push(first);
        }

        self.count.push(count);
    }

    // Adds the edges of the states after these.
    fn join(&mut self, later: &Edges) {
        let mut first = self.to.len();
        self.to.extend_from_slice(&later.to);
        for &count in &later.count {
            self.push(first, count);
            first += count as usize;
        }
    }

    fn of(&self, state: usize) -> &[u32] {
        let group = state / GROUP;
        let start = self.start[group] + self.count[group * GROUP..state].iter().map(|&count| count as usize).sum::<usize>();
        &self.to[start..start + self.count[state] as usize]
    }

    // Which states can reach a terminal one, by any edge or only by sure ones.
    // What it gives once `stop` calls it off means nothing; the caller asks too.
    fn can_stop(&self, terminal: &[bool], only_sure: bool, stop: &Stop) -> Vec<bool> {
        let follows = |to: u32| !only_sure || to & SURE != 0;
        let mut can_stop = terminal.to_vec();
        // Most edges lead to a state found later, so one pass from the back settles nearly every story.
        for state in (0..terminal.len()).rev() {
            if state.is_multiple_of(BLOCK) && stop(0) {
                return can_stop;
            }

            can_stop[state] = can_stop[state] || self.of(state).iter().any(|&to| follows(to) && can_stop[(to & !SURE) as usize]);
        }

        if can_stop.iter().all(|&stops| stops) {
            return can_stop;
        }

        // The rest needs the edges by the state they lead to.
        let Some((start, back)) = self.back(terminal.len(), follows, stop) else {
            return can_stop;
        };

        let mut queue: Vec<usize> = (0..terminal.len()).filter(|&i| can_stop[i]).collect();
        let mut done = 0usize;
        while let Some(state) = queue.pop() {
            done += 1;
            if done.is_multiple_of(BLOCK) && stop(0) {
                return can_stop;
            }

            for &previous in &back[start[state]..start[state + 1]] {
                if !can_stop[previous as usize] {
                    can_stop[previous as usize] = true;
                    queue.push(previous as usize);
                }
            }
        }

        can_stop
    }

    // The states each edge comes from, by the state it leads to: those of state `s` are `back[start[s]..start[s + 1]]`.
    // None once `stop` calls it off.
    fn back(&self, states: usize, follows: impl Fn(u32) -> bool, stop: &Stop) -> Option<(Vec<usize>, Vec<u32>)> {
        // First where those of each state end; every one put in place moves that back, down to where they start.
        let mut start = vec![0usize; states + 1];
        for from in 0..states {
            if from.is_multiple_of(BLOCK) && stop(0) {
                return None;
            }

            self.of(from).iter().filter(|to| follows(**to)).for_each(|to| start[(to & !SURE) as usize] += 1);
        }

        for i in 0..states {
            start[i + 1] += start[i];
        }

        let mut back = vec![0u32; start[states]];
        for from in 0..states {
            if from.is_multiple_of(BLOCK) && stop(0) {
                return None;
            }

            for to in self.of(from).iter().filter(|to| follows(**to)) {
                let place = &mut start[(to & !SURE) as usize];
                *place -= 1;
                back[*place] = from as u32;
            }
        }

        Some((start, back))
    }

    // Which states every play from them takes to a target, without ending or going around forever on the way.
    // What it gives once `stop` calls it off means nothing; the caller asks too.
    fn inevitable(&self, target: &[bool], stop: &Stop) -> Vec<bool> {
        let mut inevitable = target.to_vec();
        let Some((start, back)) = self.back(target.len(), |_| true, stop) else {
            return inevitable;
        };

        // How many edges of each state still lead to one not known to get there; at 0 it gets there too.
        let mut left = self.count.clone();
        let mut queue: Vec<usize> = (0..target.len()).filter(|&i| target[i]).collect();
        let mut done = 0usize;
        while let Some(state) = queue.pop() {
            done += 1;
            if done.is_multiple_of(BLOCK) && stop(0) {
                return inevitable;
            }

            for &previous in &back[start[state]..start[state + 1]] {
                let previous = previous as usize;
                if !inevitable[previous] {
                    left[previous] -= 1;
                    if left[previous] == 0 {
                        inevitable[previous] = true;
                        queue.push(previous);
                    }
                }
            }
        }

        inevitable
    }
}

// The shortest way from a state through states that do not get to a target, to one where the play ends.
// Without one, every such state has a next one like it, so the way goes on until it comes back to a state on it; the flag says which.
fn missed_way(edges: &Edges, inevitable: &[bool], from: usize) -> (Vec<usize>, bool) {
    let mut parent = HashMap::from([(from, from)]);
    let mut queue = VecDeque::from([from]);
    let next = |state: usize| edges.of(state).iter().map(|&to| (to & !SURE) as usize).filter(|&to| !inevitable[to]).collect::<Vec<usize>>();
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

// The rules that go from state to state along a way of the search, found by playing each one from the real state of its first.
fn rules_of(model: &Model, search: &Search, graph: &Graph, mut real: State, way: &[usize]) -> Vec<usize> {
    let mut rules = Vec::new();
    for pair in way.windows(2) {
        let wanted = graph.states.get(pair[1]);
        let found = (0..model.rules.len()).find_map(|rule| {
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

// The first fault of each place, with the state where it came up.
type Faults = Vec<(usize, Box<Fault>)>;

struct Findings<'a> {
    model: &'a Model,
    // The variables the endings read.
    told_apart: &'a [usize],
    edges: Edges,
    dead_end: Option<usize>,
    ending_at: Vec<Option<usize>>,
    // Different end states from `start` per ending, told apart only by what the endings read.
    end_states: Vec<Option<States>>,
    // First state from `start` that breaks each `invariably`, and that satisfies each `possibly`.
    invariably_broken: Vec<Option<usize>>,
    possibly_at: Vec<Option<usize>>,
    // First state from `start` where a rule schema fires, and the rule instance.
    fired: Vec<Option<(usize, usize)>>,
    // First state from `start` where each watched rule instance fires.
    fired_instance: Vec<Option<usize>>,
    faults: Vec<Option<(usize, Box<Fault>)>>,
    // The same for endings and their prints, by where it is written.
    judging_faults: BTreeMap<usize, (usize, Box<Fault>)>,
    // The faults of each `invariably` and `possibly` condition, the first of each place.
    // One is kept only if no state before it settled the condition, as when one thread goes through the states in order.
    condition_faults: [Vec<Faults>; 2],
    report: Report,
    // First state from `start` where a rule schema applies, the rule instance, and whether it stays in range.
    applied: Vec<Option<(usize, usize, bool)>>,
    terminal: Vec<bool>,
    // The rules left open where some real state behind an abstract one might stop while it cannot tell; the mask is too coarse there.
    unsure: HashSet<usize>,
    // The `invariably` and `possibly` conditions that ask what is still ahead; they are judged after the search.
    later: [Vec<bool>; 2],
    // How many states come from `start`, which have the first numbers.
    from_start: usize,
    // For each goal of `Model::ahead`, the states from `start` that are there, each with whether every real state behind it is.
    goals: Vec<Vec<(usize, bool)>>,
    // States from `start` where the play is over, whatever ending they reach.
    ends_from_start: Vec<usize>,
    // For each goal of `Model::ahead` that is an `inevitably` not met from `start`, the way of a play that misses it, and whether that play ends.
    missed: Vec<Option<(Vec<usize>, bool)>>,
    // For each goal that is an `inevitably`, the states that get there, for what is shown when an assert breaks it inside `invariably`.
    inevitable: Vec<Option<Vec<bool>>>,
}

impl<'a> Findings<'a> {
    // The bytes of what grows with the states: the edges and what is known of each state.
    fn bytes(&self) -> (usize, usize) {
        let edges = held(&self.edges.start) + held(&self.edges.count) + held(&self.edges.to);
        let goals = held(&self.goals) + self.goals.iter().map(held).sum::<usize>();
        let ends = self.end_states.iter().flatten().map(|states| states.bytes().0 + states.bytes().1).sum::<usize>();
        (edges, held(&self.terminal) + goals + held(&self.ends_from_start) + ends)
    }

    fn new(model: &'a Model, told_apart: &'a [usize]) -> Self {
        Findings {
            model,
            told_apart,
            edges: Edges::default(),
            dead_end: None,
            ending_at: vec![None; model.endings.len()],
            end_states: model.endings.iter().map(|_| None).collect(),
            invariably_broken: vec![None; model.invariably.len()],
            possibly_at: vec![None; model.possibly.len()],
            fired: vec![None; model.schemas.len()],
            fired_instance: vec![None; model.watched.len()],
            faults: vec![None; model.rules.len()],
            judging_faults: BTreeMap::new(),
            condition_faults: [model.invariably.len(), model.possibly.len()].map(|count| vec![Vec::new(); count]),
            report: Report::default(),
            applied: vec![None; model.schemas.len()],
            terminal: Vec::new(),
            unsure: HashSet::new(),
            later: [&model.invariably, &model.possibly].map(|codes| codes.iter().map(|code| code.reads().any(|place| place >= model.variables.len())).collect()),
            from_start: 0,
            goals: vec![Vec::new(); model.ahead.len()],
            ends_from_start: Vec::new(),
            missed: vec![None; model.ahead.len()],
            inevitable: vec![None; model.ahead.len()],
        }
    }

    // The answer, or None after keeping why there is none.
    fn judge<T>(&mut self, at: usize, answer: Result<T, Box<Fault>>) -> Option<T> {
        answer.map_err(|fault| self.judging_faults.entry(fault.span.start).or_insert((at, fault))).ok()
    }

    // The same for condition `i` of the `invariably` (0) or `possibly` (1) conditions.
    fn judge_condition(&mut self, kind: usize, i: usize, at: usize, answer: Result<bool, Box<Fault>>) -> Option<bool> {
        answer.map_err(|fault| keep_fault(&mut self.condition_faults[kind][i], at, fault)).ok()
    }

    // Moves the faults of the conditions to the others, leaving out those after the state that settled each condition.
    fn settle_condition_faults(&mut self) {
        for (kind, settled) in [&self.invariably_broken, &self.possibly_at].into_iter().enumerate() {
            for (faults, settled) in self.condition_faults[kind].iter_mut().zip(settled) {
                for (at, fault) in faults.drain(..).filter(|(at, _)| settled.is_none_or(|settled| *at < settled)) {
                    let kept = self.judging_faults.entry(fault.span.start).or_insert((at, fault.clone()));
                    if at < kept.0 {
                        *kept = (at, fault);
                    }
                }
            }
        }
    }
}

impl Visit for Findings<'_> {
    fn visit(&mut self, at: usize, state: &State, choices: &Choices, from_start: bool, maybe_stop: bool) {
        let model = self.model;
        // A state whose every choice goes out of range is stuck, and that is reported as a range error.
        let stuck = choices.iter().all(|(_, _, next)| next.is_err());
        self.terminal.push(stuck);
        if maybe_stop {
            self.unsure.extend(choices.iter().filter(|(_, sure, _)| !sure).map(|(rule, ..)| *rule));
        }

        for (i, condition) in model.invariably.iter().enumerate() {
            if from_start && !self.later[0][i] && self.invariably_broken[i].is_none() && self.judge_condition(0, i, at, condition.holds(state)) == Some(false) {
                self.invariably_broken[i] = Some(at);
            }
        }

        for (i, condition) in model.possibly.iter().enumerate() {
            if from_start && !self.later[1][i] && self.possibly_at[i].is_none() && self.judge_condition(1, i, at, condition.holds(state)) == Some(true) {
                self.possibly_at[i] = Some(at);
            }
        }

        self.edges.add(choices);
        self.from_start += usize::from(from_start);
        for (goal, there) in model.ahead.iter().enumerate().filter(|_| from_start) {
            if let Goal::Inevitably(i) = *there
                && self.judge(at, model.inevitable[i].holds(state)) == Some(true)
            {
                self.goals[goal].push((at, true));
            }
        }

        for (goal, there) in model.ahead.iter().zip(&mut self.goals).filter(|_| from_start) {
            let fires = |rule: usize| !model.rules[rule].declines && matches!(*goal, Goal::Fires(schema) if schema == model.rules[rule].schema) || *goal == Goal::Instance(rule);
            let sure = choices.iter().filter(|(rule, _, next)| next.is_ok() && fires(*rule)).map(|(_, sure, _)| *sure).reduce(|a, b| a || b);
            there.extend(sure.map(|sure| (at, sure)));
        }

        for (rule, _, next) in choices {
            let schema = model.rules[*rule].schema;
            if from_start && !model.rules[*rule].declines {
                self.applied[schema].get_or_insert((at, *rule, next.is_ok()));
                if next.is_ok() {
                    self.fired[schema].get_or_insert((at, *rule));
                    if let Some(place) = model.rules[*rule].watched {
                        self.fired_instance[place].get_or_insert(at);
                    }
                }
            }

            if let Err(error) = next {
                self.faults[*rule].get_or_insert((at, error.clone()));
            }
        }

        if !choices.is_empty() {
            return;
        }

        // No rule applies: the play is over, so it must land on an ending.
        if from_start {
            self.ends_from_start.push(at);
        }

        let Some(ending) = self.judge(at, model.ending(state)) else {
            return;
        };

        match ending {
            Some(ending) if from_start => {
                let added = self.report.add(model, ending, state);
                self.judge(at, added);
                self.ending_at[ending].get_or_insert(at);
                for (_, there) in model.ahead.iter().zip(&mut self.goals).filter(|(goal, _)| **goal == Goal::Ending(ending)) {
                    there.push((at, true));
                }

                let shown = std::iter::once(state[0]).chain(self.told_apart.iter().map(|&v| state[v + 1])).collect();
                let mut packed = Vec::new();
                let states = self.end_states[ending].get_or_insert_with(|| States::of(model, self.told_apart.iter().copied()));
                states.pack(&shown, &mut packed);
                states.add(&packed);
            }
            // A play from a checkpoint is not counted, but what its ending prints is checked.
            Some(ending) => {
                self.judge(at, Report::check(model, ending, state));
            }
            None => {
                self.dead_end.get_or_insert(at);
            }
        }
    }

    fn edges(&self) -> usize {
        self.edges.to.len()
    }

    fn join(&mut self, later: Self) {
        // What was found first stays.
        fn first<T>(found: &mut Option<T>, later: Option<T>) {
            if found.is_none() {
                *found = later;
            }
        }

        fn firsts<T>(found: &mut [Option<T>], later: Vec<Option<T>>) {
            found.iter_mut().zip(later).for_each(|(found, later)| first(found, later));
        }

        self.edges.join(&later.edges);
        first(&mut self.dead_end, later.dead_end);
        firsts(&mut self.ending_at, later.ending_at);
        for (states, later) in self.end_states.iter_mut().zip(later.end_states) {
            match (states, later) {
                (Some(states), Some(later)) => states.join(&later),
                (states, Some(later)) => *states = Some(later),
                (_, None) => {}
            }
        }

        firsts(&mut self.invariably_broken, later.invariably_broken);
        firsts(&mut self.possibly_at, later.possibly_at);
        firsts(&mut self.fired, later.fired);
        firsts(&mut self.fired_instance, later.fired_instance);
        firsts(&mut self.faults, later.faults);
        later.judging_faults.into_iter().for_each(|(place, fault)| {
            self.judging_faults.entry(place).or_insert(fault);
        });
        for (kind, later) in later.condition_faults.into_iter().enumerate() {
            for (faults, later) in self.condition_faults[kind].iter_mut().zip(later) {
                later.into_iter().for_each(|(at, fault)| keep_fault(faults, at, fault));
            }
        }
        self.report.join(later.report);
        firsts(&mut self.applied, later.applied);
        self.terminal.extend(later.terminal);
        self.unsure.extend(later.unsure);
        self.ends_from_start.extend(later.ends_from_start);
        self.from_start += later.from_start;
        self.goals.iter_mut().zip(later.goals).for_each(|(there, later)| there.extend(later));
    }
}

// The search path to a state, with what the rules on it print.
pub fn trace(model: &Model, graph: &Graph, at: usize) -> String {
    trace_and(model, graph, at, None)
}

// The same with one more rule, which may fail.
fn trace_and(model: &Model, graph: &Graph, at: usize, last: Option<usize>) -> String {
    let (root, mut steps) = path(graph, at);
    steps.extend(last);
    trace_of(model, root, steps)
}

// Where `invariably` breaks because an `inevitably` inside it does not hold, how a play goes on from there without it.
fn missed_after(model: &Model, search: &Search, graph: &Graph, findings: &Findings, condition: usize, at: usize) -> Vec<String> {
    let reads: HashSet<usize> = model.invariably[condition].reads().collect();
    let mut notes = Vec::new();
    for (goal, inevitable) in findings.inevitable.iter().enumerate() {
        let Some(inevitable) = inevitable.as_ref().filter(|inevitable| reads.contains(&(model.variables.len() + goal)) && !inevitable[at]) else {
            continue;
        };

        let (way, ends) = missed_way(&findings.edges, inevitable, at);
        let rules = rules_of(model, search, graph, played(model, graph, at), &way);
        let then = if ends { "and then, without the condition of `inevitably`, until the play ends" } else { "and then, without the condition of `inevitably`, around forever" };
        let steps: Vec<String> = rules.iter().map(|&rule| model.rule_label(rule)).collect();
        notes.push(format!("{then}: {}", if steps.is_empty() { "nothing applies".to_string() } else { steps.join(" -> ") }));
    }

    notes
}

// The rules from a checkpoint on, with what they print.
fn trace_of(model: &Model, root: usize, steps: Vec<usize>) -> String {
    let checkpoint = &model.checkpoints[root];
    let mut out = if root == 0 {
        format!("trace: start `{}`", model.stages[checkpoint.state[0] as usize].name)
    } else {
        format!("trace: checkpoint `{}`", checkpoint.name)
    };

    let quote = |lines: Vec<String>| if lines.is_empty() { String::new() } else { format!(" (\"{}\")", lines.join("\", \"")) };
    out += &quote(checkpoint.printed.clone());
    let prints = steps.iter().any(|&rule| model.rules[rule].changes.iter().any(|change| matches!(change, Change::Print(_))));
    let mut state = prints.then(|| checkpoint.state.clone());
    let mut shown: Vec<String> = Vec::new();
    for rule in steps {
        shown.push(model.rule_label(rule) + &state.as_ref().map_or_else(String::new, |state| quote(model.printed(&model.rules[rule].changes, state))));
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
fn path(graph: &Graph, mut at: usize) -> (usize, Vec<usize>) {
    let mut rules = Vec::new();
    while let Some((previous, rule)) = graph.parent(at) {
        rules.push(rule);
        at = previous;
    }

    rules.reverse();
    (graph.checkpoint(at), rules)
}

// CEGAR: search first without the rule counters that only their own `limit` reads.
// Every finding the abstract search makes is replayed with real counters; a replay that fails brings the counters it needed back.
// Once nothing is masked, the search is the plain one, so the answer is always the same as without abstraction.
#[cfg(test)]
pub fn check(model: &Model, threads: usize, limit: usize, profile: bool) -> (Vec<Diagnostic>, Summary) {
    check_until(model, threads, limit, profile, &|_| false).unwrap_or_else(|| unreachable!("nobody calls it off"))
}

// After this many searches, each one brings back twice as many counters more, so there are never many.
const PATIENCE: u32 = 8;

// The same, or None if `stop` says so before it is done.
pub fn check_until(model: &Model, threads: usize, limit: usize, profile: bool, stop: &Stop) -> Option<(Vec<Diagnostic>, Summary)> {
    let slimmed = slim(model);
    let owners = counter_owners(&slimmed);
    let forgotten = forgotten_from(&slimmed);
    let mut mask: Vec<bool> = owners.iter().map(Option::is_some).collect();
    let mut searches = 0u32;
    let mut earlier = Duration::ZERO;
    loop {
        let search = Search { mask: &mask, forgotten: &forgotten, limit, threads, profile, stop };
        let started = Instant::now();
        let result = check_masked(model, &slimmed, &search, &owners);
        if stop(0) {
            return None;
        }

        match result {
            Ok((diagnostics, mut summary)) => {
                if let Some(profile) = &mut summary.profile {
                    *profile = format!("{:8.2} s  earlier searches ({searches})\n{profile}", earlier.as_secs_f64());
                }

                return Some((diagnostics, summary));
            }
            Err(_) if !mask.contains(&true) => unreachable!("with nothing masked every choice is sure and every state is real"),
            Err(needed) => {
                let before = mask.iter().filter(|&&m| m).count();
                needed.into_iter().for_each(|v| mask[v] = false);
                if mask.iter().filter(|&&m| m).count() == before {
                    mask.fill(false);
                }

                searches += 1;
                earlier += started.elapsed();
                let more = (1usize << searches.saturating_sub(PATIENCE).min(31)) - 1;
                mask.iter_mut().filter(|m| **m).take(more).for_each(|m| *m = false);
            }
        }
    }
}

// The search with nothing settled before it, masked or forgotten, on one thread; tests compare `check` with it.
#[cfg(test)]
pub fn check_unmasked(model: &Model) -> (Vec<Diagnostic>, Summary) {
    let nothing = vec![false; model.variables.len()];
    let search = Search { mask: &nothing, forgotten: &vec![Bits::default(); model.stages.len()], limit: crate::search::STATE_LIMIT, threads: 1, profile: false, stop: &|_| false };
    check_masked(model, model, &search, &vec![None; model.variables.len()]).unwrap_or_else(|_| unreachable!("nothing is masked"))
}

// For each stage, the variables that nothing reads from there on.
// Endings and asserts can look at any state, so what they read is never forgotten.
fn forgotten_from(model: &Model) -> Vec<Bits> {
    let mut everywhere = Bits::new(model.variables.len());
    mark(model, judging(model), &mut everywhere);
    let mut read = vec![everywhere; model.stages.len()];
    let mut next = vec![Vec::new(); model.stages.len()];
    for (at, stage) in model.stages.iter().enumerate() {
        for &rule in stage.rules.iter().chain(&stage.fallback) {
            let rule = &model.rules[rule];
            mark(model, rule_codes(rule, false), &mut read[at]);
            if let Some((counter, _)) = rule.limit {
                read[at].insert(counter);
            }

            for change in &rule.changes {
                match change {
                    // Whether the result stays in range depends on the old value, unless it is clamped.
                    // Only of a sum does that make the old value matter no more: the rest can also fail at 0.
                    Change::Update { variable, arithmetic, .. } if *arithmetic != Arithmetic::Add || !model.variables[*variable].clamp => read[at].insert(*variable),
                    Change::Move(stage) if *stage != at => next[at].push(*stage),
                    _ => {}
                }
            }
        }
    }

    next.iter_mut().for_each(|next| {
        next.sort_unstable();
        next.dedup();
    });

    // What a later stage reads is still needed here. Only stages that lead back to earlier ones need more than one round.
    let order = later_first(&next);
    let mut settled = false;
    while !settled {
        settled = true;
        for &at in &order {
            let mut here = std::mem::take(&mut read[at]);
            for &later in &next[at] {
                settled &= !here.join(&read[later]);
            }

            read[at] = here;
        }
    }

    read.into_iter().map(|read| read.others(model.variables.len())).collect()
}

// Every stage, after the ones it leads to wherever they do not lead back to it.
fn later_first(next: &[Vec<usize>]) -> Vec<usize> {
    let mut order = Vec::new();
    let mut seen = vec![false; next.len()];
    for first in 0..next.len() {
        // Stages on the way, and how many of the ones each leads to are done.
        let mut open = if std::mem::replace(&mut seen[first], true) { Vec::new() } else { vec![(first, 0)] };
        while let Some((at, done)) = open.last_mut() {
            let Some(&later) = next[*at].get(*done) else {
                order.push(*at);
                open.pop();
                continue;
            };

            *done += 1;
            if !std::mem::replace(&mut seen[later], true) {
                open.push((later, 0));
            }
        }
    }

    order
}

// For each variable, the rule whose `limit` counts with it, if any.
fn counter_owners(model: &Model) -> Vec<Option<usize>> {
    let mut owners = vec![None; model.variables.len()];
    for (index, rule) in model.rules.iter().enumerate() {
        if let Some((counter, _)) = rule.limit {
            owners[counter] = Some(index);
        }
    }

    owners
}

// The masked counters that the `limit` of any of these rules reads.
fn counters_of(mask: &[bool], owners: &[Option<usize>], rules: &HashSet<usize>) -> Vec<usize> {
    (0..owners.len()).filter(|&v| mask[v] && owners[v].is_some_and(|rule| rules.contains(&rule))).collect()
}

// Counters behind the choices of an abstract state that it could not decide.
fn undecided(model: &Model, mask: &[bool], owners: &[Option<usize>], state: &State) -> Vec<usize> {
    let masked: Vec<usize> = (0..mask.len()).filter(|&v| mask[v]).collect();
    let mut unsure = HashSet::new();
    model.each_step(state, mask, &masked, &[], &mut StepBuffers::default(), |rule, sure, _, _| {
        if !sure {
            unsure.insert(rule);
        }
    });
    let counters = counters_of(mask, owners, &unsure);
    if !counters.is_empty() {
        return counters;
    }

    // A rule that failed although the abstract state was sure about it: keep every counter of this stage.
    let stage = &model.stages[state[0] as usize];
    counters_of(mask, owners, &stage.rules.iter().chain(&stage.fallback).copied().collect())
}

// Judges the conditions that ask whether a play can still get somewhere, in every state from `start`.
// False if the abstract search cannot tell.
// Also false once the search is called off.
fn look_ahead(model: &Model, graph: &Graph, findings: &mut Findings, search: &Search) -> bool {
    let threads = search.threads;
    let (count, states) = (findings.from_start, graph.states.len());
    let abstracted = findings.edges.to.iter().any(|to| to & SURE == 0);
    let mut ahead = Vec::with_capacity(model.ahead.len());
    for (goal, there) in model.ahead.iter().zip(&findings.goals) {
        if (search.stop)(0) {
            return false;
        }

        // Every play is about the real edges: an abstract state could have more or fewer.
        if let Goal::Inevitably(_) = goal {
            if abstracted {
                return false;
            }

            let mut target = vec![false; states];
            there.iter().for_each(|&(at, _)| target[at] = true);
            ahead.push(findings.edges.inevitable(&target, search.stop));
            continue;
        }

        let reaches = |only_sure: bool| {
            let mut goal = vec![false; states];
            there.iter().filter(|(_, sure)| *sure || !only_sure).for_each(|&(at, _)| goal[at] = true);
            findings.edges.can_stop(&goal, only_sure, search.stop)
        };
        let may = reaches(false);
        if (abstracted || there.iter().any(|(_, sure)| !sure)) && may[..count] != reaches(true)[..count] {
            return false;
        }

        ahead.push(may);
    }

    for (at, inevitable) in ahead.iter().enumerate().filter(|(at, _)| matches!(model.ahead[*at], Goal::Inevitably(_))) {
        if count > 0 && !inevitable[0] {
            findings.missed[at] = Some(missed_way(&findings.edges, inevitable, 0));
        }

        findings.inevitable[at] = Some(inevitable.clone());
    }

    // The states go by in blocks, each shared out among the threads, and between blocks it asks whether to go on.
    let codes = [&model.invariably, &model.possibly];
    // No more threads than the search itself uses, and none without a block of states to judge.
    let threads = threads.min(SHARDS).min(count.div_ceil(BLOCK)).max(1);
    let mut shares: Vec<Share> = (0..threads).map(|_| Share { range: 0..0, hits: codes.map(|codes| vec![None; codes.len()]), faults: Vec::new() }).collect();
    let later = &findings.later;
    for block in (0..count).step_by(BLOCK * shares.len()) {
        if (search.stop)(0) {
            return false;
        }

        let end = (block + BLOCK * shares.len()).min(count);
        let each = (end - block).div_ceil(shares.len()).max(1);
        for (i, share) in shares.iter_mut().enumerate() {
            share.range = (block + i * each).min(end)..(block + (i + 1) * each).min(end);
        }

        look_ahead_block(&mut shares, graph, &ahead, codes, later);
    }

    // Each share has the first state of its own; the first of all is the least.
    for share in shares {
        for (found, hits) in [&mut findings.invariably_broken, &mut findings.possibly_at].into_iter().zip(share.hits) {
            found.iter_mut().zip(hits).for_each(|(found, hit)| *found = match (*found, hit) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            });
        }

        for (kind, i, at, fault) in share.faults {
            keep_fault(&mut findings.condition_faults[kind][i], at, fault);
        }
    }

    true
}

// The first state where each condition comes out so that it decides, and what failed on the way.
#[derive(Default)]
struct Share {
    range: std::ops::Range<usize>,
    hits: [Vec<Option<usize>>; 2],
    faults: Vec<(usize, usize, usize, Box<Fault>)>,
}

// Judges one block of states, each share on a thread of its own.
fn look_ahead_block(shares: &mut [Share], graph: &Graph, ahead: &[Vec<bool>], codes: [&Vec<Code>; 2], later: &[Vec<bool>; 2]) {
    on_threads(shares, |_, share| {
        let mut state = State::new();
        for at in share.range.clone() {
            graph.states.read(at, &mut state);
            state.extend(ahead.iter().map(|ahead| i64::from(ahead[at])));
            for (kind, codes) in codes.iter().enumerate() {
                for (i, code) in codes.iter().enumerate().filter(|(i, _)| later[kind][*i]) {
                    if share.hits[kind][i].is_some() {
                        continue;
                    }

                    match code.holds(&state) {
                        // `invariably` is decided by a state where it does not hold, `possibly` by one where it does.
                        Ok(holds) if holds == (kind == 1) => share.hits[kind][i] = Some(at),
                        Ok(_) => {}
                        Err(fault) if share.faults.iter().any(|(k, c, _, known)| (*k, *c) == (kind, i) && known.span == fault.span) => {}
                        Err(fault) => share.faults.push((kind, i, at, fault)),
                    }
                }
            }
        }
    });
}

// Keeps the first fault of each place.
fn keep_fault(faults: &mut Faults, at: usize, fault: Box<Fault>) {
    match faults.iter_mut().find(|(_, known)| known.span == fault.span) {
        Some(known) if at < known.0 => *known = (at, fault),
        Some(_) => {}
        None => faults.push((at, fault)),
    }
}

// The state at the end of the search path to `at`, with the values the search forgot, for showing it.
fn played(model: &Model, graph: &Graph, at: usize) -> State {
    let (root, rules) = path(graph, at);
    rules.iter().fold(model.checkpoints[root].state.clone(), |state, &rule| match model.step(&state, rule) {
        Some(Ok(next)) => next,
        _ => unreachable!("every step of a search path can be played"),
    })
}

// Checks for real that `rule` applies in the real state behind abstract state `at`, and goes through or fails.
// Every abstract state already has a real one behind it, so reaching it needs no check.
fn witness(model: &Model, graph: &Graph, mask: &[bool], owners: &[Option<usize>], at: usize, rule: usize, in_range: bool) -> Result<(), Vec<usize>> {
    let masked: Vec<usize> = (0..mask.len()).filter(|&v| mask[v]).collect();
    match model.step(&real_state(graph, &masked, at), rule) {
        Some(next) if next.is_ok() == in_range => Ok(()),
        _ => Err(undecided(model, mask, owners, &graph.states.get(at))),
    }
}

// `whole` is the story as it is written, for what is said about it; `model` is the one to search.
fn check_masked(whole: &Model, model: &Model, search: &Search, owners: &[Option<usize>]) -> Result<(Vec<Diagnostic>, Summary), Vec<usize>> {
    let mask = search.mask;
    let mut ending_reads = Bits::new(model.variables.len());
    mark(model, model.endings.iter().map(|e| &e.condition), &mut ending_reads);
    let told_apart: Vec<usize> = ending_reads.iter().collect();
    let (mut graph, mut findings) = explore(model, search, || Findings::new(model, &told_apart));
    // What comes after the search takes long in a large one too, so it asks between its parts whether to go on.
    // Whatever it gives back then is dropped: the caller asks too.
    let called_off = || (search.stop)(0);
    if called_off() {
        return Err(Vec::new());
    }

    // Judging what is still reachable needs, for each goal, two flags per state, and the edges turned around.
    let goals = model.ahead.len();
    let after = graph.states.len() * (2 * goals + 24) + findings.edges.to.len() * 4;
    // Finding endless loops turns the edges around as well, so this is needed without goals too.
    if graph.truncated.is_none() && memory::available() < after {
        graph.truncated = Some(format!("memory ran short after {} states, before judging what is still reachable", graph.states.len()));
    }

    let complete = graph.truncated.is_none() && graph.undecided.is_none();
    let endless_at = if complete { endless(&findings.edges, &findings.terminal, search.stop) } else { Ok(None) };

    // The abstract search over-approximates: what it rules out is ruled out.
    // What it finds is real: every abstract state has a real one behind it, and a rule that fires is checked there.
    // With nothing masked none of this can fail.
    // Everything one search finds missing comes back at once, so that few searches are needed.
    if graph.undecided.is_some() || !findings.unsure.is_empty() {
        let mut needed = counters_of(mask, owners, &findings.unsure);
        needed.extend(graph.undecided.iter().flat_map(|&at| undecided(model, mask, owners, &graph.states.get(at))));
        return Err(needed);
    }

    if endless_at.is_err() {
        return Err((0..mask.len()).filter(|&v| mask[v]).collect());
    }

    if called_off() {
        return Err(Vec::new());
    }

    if complete && !model.ahead.is_empty() && !look_ahead(model, &graph, &mut findings, search) {
        return Err((0..mask.len()).filter(|&v| mask[v]).collect());
    }

    let applied = findings.applied.iter().flatten().map(|&(at, rule, in_range)| (at, rule, in_range));
    let fired = findings.fired.iter().flatten().map(|&(at, rule)| (at, rule, true));
    let instances = findings.fired_instance.iter().zip(&model.watched).filter_map(|(at, &rule)| at.map(|at| (at, rule, true)));
    let faults = findings.faults.iter().enumerate().filter_map(|(rule, hit)| hit.as_ref().map(|(at, _)| (*at, rule, false)));
    let failed: Vec<Vec<usize>> = applied
        .chain(fired)
        .chain(instances)
        .chain(faults)
        // Asking costs a turn in the editor, so it asks once for many witnesses.
        .enumerate()
        .take_while(|(i, _)| !i.is_multiple_of(WITNESSES) || !called_off())
        .map(|(_, witness)| witness)
        .filter_map(|(at, rule, in_range)| witness(model, &graph, mask, owners, at, rule, in_range).err())
        .collect();
    if !failed.is_empty() {
        return Err(failed.concat());
    }

    let endless_at = endless_at.unwrap_or(None);
    let mut diagnostics = Vec::new();
    if let Some(stopped) = &graph.truncated {
        diagnostics.push(Diagnostic::error(stopped, 0..0, "search stopped")
            .note("narrow int ranges or split the story into smaller files"));
    }

    let describe = |at: usize| format!("state: {}", whole.describe_changed(&played(whole, &graph, at)));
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
    // Names inside `invariably` and `possibly` conditions are the goals of `Model::ahead`.
    let (mut asserted_rules, mut asserted_endings) = (HashSet::new(), HashSet::new());
    let leaves = model.asserts.iter().flat_map(|assert| &assert.checks).filter_map(|leaf| match leaf {
        Check::Fires(schema) => Some(Goal::Fires(*schema)),
        Check::Reaches(ending) => Some(Goal::Ending(*ending)),
        Check::Instance(place) => Some(Goal::Instance(model.watched[*place])),
        _ => None,
    });
    for goal in leaves.chain(model.ahead.iter().copied()) {
        match goal {
            Goal::Fires(schema) => {
                asserted_rules.insert(schema);
            }
            Goal::Instance(rule) => {
                asserted_rules.insert(model.rules[rule].schema);
            }
            Goal::Ending(ending) => {
                asserted_endings.insert(ending);
            }
            Goal::Inevitably(_) => {}
        }
    }

    if graph.truncated.is_none() {
        for assert in &model.asserts {
            let holds = |leaf: &Check| match leaf {
                Check::Invariably(i) => findings.invariably_broken[*i].is_none(),
                Check::Possibly(i) => findings.possibly_at[*i].is_some(),
                Check::Reaches(e) => findings.ending_at[*e].is_some(),
                Check::Fires(s) => findings.fired[*s].is_some(),
                Check::Instance(place) => findings.fired_instance[*place].is_some(),
                Check::Inevitably(goal) => findings.missed[*goal].is_none(),
                _ => unreachable!(),
            };

            if assert.evaluate(holds) {
                continue;
            }

            let mut diagnostic = Diagnostic::error(format!("assert `{}` failed", assert.name), assert.span.clone(), "does not hold");
            for leaf in &assert.checks {
                diagnostic = match leaf {
                    Check::Invariably(i) => match findings.invariably_broken[*i] {
                        Some(at) => {
                            let diagnostic = diagnostic.note("`invariably` is broken").note(trace(model, &graph, at)).note(describe(at));
                            missed_after(model, search, &graph, &findings, *i, at).into_iter().fold(diagnostic, Diagnostic::note)
                        }
                        None => diagnostic.note("`invariably` holds in every state reached from `start`"),
                    },
                    Check::Possibly(i) => match findings.possibly_at[*i] {
                        Some(at) => diagnostic.note("`possibly` holds").note(trace(model, &graph, at)),
                        None => diagnostic.note("`possibly` never holds in a play from `start`"),
                    },
                    Check::Reaches(e) => match findings.ending_at[*e] {
                        Some(at) => diagnostic.note(format!("ending `{}` is reached", model.endings[*e].name)).note(trace(model, &graph, at)),
                        None => diagnostic.note(format!("ending `{}` is never reached", model.endings[*e].name)),
                    },
                    Check::Fires(s) => match findings.fired[*s] {
                        Some((at, rule)) => diagnostic
                            .note(format!("rule `{}` fires", model.schemas[*s].name))
                            .note(trace_and(model, &graph, at, Some(rule))),
                        None => diagnostic.note(format!("rule `{}` never fires in a play from `start`", model.schemas[*s].name)),
                    },
                    Check::Instance(place) => {
                        let rule = model.watched[*place];
                        match findings.fired_instance[*place] {
                            Some(at) => diagnostic.note(format!("rule `{}` fires", model.rule_label(rule))).note(trace_and(model, &graph, at, Some(rule))),
                            None => diagnostic.note(format!("rule `{}` never fires in a play from `start`", model.rule_label(rule))),
                        }
                    }
                    Check::Inevitably(goal) => match &findings.missed[*goal] {
                        Some((way, ends)) => {
                            let rules = rules_of(model, search, &graph, model.checkpoints[0].state.clone(), way);
                            let state = rules.iter().fold(whole.checkpoints[0].state.clone(), |state, &rule| whole.step(&state, rule).and_then(Result::ok).unwrap_or(state));
                            let broken = if *ends { "`inevitably` is broken: this play ends without it" } else { "`inevitably` is broken: this play comes back to a state it was in, so it can go around forever without it" };
                            diagnostic.note(broken).note(trace_of(model, 0, rules)).note(format!("state: {}", whole.describe_changed(&state)))
                        }
                        None => diagnostic.note("`inevitably` holds: every play from `start` comes to it"),
                    },
                    _ => diagnostic,
                };
            }

            diagnostics.push(diagnostic);
        }
    }

    // One report per written effect, not per grounded rule instance: the one met first, whose trace is the shortest.
    let mut reported = HashSet::new();
    let mut hits: Vec<(usize, &(usize, Box<Fault>))> = findings.faults.iter().enumerate().filter_map(|(rule, hit)| hit.as_ref().map(|hit| (rule, hit))).collect();
    hits.sort_by_key(|&(rule, (at, _))| (*at, rule));
    for (rule, (at, fault)) in hits {
        if !reported.insert((model.rules[rule].schema, fault.span.start)) {
            continue;
        }

        diagnostics.push(fault.diagnostic(Some(model)).note(trace_and(model, &graph, *at, Some(rule))).note(describe(*at)));
    }

    findings.settle_condition_faults();
    for (at, fault) in findings.judging_faults.values() {
        diagnostics.push(fault.diagnostic(Some(model)).note(trace(model, &graph, *at)).note(describe(*at)));
    }

    if graph.truncated.is_none() {
        for (index, (ending, at)) in model.endings.iter().zip(&findings.ending_at).enumerate() {
            if at.is_none() && !asserted_endings.contains(&index) {
                diagnostics.push(Diagnostic::error(format!("ending `{}` is unreachable", ending.name), ending.span.clone(), "no play from `start` reaches this ending"));
                diagnostics.extend(explain_unreachable(model, &graph, &findings.ends_from_start, index, search.stop));
            }
        }

        for (index, (schema, applied)) in model.schemas.iter().zip(&findings.applied).enumerate() {
            if applied.is_none() && !asserted_rules.contains(&index) {
                diagnostics.push(Diagnostic::warning(format!("rule `{}` never fires", schema.name), schema.span.clone(), "its condition never holds"));
            }
        }
    }

    diagnostics.extend(unread(whole));
    if graph.truncated.is_none() {
        diagnostics.extend(counter_cost(model, &graph, search.threads, search.stop));
    }

    let reached: Vec<usize> = (0..model.endings.len()).filter(|&e| findings.ending_at[e].is_some()).collect();
    let summary = Summary {
        states: graph.states.len(),
        reached: reached.iter().map(|&e| model.endings[e].name.clone()).collect(),
        end_states: reached.iter().map(|&e| findings.end_states[e].as_ref().map_or(0, States::len)).collect(),
        // After a search that stopped early the ranges could still grow.
        prints: reached.iter().map(|&e| if graph.truncated.is_none() { findings.report.ranges(model, e) } else { Vec::new() }).collect(),
        complete: graph.truncated.is_none(),
        profile: search.profile.then(|| profile::describe(model, search, &graph, findings.bytes(), &judged(model, &graph, &findings))),
    };

    Ok((diagnostics, summary))
}

// The conditions of the asserts, and how many states each was worked out for: up to the one that settled it.
fn judged(model: &Model, graph: &Graph, findings: &Findings) -> Vec<Judged> {
    let states = |settled: Option<usize>| settled.map_or(graph.states.len(), |at| at + 1);
    let of = |assert: &Assert, check: &Check| match check {
        Check::Invariably(i) => Some(Judged { name: assert.name.clone(), invariably: true, condition: *i, states: states(findings.invariably_broken[*i]) }),
        Check::Possibly(i) => Some(Judged { name: assert.name.clone(), invariably: false, condition: *i, states: states(findings.possibly_at[*i]) }),
        _ => None,
    };
    model.asserts.iter().flat_map(|assert| assert.checks.iter().filter_map(move |check| of(assert, check))).collect()
}

// Searching this many states takes about a second, so counters that add fewer are not worth a hint.
const COSTLY_STATES: usize = if cfg!(test) { 1_000 } else { 1_000_000 };
// How many rules a hint names.
const NAMED_RULES: usize = 5;

// SplitMix64's last step: sums of what it returns are as good as different for different states.
fn mix(value: u64) -> u64 {
    let value = value.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    value ^ (value >> 31)
}

// HyperLogLog: about how many different hashes were added, within some 3%, in 1 KB.
#[derive(Clone)]
struct Sketch([u8; SKETCH]);

const SKETCH: usize = 1 << 10;

impl Sketch {
    fn add(&mut self, hash: u64) {
        let most = &mut self.0[(hash >> 54) as usize];
        *most = (*most).max((hash << 10).leading_zeros() as u8 + 1);
    }

    fn count(&self) -> f64 {
        let size = SKETCH as f64;
        0.7213 / (1.0 + 1.079 / size) * size * size / self.0.iter().map(|&most| 0.5f64.powi(i32::from(most))).sum::<f64>()
    }
}

// Rule counters (`limit`, `optional`) that split one declared state into many.
// Worth knowing, because a model that does not need how often a rule fired can drop the `limit` and check far faster.
// None too once `stop` calls it off, which it asks before each round over the states.
fn counter_cost(model: &Model, graph: &Graph, threads: usize, stop: &Stop) -> Option<Diagnostic> {
    let states = graph.states.len();
    if states < COSTLY_STATES || !model.variables.iter().any(|v| v.hidden) {
        return None;
    }

    // More threads than the search itself can use would only cost memory.
    let threads = threads.min(SHARDS);
    let each = states.div_ceil(threads);
    let share = |i: usize| (i * each).min(states)..((i + 1) * each).min(states);

    // A variable with one value in every state tells none of them apart.
    let first = graph.states.get(0);
    let mut same = vec![(0..model.variables.len()).collect::<Vec<usize>>(); threads];
    on_threads(&mut same, |i, same| {
        for at in share(i) {
            same.retain(|&v| graph.states.value(at, v + 1) == first[v + 1]);
        }
    });
    let mut varying = Bits::new(model.variables.len());
    for same in same {
        let mut fixed = Bits::new(model.variables.len());
        same.into_iter().for_each(|v| fixed.insert(v));
        varying.join(&fixed.others(model.variables.len()));
    }

    let varying: Vec<usize> = varying.iter().collect();

    let distinct_without = |skip: &(dyn Fn(usize) -> bool + Sync)| {
        if stop(0) {
            return None;
        }

        let kept: Vec<usize> = varying.iter().copied().filter(|&v| !skip(v)).collect();
        // Each thread hashes some of the states and deals the hashes out; then each counts the different ones it was dealt.
        // Sorted instead of put in a set, which would take several times the memory.
        let mut dealt = vec![vec![Vec::new(); threads]; threads];
        on_threads(&mut dealt, |i, dealt| {
            for at in share(i) {
                let mut hasher = FxHasher::default();
                kept.iter().for_each(|&v| hasher.write_i64(graph.states.value(at, v + 1)));
                hasher.write_i64(graph.states.value(at, 0));
                let hash = hasher.finish();
                dealt[(hash % threads as u64) as usize].push(hash);
            }
        });

        let mut different = vec![0; threads];
        on_threads(&mut different, |i, different| {
            let mut seen: Vec<u64> = dealt.iter().flat_map(|dealt| &dealt[i]).copied().collect();
            seen.sort_unstable();
            seen.dedup();
            *different = seen.len();
        });

        Some(different.iter().sum::<usize>())
    };

    let visible = distinct_without(&|v| model.variables[v].hidden)?;
    if states - visible < COSTLY_STATES {
        return None;
    }

    // The counters of each rule; a hidden counter's declaration is its rule, and those of one rule follow each other.
    let counters: Vec<usize> = varying.iter().copied().filter(|&v| model.variables[v].hidden).collect();
    let mut rules: Vec<&[usize]> = counters.chunk_by(|&a, &b| model.variables[a].declaration == model.variables[b].declaration).collect();

    // Counting exactly takes a round over all states for each rule, so an estimate in one round picks the ones to name.
    if rules.len() > NAMED_RULES {
        if stop(0) {
            return None;
        }

        // A sum, so that the part of one rule can be taken out again.
        let part = |at: usize, place: usize| mix((place as u64) << 32 ^ graph.states.value(at, place) as u64);
        let mut sketches = vec![vec![Sketch([0; SKETCH]); rules.len()]; threads];
        on_threads(&mut sketches, |i, sketches| {
            for at in share(i) {
                let all = varying.iter().fold(part(at, 0), |sum, &v| sum.wrapping_add(part(at, v + 1)));
                for (rule, sketch) in rules.iter().zip(sketches.iter_mut()) {
                    sketch.add(rule.iter().fold(all, |sum, &v| sum.wrapping_sub(part(at, v + 1))));
                }
            }
        });
        let estimate = |rule: usize| Sketch(std::array::from_fn(|i| sketches.iter().map(|s| s[rule].0[i]).max().unwrap_or(0))).count();
        let mut ranked: Vec<(f64, usize)> = (0..rules.len()).map(|rule| (estimate(rule), rule)).collect();
        ranked.sort_by(|a, b| a.0.total_cmp(&b.0));
        ranked.truncate(NAMED_RULES);
        ranked.sort_by_key(|(_, rule)| *rule);
        rules = ranked.into_iter().map(|(_, rule)| rules[rule]).collect();
    }

    // How much each rule's counters alone split the states, worst first.
    // Counters that follow from each other split nothing alone, but still do together.
    let mut costs: Vec<(f64, &Span)> = rules
        .into_iter()
        .map(|rule| distinct_without(&|v| rule.contains(&v)).map(|distinct| (states as f64 / distinct as f64, &model.variables[rule[0]].declaration)))
        .collect::<Option<_>>()?;
    costs.sort_by(|a, b| b.0.total_cmp(&a.0));
    let (_, worst) = *costs.first()?;

    let mut diagnostic = Diagnostic::hint(
        format!("rule counters multiply the states by {:.1}x ({visible} declared states, {states} in all)", states as f64 / visible as f64),
        worst.clone(),
        "its `limit` splits the states the most",
    );
    for (cost, rule) in &costs {
        let name = model.schemas.iter().find(|s| s.span == **rule).map_or("?", |s| s.name.as_str());
        diagnostic = diagnostic.note(format!("`{name}` alone: x{cost:.1}"));
    }

    Some(diagnostic.note("states that differ only in how often a rule fired are searched apart; if no check needs that, drop the `limit`"))
}

// Marks every variable the codes look at; the places after the variables are local consts.
fn mark<'a>(model: &Model, codes: impl Iterator<Item = &'a Code>, read: &mut Bits) {
    codes.flat_map(Code::reads).filter(|&variable| variable < model.variables.len()).for_each(|variable| read.insert(variable));
}

// The condition of a rule, and every number and condition in its effects.
// The search needs what a rule prints only if working it out can fail.
fn rule_codes(rule: &Rule, prints: bool) -> impl Iterator<Item = &Code> {
    std::iter::once(&rule.condition).chain(rule.changes.iter().flat_map(change_codes).filter(move |(code, printed)| prints || !printed || code.places.is_some()).map(|(code, _)| code))
}

// Each number and condition in an effect, and whether it is only printed.
fn change_codes(change: &Change) -> impl Iterator<Item = (&Code, bool)> {
    let (code, parts): (Option<&Code>, &[Part]) = match change {
        Change::Update { amount: code, .. } | Change::Set { value: code, .. } | Change::Unless(code, _) | Change::Keep(_, code) => (Some(code), &[]),
        Change::Print(parts) => (None, parts),
        Change::Move(_) | Change::Skip(_) => (None, &[]),
    };
    let printed = parts.iter().filter_map(|part| if let Part::Value(code, _) = part { Some((code, true)) } else { None });
    code.map(|code| (code, false)).into_iter().chain(printed)
}

// The conditions of endings and asserts, and what endings print.
fn judging(model: &Model) -> impl Iterator<Item = &Code> {
    let reports = model.endings.iter().flat_map(|e| &e.report).flat_map(change_codes).map(|(code, _)| code);
    model.endings.iter().map(|e| &e.condition).chain(&model.invariably).chain(&model.possibly).chain(&model.inevitable).chain(reports)
}

// Variables that nothing reads: no condition, effect amount, ending, assert or `print` looks at them.
fn unread(model: &Model) -> Vec<Diagnostic> {
    let mut read = Bits::new(model.variables.len());
    mark(model, model.rules.iter().flat_map(|rule| rule_codes(rule, true)).chain(judging(model)), &mut read);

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
        let (name, instance) = (variable.name.split('[').next().unwrap_or(&variable.name), &variable.name);
        let changed = match variable.kind {
            ValueKind::Bool if variable.initial == 1 => format!("!{instance}"),
            ValueKind::Bool => instance.clone(),
            _ => format!("{instance} != {}", model.format(variable.kind, variable.initial)),
        };

        out.push(Diagnostic::warning(format!("`{name}` is never read"), span, "no condition, ending or assert reads it")
            .note(format!("read it in an `assert`, for example `assert {name}_can_change possibly({changed})`, or remove it")));
    }

    out
}

// Why an ending is never reached: an earlier ending wins, a part never holds, or the parts never hold together.
fn explain_unreachable(model: &Model, graph: &Graph, ends: &[usize], ending: usize, stop: &Stop) -> Vec<Diagnostic> {
    let target = &model.endings[ending];
    if ends.is_empty() {
        return vec![Diagnostic::information("no play from `start` ever ends", target.span.clone(), "nothing to reach")];
    }

    // Every ending that wins where this one's condition holds; only one that wins everywhere always matches first.
    let holds_at = |state: usize| target.condition.holds(&graph.states.get(state)).unwrap_or(false);
    // Where an earlier ending could not be worked out, that failure is reported and explains it instead.
    let mut winners = BTreeSet::new();
    for (i, &state) in ends.iter().enumerate() {
        if i.is_multiple_of(BLOCK) && stop(0) {
            return Vec::new();
        }

        if holds_at(state) {
            match model.ending(&graph.states.get(state)) {
                Ok(Some(winner)) => {
                    winners.insert(winner);
                }
                Ok(None) => {}
                Err(_) => return Vec::new(),
            }
        }
    }

    match winners.iter().copied().collect::<Vec<_>>().as_slice() {
        [] => {}
        [winner] => {
            return vec![
                Diagnostic::hint(format!("ending `{}` always matches first", model.endings[*winner].name), model.endings[*winner].span.clone(), "earlier ending")
                    .note(format!("move `{}` above it, or narrow its condition", target.name)),
            ];
        }
        several => {
            let names: Vec<String> = several.iter().map(|&w| format!("`{}`", model.endings[w].name)).collect();
            return vec![
                Diagnostic::hint(format!("where its condition holds, an earlier ending matches first: {}", names.join(", ")), target.span.clone(), "always beaten")
                    .note(format!("move `{}` above them, or narrow its condition", target.name)),
            ];
        }
    }

    if target.parts.is_empty() {
        return vec![Diagnostic::information("its condition never holds when a play from `start` ends", target.span.clone(), "never true at an end of play")];
    }

    let never: Vec<Diagnostic> = target
        .parts
        .iter()
        .filter(|(_, part)| !ends.iter().any(|&s| part.holds(&graph.states.get(s)).unwrap_or(false)))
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
fn endless(edges: &Edges, terminal: &[bool], stop: &Stop) -> Result<Option<usize>, ()> {
    let may = edges.can_stop(terminal, false, stop);
    if edges.to.iter().any(|to| to & SURE == 0) && may != edges.can_stop(terminal, true, stop) {
        return Err(());
    }

    Ok(may.iter().position(|&stops| !stops))
}
