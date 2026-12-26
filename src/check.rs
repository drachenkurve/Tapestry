use std::cell::RefCell;
use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::hash::Hasher;
use std::time::{Duration, Instant};

use crate::diagnostic::Diagnostic;
use crate::memory;
use crate::model::{Assert, Change, Check, Code, Fault, Fired, Claim, Memo, Reason, Model, Op, Part, ReadSets, Rule, State, StepBuffers, ValueKind};
use crate::profile::{self, Judged};
use crate::report::Report;
use crate::search::{Choices, Graph, Search, Stop, Visit, explore, forget, on_threads, real_state};
use crate::slim::{simplified, slim};
use crate::store::{Bits, FxHasher, SHARDS, States, held};
use crate::syntax::{Arithmetic, Operator, Span};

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
    // The edges of a state with many choices while they are sorted: the next state, `SURE` or 0, and the place first met; kept so its memory is reused.
    sorting: Vec<(u32, u32, u32)>,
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
        // Each goes where it was first met, however many choices there are, so a trace does not change with their number.
        if choices.len() > MANY_CHOICES {
            let mut sorting = std::mem::take(&mut self.sorting);
            sorting.clear();
            sorting.extend(edges.enumerate().map(|(place, (next, sure))| (next, sure, place as u32)));
            sorting.sort_unstable_by_key(|&(next, _, place)| (next, place));
            sorting.dedup_by(|later, kept| {
                let same = later.0 == kept.0;
                kept.1 |= if same { later.1 } else { 0 };
                same
            });
            sorting.sort_unstable_by_key(|&(_, _, place)| place);
            self.to.extend(sorting.iter().map(|&(next, sure, _)| next | sure));
            self.sorting = sorting;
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
    fn can_stop(&self, terminal: &[bool], only_sure: bool, back: &Back, stop: &Stop) -> Vec<bool> {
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
        let Some((start, back)) = back.get(self, terminal.len(), only_sure, stop) else {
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
    fn inevitable(&self, target: &[bool], back: &Back, stop: &Stop) -> Vec<bool> {
        let mut inevitable = target.to_vec();
        let Some((start, back)) = back.get(self, target.len(), false, stop) else {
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

// The edges by the state they lead to, all of them and only the sure ones, each built the first time it is needed.
#[derive(Default)]
struct Back {
    all: std::cell::OnceCell<Option<(Vec<usize>, Vec<u32>)>>,
    sure: std::cell::OnceCell<Option<(Vec<usize>, Vec<u32>)>>,
}

impl Back {
    fn get(&self, edges: &Edges, states: usize, only_sure: bool, stop: &Stop) -> Option<&(Vec<usize>, Vec<u32>)> {
        let cell = if only_sure { &self.sure } else { &self.all };
        cell.get_or_init(|| edges.back(states, |to| !only_sure || to & SURE != 0, stop)).as_ref()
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

// The states a way that misses an `inevitably` from a state stays out of: those where it holds.
// Where it surely does not hold there, also those where working it out failed, so the way shows it surely missed and not a failure.
fn kept_out(labels: &[u8], from: usize) -> Vec<bool> {
    let sure = labels[from] == NO;
    labels.iter().map(|&label| if sure { label != NO } else { label == YES }).collect()
}

// The rules that go from state to state along a way of the search, found by playing each one from the real state of its first.
fn rules_of(model: &Model, search: &Search, graph: &Graph, mut real: State, way: &[usize]) -> Vec<usize> {
    let mut rules = Vec::new();
    for pair in way.windows(2) {
        let wanted = graph.states.get(pair[1]);
        // Only the rules of the stage it is in can go on from it.
        let Some(stage) = usize::try_from(real[0]).ok().and_then(|stage| model.stages.get(stage)) else {
            break;
        };

        let mut rules_here: Vec<usize> = stage.rules.iter().chain(&stage.fallback).copied().collect();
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
    // For each rule instance, each place it fails at, with the first state where it does.
    faults: Vec<Faults>,
    // The same for endings and their prints, by where it is written.
    judging_faults: BTreeMap<(usize, usize), (usize, Box<Fault>)>,
    // The faults of each `invariably` and `possibly` condition, the first of each place.
    // One is kept only if no state before it settled the condition, as when one thread goes through the states in order.
    condition_faults: [Vec<Faults>; 2],
    report: Report,
    // First state from `start` where a rule schema applies, the rule instance, and whether it stays in range.
    applied: Vec<Option<(usize, usize, bool)>>,
    terminal: Vec<bool>,
    // The rules left open where some real state behind an abstract one might stop while it cannot tell; the mask is too coarse there.
    unsure: HashSet<usize>,
    // The `invariably` and `possibly` conditions that read claims inside them; they are judged after the search.
    later: [Vec<bool>; 2],
    // How many states come from `start`, which have the first numbers.
    from_start: usize,
    // For each claim of `Model::claims` that is `ends` or `fires(rule)`, the states from `start` where it holds, each with whether it does for every real state behind it.
    holds_at: Vec<Vec<(usize, bool)>>,
    // The claims `fires(rule)`, each with its rule; the search looks at these and no others.
    fires: Vec<(usize, Fired)>,
    // Each rule of a `fires(rule, claim)`, once however many claims ask about it, and the firings of it from states from `start`: from where, to where, and whether sure.
    firing_rules: Vec<Fired>,
    firings: Vec<Vec<(usize, usize, bool)>>,
    // For each claim `fires(rule, claim)`, its place in `firing_rules`.
    firings_of: Vec<usize>,
    // States from `start` where the play is over, whatever ending they reach.
    ends_from_start: Vec<usize>,
    // For each claim of `Model::claims` that is an `inevitably` not met from `start`, the way of a play that misses it, and whether that play ends.
    missed: Vec<Option<(Vec<usize>, bool)>>,
    // For each claim that is an `inevitably`, the states that get there, for what is shown when an assert breaks it inside `invariably`.
    labels: Vec<Vec<u8>>,
    // For each claim about firing, and for each set of firings, the states where working out which instance is picked failed.
    picks_failed: Vec<Vec<usize>>,
    firings_failed: Vec<Vec<usize>>,
    // What the calls of the codes run on a state gave, kept between states so its memory is reused.
    memo: Memo,
    // The choices of a state that fire, by rule schema and by rule instance, kept for the same reason: the first of each, then the next of each choice.
    // Only the schemas and instances a claim asks about are kept, NO_CHOICE between states; the others are UNASKED, and empty lists when no claim asks about firing.
    first_of_schema: Vec<u32>,
    first_of_rule: Vec<u32>,
    next_choice: Vec<[u32; 2]>,
    // The choices put in those lists in this state, so only their places are cleared.
    listed: Vec<usize>,
}

const NO_CHOICE: u32 = u32::MAX;
const UNASKED: u32 = u32::MAX - 1;

impl<'a> Findings<'a> {
    // The bytes of what grows with the states: the edges and what is known of each state.
    fn bytes(&self) -> (usize, usize) {
        let edges = held(&self.edges.start) + held(&self.edges.count) + held(&self.edges.to);
        let claims = held(&self.holds_at) + self.holds_at.iter().map(held).sum::<usize>() + held(&self.firings) + self.firings.iter().map(held).sum::<usize>();
        let failed = self.picks_failed.iter().chain(&self.firings_failed).map(held).sum::<usize>();
        let ends = self.end_states.iter().flatten().map(|states| states.bytes().0 + states.bytes().1).sum::<usize>();
        (edges, held(&self.terminal) + claims + failed + held(&self.ends_from_start) + ends)
    }

    fn new(model: &'a Model, told_apart: &'a [usize]) -> Self {
        let mut findings = Self::empty(model, told_apart);
        let asked: Vec<Fired> = model.claims.iter().filter_map(|claim| if let Claim::Fires(fired) | Claim::FiresThen(fired, _) = *claim { Some(fired) } else { None }).collect();
        if !asked.is_empty() {
            findings.first_of_schema = vec![UNASKED; model.schemas.len()];
            findings.first_of_rule = vec![UNASKED; model.rules.len()];
            for fired in asked {
                match fired {
                    Fired::Schema(schema) => findings.first_of_schema[schema] = NO_CHOICE,
                    Fired::Instance(rule) => findings.first_of_rule[rule] = NO_CHOICE,
                    Fired::Picked(pick) => model.picks[pick].rules.iter().for_each(|&rule| findings.first_of_rule[rule] = NO_CHOICE),
                }
            }
        }

        let mut places: HashMap<Fired, usize> = HashMap::new();
        for (claim, asked) in model.claims.iter().enumerate() {
            if let Claim::FiresThen(fired, _) = *asked {
                let place = *places.entry(fired).or_insert_with(|| {
                    findings.firing_rules.push(fired);
                    findings.firings.push(Vec::new());
                    findings.firings_failed.push(Vec::new());
                    findings.firing_rules.len() - 1
                });
                findings.firings_of[claim] = place;
            }
        }

        findings
    }

    fn empty(model: &'a Model, told_apart: &'a [usize]) -> Self {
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
            faults: vec![Vec::new(); model.rules.len()],
            judging_faults: BTreeMap::new(),
            condition_faults: [model.invariably.len(), model.possibly.len()].map(|count| vec![Vec::new(); count]),
            report: Report::default(),
            applied: vec![None; model.schemas.len()],
            terminal: Vec::new(),
            unsure: HashSet::new(),
            later: [&model.invariably, &model.possibly].map(|codes| codes.iter().map(|code| code.own_reads().iter().any(|&place| place >= model.variables.len())).collect()),
            from_start: 0,
            holds_at: vec![Vec::new(); model.claims.len()],
            fires: model.claims.iter().enumerate().filter_map(|(claim, asked)| if let Claim::Fires(fired) = *asked { Some((claim, fired)) } else { None }).collect(),
            firing_rules: Vec::new(),
            firings: Vec::new(),
            firings_failed: Vec::new(),
            firings_of: vec![usize::MAX; model.claims.len()],
            ends_from_start: Vec::new(),
            missed: vec![None; model.claims.len()],
            labels: Vec::new(),
            picks_failed: vec![Vec::new(); model.claims.len()],
            memo: Memo::default(),
            first_of_schema: Vec::new(),
            first_of_rule: Vec::new(),
            next_choice: Vec::new(),
            listed: Vec::new(),
        }
    }

    // The answer, or None after keeping why there is none.
    fn judge<T>(&mut self, at: usize, answer: Result<T, Box<Fault>>) -> Option<T> {
        answer.map_err(|fault| self.judging_faults.entry(fault.place()).or_insert((at, fault))).ok()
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
                    let kept = self.judging_faults.entry(fault.place()).or_insert((at, fault.clone()));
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

        // The codes below all run on this state, so a function they call is worked out once.
        let mut memo = std::mem::take(&mut self.memo);
        memo.clear();
        for (i, condition) in model.invariably.iter().enumerate() {
            if from_start && !self.later[0][i] && self.invariably_broken[i].is_none() && self.judge_condition(0, i, at, condition.holds_in(state, &mut memo)) == Some(false) {
                self.invariably_broken[i] = Some(at);
            }
        }

        for (i, condition) in model.possibly.iter().enumerate() {
            if from_start && !self.later[1][i] && self.possibly_at[i].is_none() && self.judge_condition(1, i, at, condition.holds_in(state, &mut memo)) == Some(true) {
                self.possibly_at[i] = Some(at);
            }
        }

        self.edges.add(choices);
        self.from_start += usize::from(from_start);
        if from_start && !(self.fires.is_empty() && self.firing_rules.is_empty()) {
            // The choices that fire, by rule schema and by rule instance, so each claim looks only at its own.
            // A choice whose change goes out of range does not fire: that is reported on its own.
            let (mut first_of_schema, mut first_of_rule, mut next_choice) = (std::mem::take(&mut self.first_of_schema), std::mem::take(&mut self.first_of_rule), std::mem::take(&mut self.next_choice));
            if next_choice.len() < choices.len() {
                next_choice.resize(choices.len(), [NO_CHOICE; 2]);
            }

            self.listed.clear();
            // Taken from the last, so each list goes in the order of the choices; a list is followed only from its first, so other places need no clearing.
            for (choice, (rule, _, next)) in choices.iter().enumerate().rev() {
                let schema = model.rules[*rule].schema;
                let firsts = [first_of_schema[schema], first_of_rule[*rule]];
                if firsts == [UNASKED; 2] || next.is_err() || model.rules[*rule].declines {
                    continue;
                }

                next_choice[choice] = firsts;
                self.listed.push(choice);
                if firsts[0] != UNASKED {
                    first_of_schema[schema] = choice as u32;
                }

                if firsts[1] != UNASKED {
                    first_of_rule[*rule] = choice as u32;
                }
            }

            // The choices that fire the rule a claim names in this state: one that indexes following the state picks it here.
            // None where working out which one is picked failed; that is shown only where the claim is read.
            let firing = |fired: Fired, memo: &mut Memo| -> Option<(u32, usize)> {
                let rule = match fired {
                    Fired::Schema(schema) => return Some((first_of_schema[schema], 0)),
                    Fired::Instance(rule) => Some(rule),
                    Fired::Picked(pick) => usize::try_from(model.picks[pick].code.value_in(state, memo).ok()?).ok().and_then(|place| model.picks[pick].rules.get(place).copied()),
                };
                Some((rule.map_or(NO_CHOICE, |rule| first_of_rule[rule]), 1))
            };
            let next_of = &next_choice;
            let found = |(first, list): (u32, usize)| std::iter::successors((first < UNASKED).then_some(first), move |&choice| Some(next_of[choice as usize][list]).filter(|&next| next < UNASKED)).map(|choice| choice as usize);
            for i in 0..self.fires.len() {
                let (claim, fired) = self.fires[i];
                match firing(fired, &mut memo) {
                    None => self.picks_failed[claim].push(at),
                    Some(first) => {
                        let sure = found(first).map(|choice| choices[choice].1).reduce(|a, b| a || b);
                        self.holds_at[claim].extend(sure.map(|sure| (at, sure)));
                    }
                }
            }

            for i in 0..self.firing_rules.len() {
                match firing(self.firing_rules[i], &mut memo) {
                    None => self.firings_failed[i].push(at),
                    Some(first) => self.firings[i].extend(found(first).filter_map(|choice| choices[choice].2.as_ref().ok().map(|&next| (at, next, choices[choice].1)))),
                }
            }

            for &choice in &self.listed {
                let rule = choices[choice].0;
                for first in [&mut first_of_schema[model.rules[rule].schema], &mut first_of_rule[rule]] {
                    if *first != UNASKED {
                        *first = NO_CHOICE;
                    }
                }
            }

            (self.first_of_schema, self.first_of_rule, self.next_choice) = (first_of_schema, first_of_rule, next_choice);
        }

        self.memo = memo;
        for (rule, _, next) in choices {
            let schema = model.rules[*rule].schema;
            if from_start && !model.rules[*rule].declines {
                self.applied[schema].get_or_insert((at, *rule, next.is_ok()));
                if next.is_ok() {
                    self.fired[schema].get_or_insert((at, *rule));
                }
            }

            // Each place a rule fails at is kept from the first state it does there.
            if let Err(error) = next
                && !self.faults[*rule].iter().any(|(_, known)| known.span == error.span)
            {
                self.faults[*rule].push((at, error.clone()));
            }
        }

        if !choices.is_empty() {
            return;
        }

        // No rule applies: the play is over, so it must land on an ending.
        if from_start {
            self.ends_from_start.push(at);
        }

        let (ending, faults) = model.ending_and_faults(state);
        if !faults.is_empty() {
            for fault in faults {
                self.judging_faults.entry(fault.place()).or_insert((at, Box::new(fault)));
            }

            return;
        }

        match ending {
            Some(ending) if from_start => {
                let added = self.report.add(model, ending, state);
                self.judge(at, added);
                self.ending_at[ending].get_or_insert(at);
                for (_, there) in model.claims.iter().zip(&mut self.holds_at).filter(|(claim, _)| matches!(**claim, Claim::Ends(None)) || **claim == Claim::Ends(Some(ending))) {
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

    fn kept_bytes(&self) -> usize {
        let (edges, rest) = self.bytes();
        edges + rest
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
        for (faults, later) in self.faults.iter_mut().zip(later.faults) {
            later.into_iter().for_each(|(at, fault)| keep_fault(faults, at, fault));
        }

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
        self.holds_at.iter_mut().zip(later.holds_at).for_each(|(there, later)| there.extend(later));
        self.firings.iter_mut().zip(later.firings).for_each(|(firings, later)| firings.extend(later));
        self.picks_failed.iter_mut().zip(later.picks_failed).for_each(|(failed, later)| failed.extend(later));
        self.firings_failed.iter_mut().zip(later.firings_failed).for_each(|(failed, later)| failed.extend(later));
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
// Only an `inevitably` that would make the condition hold there, had it held, is why it broke.
fn missed_after(model: &Model, search: &Search, graph: &Graph, findings: &Findings, condition: usize, at: usize) -> Vec<String> {
    let code = &model.invariably[condition];
    let reads: HashSet<usize> = code.own_reads().into_iter().collect();
    // The state as the condition reads it: the values, then what each claim is there.
    let variables = graph.states.width() - 1;
    let mut state = vec![0; variables + 1 + findings.labels.len()];
    graph.states.read_front(at, &mut state);
    findings.labels.iter().enumerate().for_each(|(claim, labels)| state[variables + 1 + claim] = i64::from(labels[at]));
    let mut notes = Vec::new();
    for (claim, inevitable) in findings.labels.iter().enumerate().filter(|(claim, _)| matches!(model.claims[*claim], Claim::Inevitably(_))) {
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
// Those come back without a reason found for them, and the profile says how many did, apart from those brought back when no reason was found at all.
const PATIENCE: u32 = 8;

// The same, or None if `stop` says so before it is done.
pub fn check_until(model: &Model, threads: usize, limit: usize, profile: bool, stop: &Stop) -> Option<(Vec<Diagnostic>, Summary)> {
    let slimmed = slim(model);
    let owners = counter_owners(&slimmed);
    let forgotten = forgotten_from(&slimmed);
    let mut mask: Vec<bool> = owners.iter().map(Option::is_some).collect();
    let (mut searches, mut past_patience, mut unexplained) = (0u32, 0usize, 0usize);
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
                    let mut why = String::new();
                    if past_patience > 0 {
                        why += &format!(", {past_patience} more counters brought back after {PATIENCE} searches");
                    }

                    if unexplained > 0 {
                        why += &format!(", {unexplained} counters brought back with no reason found");
                    }

                    *profile = format!("{:8.2} s  earlier searches ({searches}{why})\n{profile}", earlier.as_secs_f64());
                }

                return Some((diagnostics, summary));
            }
            Err(_) if !mask.contains(&true) => unreachable!("with nothing masked every choice is sure and every state is real"),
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
    let search = Search { mask: &nothing, forgotten: &vec![Bits::default(); model.stages.len()], limit: crate::search::STATE_LIMIT, threads: 1, profile: false, stop: &|_| false };
    check_masked(model, model, &search, &vec![None; model.variables.len()]).unwrap_or_else(|_| unreachable!("nothing is masked"))
}

// For each stage, the variables that nothing reads from there on.
// Endings and asserts can look at any state, so what they read is forgotten in no stage where they read it.
// A variable every rule of a stage sets before it reads it is not needed when the play comes to that stage, whatever later stages read.
fn forgotten_from(model: &Model) -> Vec<Bits> {
    let (count, stages) = (model.variables.len(), model.stages.len());
    let mut sets = ReadSets::default();
    let judged: Vec<&Code> = judging(model).collect();
    let mut live: Vec<Bits> = (0..stages)
        .map(|stage| {
            let mut read = Bits::new(count);
            for &code in &judged {
                mark(model, &mut sets, std::iter::once(&*in_stage(code, stage)), &mut read);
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
                Some(all) => all.into_iter().filter(|v| set.binary_search(v).is_ok()).collect(),
            });
            if let Some((counter, _)) = rule.limit {
                live[at].insert(counter);
            }

            moves_to(rule, at).into_iter().for_each(|later| before[later].push(at));
        }

        set_by_all.unwrap_or_default().into_iter().for_each(|v| killed[at].insert(v));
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
fn in_stage(code: &Code, stage: usize) -> std::borrow::Cow<'_, Code> {
    if code.places.is_some() || !code.steps.iter().any(|op| matches!(op, Op::Stage(..))) {
        return std::borrow::Cow::Borrowed(code);
    }

    let steps = code.steps.iter().map(|&op| if let Op::Stage(at, equal) = op { Op::Constant((at as usize == stage) == equal) } else { op }).collect();
    std::borrow::Cow::Owned(Code { steps: simplified(steps), places: None, calls: code.calls.clone(), tables: code.tables.clone() })
}

// The stages a rule can leave its own for: on each way through its changes, the last `stage =`, not one a later one replaces.
fn moves_to(rule: &Rule, own: usize) -> Vec<usize> {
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

    stage_at[rule.changes.len()].take().unwrap_or_default().into_iter().filter(|&stage| stage != own).collect()
}

// The places a change can go on at: the next one, or where a skip or a condition leads.
fn following(change: &Change, at: usize) -> [Option<usize>; 2] {
    match change {
        Change::Unless(_, to) => [Some(at + 1), Some(*to)],
        Change::Skip(to) => [Some(*to), None],
        _ => [Some(at + 1), None],
    }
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

// Counters behind one choice that the real state behind an abstract one does not take as the abstract one does: those of its rule.
// A fallback rule applies only when no main rule does, so for one the counters of those come back too; with none at all, every counter of the stage.
fn blamed(model: &Model, mask: &[bool], owners: &[Option<usize>], state: &State, rule: usize) -> Vec<usize> {
    let stage = &model.stages[state[0] as usize];
    let mut rules = HashSet::from([rule]);
    if stage.fallback.binary_search(&rule).is_ok() {
        rules.extend(&stage.rules);
    }

    let counters = counters_of(mask, owners, &rules);
    if !counters.is_empty() {
        return counters;
    }

    counters_of(mask, owners, &stage.rules.iter().chain(&stage.fallback).copied().collect())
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
// Why a claim cannot be told for sure: choices in these states, or these rules, are not sure.
enum Unsure {
    States(Vec<usize>),
    Rules(Vec<usize>),
}

fn judge_claims(model: &Model, graph: &Graph, findings: &mut Findings, search: &Search) -> Result<(), Unsure> {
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
                there.iter().filter(|(_, sure)| *sure).for_each(|&(at, _)| sure[at] = YES);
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
                let holds = holding(graph, &model.nested[condition], &claims, threads, &from_start);
                // `invariably(c)` is `!possibly(!c)`.
                let target: Vec<u8> = if invariably { holds.into_iter().map(negated).collect() } else { holds };
                let may = reach(&findings.edges, &target, false, &back, search.stop);
                let sure = if abstracted { reach(&findings.edges, &target, true, &back, search.stop) } else { may.clone() };
                let flip = |found: Vec<u8>| found.into_iter().map(negated).collect::<Vec<u8>>();
                if invariably { (flip(sure), flip(may)) } else { (may, sure) }
            }
            // Every play is about the real edges: an abstract state could have more or fewer.
            Claim::Inevitably(condition) => {
                if abstracted {
                    return Err(Unsure::States(unsure_from(&findings.edges, 0..count, search.stop)));
                }

                let holds = holding(graph, &model.nested[condition], &claims, threads, &from_start);
                let yes = findings.edges.inevitable(&holds.iter().map(|&label| label == YES).collect::<Vec<bool>>(), &back, search.stop);
                let inevitable = if holds.contains(&FAILED) {
                    let maybe = findings.edges.inevitable(&holds.iter().map(|&label| label != NO).collect::<Vec<bool>>(), &back, search.stop);
                    yes.iter().zip(&maybe).map(|(&yes, &maybe)| answer(yes, maybe)).collect()
                } else {
                    yes.into_iter().map(u8::from).collect::<Vec<u8>>()
                };
                (inevitable.clone(), inevitable)
            }
        };

        if may[..count] != sure[..count] {
            // Whether its rule fires is unsure only where that rule is; elsewhere it is the edges on the way.
            return Err(match *asked {
                Claim::Fires(fired) | Claim::FiresThen(fired, _) => Unsure::Rules(rules_of_fired(model, fired)),
                _ => Unsure::States(unsure_from(&findings.edges, (0..count).filter(|&at| may[at] != sure[at]), search.stop)),
            });
        }

        claims.push(may);
    }

    // The way of a play that misses an `inevitably`, for each that an assert asks about from `start` and that does not hold there.
    // Where it cannot be worked out at `start`, why is shown.
    // In the order of the claims, and each fault from its first state, so the output is the same every time.
    let asked: BTreeSet<usize> = model.asserts.iter().flat_map(|assert| &assert.checks).filter_map(|check| if let Check::Inevitably(claim) = check { Some(*claim) } else { None }).collect();
    for &claim in &asked {
        if count > 0 && claims[claim][0] != YES {
            findings.missed[claim] = Some(missed_way(&findings.edges, &kept_out(&claims[claim], 0), 0));
        }

        if count > 0 && claims[claim][0] == FAILED
            && let Some((at, fault)) = claim_fault(model, graph, findings, &claims, claim, 0)
        {
            let kept = findings.judging_faults.entry(fault.place()).or_insert((at, fault.clone()));
            if at < kept.0 {
                *kept = (at, fault);
            }
        }
    }

    // The states go by in blocks, each shared out among the threads, and between blocks it asks whether to go on.
    let codes = [&model.invariably, &model.possibly];
    // No more threads than the search itself uses, and none without a block of states to judge.
    let threads = threads.min(SHARDS).min(count.div_ceil(BLOCK)).max(1);
    let mut shares: Vec<Share> = (0..threads).map(|_| Share { range: 0..0, hits: codes.map(|codes| vec![None; codes.len()]), faults: Vec::new(), seen: HashSet::new() }).collect();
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

    findings.labels = claims;
    Ok(())
}

// The label of a claim in a state: it does not hold, it holds, or working out its condition failed there.
const NO: u8 = 0;
const YES: u8 = 1;
const FAILED: u8 = crate::model::LABEL_FAILED as u8;

// From whether a play can get to where it holds, and to where it holds or fails: one that can hold holds, else one that can fail fails.
fn answer(yes: bool, maybe: bool) -> u8 {
    if yes { YES } else if maybe { FAILED } else { NO }
}

// One of two ways: holding wins over failing, and failing over not holding.
fn either(a: u8, b: u8) -> u8 {
    answer(a == YES || b == YES, a != NO || b != NO)
}

fn negated(label: u8) -> u8 {
    match label {
        NO => YES,
        YES => NO,
        _ => FAILED,
    }
}

// Where some play gets to a state where the label holds, or else to one where it fails.
fn reach(edges: &Edges, labels: &[u8], only_sure: bool, back: &Back, stop: &Stop) -> Vec<u8> {
    let yes = edges.can_stop(&labels.iter().map(|&label| label == YES).collect::<Vec<bool>>(), only_sure, back, stop);
    if !labels.contains(&FAILED) {
        return yes.into_iter().map(u8::from).collect();
    }

    let maybe = edges.can_stop(&labels.iter().map(|&label| label != NO).collect::<Vec<bool>>(), only_sure, back, stop);
    yes.iter().zip(&maybe).map(|(&yes, &maybe)| answer(yes, maybe)).collect()
}

// The fault behind one that reads a claim whose condition failed, through every claim on the way, with the state where it came up.
// Each claim is followed from the state where it was read, to a state a play from there gets to where its condition failed.
fn behind(model: &Model, graph: &Graph, findings: &Findings, mut at: usize, mut fault: Box<Fault>) -> (usize, Box<Fault>) {
    for _ in 0..model.claims.len() {
        let Reason::Claim(place) = fault.reason else {
            break;
        };

        let Some(inner) = (place as usize).checked_sub(model.variables.len()).and_then(|claim| claim_fault(model, graph, findings, &findings.labels, claim, at)) else {
            break;
        };

        (at, fault) = inner;
    }

    (at, fault)
}

// Why a claim failed where it was read: the fault in the state that explains it, worked out again there.
// It is looked for only when it is shown, so nothing is kept for it in every state.
fn claim_fault(model: &Model, graph: &Graph, findings: &Findings, labels: &[Vec<u8>], claim: usize, at: usize) -> Option<(usize, Box<Fault>)> {
    let variables = graph.states.width() - 1;
    // Whether a condition holds in a state, with the claims it reads behind the variables.
    let holds_there = |code: &Code, there: usize| {
        let read = claims_read(code, variables);
        let mut state = vec![0; variables + 1 + read.last().map_or(0, |&claim| claim + 1)];
        graph.states.read_front(there, &mut state);
        read.iter().for_each(|&claim| state[variables + 1 + claim] = labels.get(claim).map_or(0, |labels| i64::from(labels[there])));
        code.holds(&state)
    };
    // Where working out which instance is picked fails, why is the pick itself.
    let picked = |fired: Fired| {
        let Fired::Picked(pick) = fired else {
            return None;
        };

        let mut state = vec![0; graph.states.width()];
        graph.states.read_front(at, &mut state);
        model.picks[pick].code.value(&state).err().map(|fault| (at, fault))
    };

    match model.claims[claim] {
        Claim::Ends(_) => None,
        Claim::Fires(fired) => picked(fired),
        Claim::FiresThen(fired, condition) => picked(fired).or_else(|| {
            let code = &model.nested[condition];
            let firings = &findings.firings[findings.firings_of[claim]];
            firings.iter().filter(|&&(from, _, _)| from == at).find_map(|&(_, to, _)| holds_there(code, to).err().map(|fault| (to, fault)))
        }),
        Claim::Possibly(condition) | Claim::Invariably(condition) | Claim::Inevitably(condition) => {
            // The nearest state a play from here gets to where the condition fails.
            // For `inevitably` a play stops where the condition holds, so a failure past such a state explains nothing.
            let past_holding = !matches!(model.claims[claim], Claim::Inevitably(_));
            let code = &model.nested[condition];
            let (mut seen, mut queue) = (HashSet::from([at]), VecDeque::from([at]));
            while let Some(state) = queue.pop_front() {
                match holds_there(code, state) {
                    Err(fault) => return Some((state, fault)),
                    Ok(true) if !past_holding => {}
                    Ok(_) => queue.extend(findings.edges.of(state).iter().map(|&to| (to & !SURE) as usize).filter(|&to| seen.insert(to))),
                }
            }

            None
        }
    }
}

// The places among the claims of those a code reads.
fn claims_read(code: &Code, variables: usize) -> Vec<usize> {
    let mut read: Vec<usize> = code.own_reads().into_iter().filter_map(|place| place.checked_sub(variables)).collect();
    read.sort_unstable();
    read.dedup();
    read
}

// The claim that a condition is and nothing else, as in `possibly(fires(rule))`.
fn alone(model: &Model, code: &Code) -> Option<Claim> {
    match code.steps.as_slice() {
        [Op::TestVariable(place, Operator::Equal, 1)] => (*place as usize).checked_sub(model.variables.len()).and_then(|claim| model.claims.get(claim).copied()),
        _ => None,
    }
}

// The rules a claim about firing names.
fn rules_of_fired(model: &Model, fired: Fired) -> Vec<usize> {
    match fired {
        Fired::Schema(schema) => (0..model.rules.len()).filter(|&rule| model.rules[rule].schema == schema).collect(),
        Fired::Instance(rule) => vec![rule],
        Fired::Picked(pick) => model.picks[pick].rules.clone(),
    }
}

// The most states of which the choices are looked into when a claim cannot be told for sure.
const UNSURE_STATES: usize = 64;

// From these states on, the first states with a choice that is not sure for every real state behind them.
// It looks as far as it must to find them, so it gives up the abstraction only where there are none; `stop` is asked between blocks.
fn unsure_from(edges: &Edges, from: impl Iterator<Item = usize>, stop: &Stop) -> Vec<usize> {
    let (mut from, mut seen, mut queue) = (from, Bits::new(edges.count.len()), VecDeque::new());
    let (mut found, mut looked) = (Vec::new(), 0usize);
    // The states it starts from come first, taken one by one, so many of them cost no more than the states looked at.
    while found.len() < UNSURE_STATES {
        if looked.is_multiple_of(BLOCK) && looked > 0 && stop(0) {
            break;
        }

        let Some(at) = from.by_ref().find(|&at| seen.add(at)).or_else(|| queue.pop_front()) else {
            break;
        };

        looked += 1;
        if edges.of(at).iter().any(|to| to & SURE == 0) {
            found.push(at);
        }

        queue.extend(edges.of(at).iter().map(|to| (to & !SURE) as usize).filter(|&to| seen.add(to)));
    }

    found
}

// The states where a condition holds, with the claims worked out before it behind the variables.
// Where it fails it does not hold; the first fault of each place is kept, of those in states where its answer matters.
fn holding(graph: &Graph, code: &Code, claims: &[Vec<u8>], threads: usize, wanted: &[bool]) -> Vec<u8> {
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
    let mut parts: Vec<Slice> = (0..states.div_ceil(each)).map(|i| Slice { range: i * each..((i + 1) * each).min(states), holds: Vec::new() }).collect();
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
            read.iter().for_each(|&claim| state[variables + 1 + claim] = i64::from(claims[claim][at]));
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
fn judge_block(shares: &mut [Share], graph: &Graph, claims: &[Vec<u8>], codes: [&Vec<Code>; 2], later: &[Vec<bool>; 2]) {
    let variables = graph.states.width() - 1;
    let mut read: Vec<usize> = codes.iter().flat_map(|codes| codes.iter()).flat_map(|code| claims_read(code, variables)).collect();
    read.sort_unstable();
    read.dedup();
    let width = variables + 1 + read.last().map_or(0, |&claim| claim + 1);
    on_threads(shares, |_, share| {
        let mut state = vec![0; width];
        for at in share.range.clone() {
            graph.states.read_front(at, &mut state);
            read.iter().for_each(|&claim| state[variables + 1 + claim] = i64::from(claims[claim][at]));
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

// `whole` is the story as it is written, for what is said about it; `model` is the one to search.
fn check_masked(whole: &Model, model: &Model, search: &Search, owners: &[Option<usize>]) -> Result<(Vec<Diagnostic>, Summary), Vec<usize>> {
    let mask = search.mask;
    let mut ending_reads = Bits::new(model.variables.len());
    mark(model, &mut ReadSets::default(), model.endings.iter().map(|e| &e.condition), &mut ending_reads);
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
    let firings: usize = findings.firings.iter().map(|firings| firings.len() * std::mem::size_of::<(usize, usize, bool)>()).sum();
    let after = graph.states.len() * (2 * claims + 24) + findings.edges.to.len() * 4 + firings;
    // Finding endless loops turns the edges around as well, so this is needed without claims too.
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
        needed.extend(graph.undecided.iter().flat_map(|&(at, rule)| blamed(model, mask, owners, &graph.states.get(at), rule)));
        return Err(needed);
    }

    // Only the counters behind the choices that keep a play from surely stopping come back first; failing that, all of them.
    if let Err(states) = &endless_at {
        let mut needed: Vec<usize> = states.iter().flat_map(|&at| undecided(model, mask, owners, &graph.states.get(at))).collect();
        needed.sort_unstable();
        needed.dedup();
        return Err(if needed.is_empty() { (0..mask.len()).filter(|&v| mask[v]).collect() } else { needed });
    }

    if called_off() {
        return Err(Vec::new());
    }

    // Only the counters behind the choices that left a claim unsure come back first; failing that, all of them.
    let claims_judged = if complete && !model.claims.is_empty() { judge_claims(model, &graph, &mut findings, search) } else { Ok(()) };
    if let Err(unsure) = claims_judged {
        let mut needed: Vec<usize> = match unsure {
            Unsure::States(states) => states.iter().flat_map(|&at| undecided(model, mask, owners, &graph.states.get(at))).collect(),
            Unsure::Rules(rules) => counters_of(mask, owners, &rules.into_iter().collect()),
        };
        needed.sort_unstable();
        needed.dedup();
        return Err(if needed.is_empty() { (0..mask.len()).filter(|&v| mask[v]).collect() } else { needed });
    }

    let applied = findings.applied.iter().flatten().map(|&(at, rule, in_range)| (at, rule, in_range));
    let fired = findings.fired.iter().flatten().map(|&(at, rule)| (at, rule, true));
    let faults = findings.faults.iter().enumerate().flat_map(|(rule, hits)| hits.iter().map(move |(at, _)| (*at, rule, false)));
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

        let goes = real.as_ref().is_some_and(|(_, state)| matches!(model.step(state, rule), Some(next) if next.is_ok() == in_range));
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
        diagnostics.push(Diagnostic::error(stopped, 0..0, "search stopped")
            .note("narrow int ranges or split the story into smaller files"));
    }

    // Many findings can end in one state, whose way there is walked and played once.
    let (traces, states) = (RefCell::new(HashMap::<usize, String>::new()), RefCell::new(HashMap::<usize, String>::new()));
    let trace_at = |at: usize| traces.borrow_mut().entry(at).or_insert_with(|| trace(model, &graph, at)).clone();
    let describe = |at: usize| states.borrow_mut().entry(at).or_insert_with(|| format!("state: {}", whole.describe_changed(&played(whole, &graph, at)))).clone();
    if let Some(at) = findings.dead_end {
        let stage = &model.stages[graph.states.get(at)[0] as usize];
        diagnostics.push(Diagnostic::error("dead end: no rule applies and no ending matches", stage.span.clone(), "play gets stuck in this stage")
            .note(trace_at(at))
            .note(describe(at)));
    }

    if let Some(at) = endless_at {
        let stage = &model.stages[graph.states.get(at)[0] as usize];
        diagnostics.push(Diagnostic::error("endless loop: no ending can be reached from here", stage.span.clone(), "play loops forever in this stage")
            .note(trace_at(at))
            .note(describe(at)));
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

            let mut diagnostic = Diagnostic::error(format!("assert `{}` failed", assert.name), assert.span.clone(), "does not hold");
            for leaf in &assert.checks {
                diagnostic = match leaf {
                    Check::Invariably(i) => match findings.invariably_broken[*i] {
                        Some(at) => {
                            let diagnostic = diagnostic.note("`invariably` is broken").note(trace_at(at)).note(describe(at));
                            missed_after(model, search, &graph, &findings, *i, at).into_iter().fold(diagnostic, Diagnostic::note)
                        }
                        None => diagnostic.note("`invariably` holds in every state reached from `start`"),
                    },
                    Check::Possibly(i) => match (alone(model, &model.possibly[*i]), findings.possibly_at[*i]) {
                        (Some(Claim::Ends(Some(e))), Some(at)) => diagnostic.note(format!("ending `{}` is reached", model.endings[e].name)).note(trace_at(at)),
                        (Some(Claim::Ends(Some(e))), None) => diagnostic.note(format!("ending `{}` is never reached", model.endings[e].name)),
                        (Some(Claim::Fires(fired @ (Fired::Schema(_) | Fired::Instance(_)))), found) => {
                            let (name, firing) = match fired {
                                Fired::Schema(schema) => (model.schemas[schema].name.clone(), findings.fired[schema]),
                                Fired::Instance(rule) => (model.rule_label(rule), found.map(|at| (at, rule))),
                                Fired::Picked(_) => unreachable!("a picked instance gets the plain notes"),
                            };
                            match firing.filter(|_| found.is_some()) {
                                Some((at, rule)) => diagnostic.note(format!("rule `{name}` fires")).note(trace_and(model, &graph, at, Some(rule))),
                                None => diagnostic.note(format!("rule `{name}` never fires in a play from `start`")),
                            }
                        }
                        (_, Some(at)) => diagnostic.note("`possibly` holds").note(trace_at(at)),
                        (_, None) => diagnostic.note("`possibly` never holds in a play from `start`"),
                    },
                    Check::Inevitably(claim) => match &findings.missed[*claim] {
                        Some((way, ends)) => {
                            let rules = rules_of(model, search, &graph, model.checkpoints[0].state.clone(), way);
                            let state = rules.iter().fold(whole.checkpoints[0].state.clone(), |state, &rule| whole.step(&state, rule).and_then(Result::ok).unwrap_or(state));
                            let broken = if *ends { "`inevitably` is broken: this play ends without it" } else { "`inevitably` is broken: this play comes back to a state it was in, in everything the story still reads, so it can go around forever without it" };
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
    let mut hits: Vec<(usize, &(usize, Box<Fault>))> = findings.faults.iter().enumerate().flat_map(|(rule, hits)| hits.iter().map(move |hit| (rule, hit))).collect();
    hits.sort_by_key(|&(rule, (at, _))| (*at, rule));
    for (rule, (at, fault)) in hits {
        if !reported.insert((model.rules[rule].schema, fault.span.start)) {
            continue;
        }

        diagnostics.push(fault.diagnostic(Some(model)).note(trace_and(model, &graph, *at, Some(rule))).note(describe(*at)));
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
        diagnostics.push(fault.diagnostic(Some(model)).note(trace_at(*at)).note(describe(*at)));
    }

    if graph.truncated.is_none() {
        // Whether the condition of each ending not reached, and each of its parts, holds at some end of play; each end is read once for all of them.
        // Where one failed to be worked out, that is reported instead, so it is not said to never hold.
        let unreached: Vec<usize> = (0..model.endings.len()).filter(|&ending| findings.ending_at[ending].is_none() && !model.endings[ending].fallback).collect();
        let mut holds = vec![false; model.endings.len()];
        let mut parts_hold: Vec<Vec<bool>> = model.endings.iter().map(|ending| vec![false; ending.parts.len()]).collect();
        if !unreached.is_empty() {
            let mut state = State::new();
            for &at in &findings.ends_from_start {
                graph.states.read(at, &mut state);
                for &ending in &unreached {
                    let target = &model.endings[ending];
                    holds[ending] = holds[ending] || target.condition.holds(&state).unwrap_or(true);
                    for (part, (_, code)) in target.parts.iter().enumerate() {
                        parts_hold[ending][part] = parts_hold[ending][part] || code.holds(&state).unwrap_or(true);
                    }
                }
            }
        }

        for (index, (ending, at)) in model.endings.iter().zip(&findings.ending_at).enumerate() {
            // Where its condition holds at an end, another ending matches as well, and that is reported instead.
            if at.is_none() && (ending.fallback || !holds[index]) {
                diagnostics.push(Diagnostic::error(format!("ending `{}` is unreachable", ending.name), ending.span.clone(), "no play from `start` reaches this ending"));
                diagnostics.extend(explain_unreachable(model, findings.ends_from_start.is_empty(), &parts_hold[index], index));
            }
        }

        for (schema, applied) in model.schemas.iter().zip(&findings.applied) {
            if applied.is_none() {
                diagnostics.push(Diagnostic::warning(format!("rule `{}` never fires", schema.name), schema.span.clone(), "it never applies in a play from `start`"));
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
        profile: search.profile.then(|| profile::describe(model, search, &graph, findings.bytes(), &judged(model, &graph, &findings), &findings.labels)),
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
    let unnamed = rules.len().saturating_sub(NAMED_RULES);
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
    let mut costs: Vec<(f64, &[usize])> = rules
        .into_iter()
        .map(|rule| distinct_without(&|v| rule.binary_search(&v).is_ok()).map(|distinct| (states as f64 / distinct as f64, rule)))
        .collect::<Option<_>>()?;
    costs.sort_by(|a, b| b.0.total_cmp(&a.0));
    let (_, worst) = *costs.first()?;

    // What adds the counters of a rule: its `limit`, its `total`, or its being `optional`, by the names the grounder gives them.
    let kinds: Vec<&str> = [("limit(", "`limit`"), ("total(", "`total`"), ("decided(", "`optional`")]
        .into_iter()
        .filter(|(prefix, _)| worst.iter().any(|&v| model.variables[v].name.starts_with(prefix)))
        .map(|(_, word)| word)
        .collect();
    let what = kinds.join(" and ");
    let splits = if kinds.len() == 1 { "splits" } else { "split" };
    let mut diagnostic = Diagnostic::hint(
        format!("rule counters multiply the states by {:.1}x ({visible} declared states, {states} in all)", states as f64 / visible as f64),
        model.variables[worst[0]].declaration.clone(),
        format!("its {what} {splits} the states the most"),
    );
    for (cost, rule) in &costs {
        let declaration = &model.variables[rule[0]].declaration;
        let name = model.schemas.iter().find(|s| s.span == *declaration).map_or("?", |s| s.name.as_str());
        diagnostic = diagnostic.note(format!("`{name}` alone: x{cost:.1}"));
    }

    if unnamed > 0 {
        diagnostic = diagnostic.note(format!("{unnamed} more rules with counters are left out: by an estimate, each splits the states less"));
    }

    Some(diagnostic.note(format!("states that differ only in how often or whether a rule fired are searched apart; if no check needs that, drop its {what}")))
}

// Marks every variable the codes look at; the places after the variables are local consts.
fn mark<'a>(model: &Model, sets: &mut ReadSets, codes: impl Iterator<Item = &'a Code>, read: &mut Bits) {
    codes.flat_map(|code| sets.of(code)).filter(|&variable| variable < model.variables.len()).for_each(|variable| read.insert(variable));
}

// Marks what a rule reads before it sets it on some way through its changes, so the value it had before the rule matters.
// A variable the rule sets first on every way needs no value kept for it; `+=` and the like keep needing the old one.
// The search needs what a rule prints only if working it out can fail.
// Gives what it sets on every way through, sorted.
fn mark_before_written(model: &Model, sets: &mut ReadSets, rule: &Rule, read: &mut Bits) -> Vec<usize> {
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

        let mut reads: Vec<usize> = change_codes(change).filter(|(code, printed)| !printed || code.places.is_some()).flat_map(|(code, _)| sets.of(code)).filter(|&v| v < count).collect();
        // Whether the result stays in range depends on the old value, unless it is clamped.
        // Only of a sum does that make the old value matter no more: the rest can also fail at 0.
        if let Change::Update { variable, arithmetic, .. } = change
            && (*arithmetic != Arithmetic::Add || !model.variables[*variable].clamp)
        {
            reads.push(*variable);
        }

        reads.into_iter().filter(|v| here.binary_search(v).is_err()).for_each(|v| read.insert(v));
        if let Change::Set { variable, .. } = change
            && let Err(place) = here.binary_search(variable)
        {
            here.insert(place, *variable);
        }

        for to in following(change, at).into_iter().flatten() {
            set[to] = Some(match set[to].take() {
                None => here.clone(),
                Some(there) => there.into_iter().filter(|v| here.binary_search(v).is_ok()).collect(),
            });
        }
    }

    set[rule.changes.len()].take().unwrap_or_default()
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
    let picks = model.picks.iter().map(|pick| &pick.code);
    model.endings.iter().map(|e| &e.condition).chain(&model.invariably).chain(&model.possibly).chain(&model.nested).chain(picks).chain(reports)
}

// Variables that nothing reads: no condition, effect amount, ending, assert or `print` looks at them.
fn unread(model: &Model) -> Vec<Diagnostic> {
    let mut read = Bits::new(model.variables.len());
    mark(model, &mut ReadSets::default(), model.rules.iter().flat_map(|rule| rule_codes(rule, true)).chain(judging(model)), &mut read);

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

// Why an ending is never reached: a fallback that every end matches without, a part that never holds, or parts that never hold together.
fn explain_unreachable(model: &Model, no_ends: bool, parts_hold: &[bool], ending: usize) -> Vec<Diagnostic> {
    let target = &model.endings[ending];
    if no_ends {
        return vec![Diagnostic::information("no play from `start` ever ends", target.span.clone(), "nothing to reach")];
    }

    // Where its condition holds at an end, it is reached or another ending matches too, which is reported; so it never holds there.
    if target.fallback {
        return vec![Diagnostic::information("every play from `start` that ends matches another ending", target.span.clone(), "never needed")];
    }

    if target.parts.is_empty() {
        return vec![Diagnostic::information("its condition never holds when a play from `start` ends", target.span.clone(), "never true at an end of play")];
    }

    let never: Vec<Diagnostic> = target
        .parts
        .iter()
        .zip(parts_hold)
        .filter(|(_, holds)| !**holds)
        .map(|((span, _), _)| Diagnostic::information("this part never holds when a play from `start` ends", span.clone(), "never true at an end of play"))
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
            let into_sure = |at: usize| edges.of(at).iter().any(|&to| to & SURE == 0 && sure[(to & !SURE) as usize]);
            return Err((0..may.len()).filter(|&at| may[at] && !sure[at] && into_sure(at)).collect());
        }
    }

    Ok(may.iter().position(|&stops| !stops))
}
