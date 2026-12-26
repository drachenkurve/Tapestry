use std::collections::HashMap;
use std::ops::Range;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU64, AtomicUsize, Ordering};
use std::thread::Thread;
use std::time::{Duration, Instant};

use crate::memory;
use crate::model::{Change, Fault, Model, State, StepBuffers};
use crate::store::{Bits, Find, Reader, SHARDS, Shard, States, Stored, hash, held, shard_of};

mod batch;
mod crew;

pub use batch::*;
pub use crew::*;

// What one visited state offers: the rule, whether it surely applies, and either the next state's index or what goes wrong.
// Without masked counters every choice is sure.
pub type Choices = [(usize, bool, Result<usize, Box<Fault>>)];

// A state and its choices, as a visit reads them, kept from batch to batch.
type Visiting = (State, Vec<(usize, bool, Result<usize, Box<Fault>>)>);

// Every abstract state reachable from any checkpoint, with the shortest way it was first reached.
// An abstract state is a real one with the masked counters left out; with nothing masked the two are the same.
// Edges are not kept: callers collect what they need from the choices they visit.
pub struct Graph {
    pub states: States,
    // For each state, the one before it and the rule between them, or `ROOT` and its checkpoint.
    steps: Vec<(u32, u32)>,
    // Why the search stopped before it was done, if it did.
    pub truncated: Option<String>,
    // The masked counters of a real state behind each abstract one, reached by playing its search path with real counters.
    // With nothing masked the abstract state is the real one, and this stays empty.
    real: Stored,
    // The abstract state where a step that found a new state could not be played for real; the search stops there.
    pub undecided: Option<(usize, usize)>,
    // How long trying rules, telling new states apart, collecting them and visiting took.
    pub phases: [Duration; 4],
    // The most bytes the work of one batch held.
    pub buffers: usize,
}

const ROOT: u32 = u32::MAX;

impl Graph {
    // The state before `at` on its search path, and the rule that led on.
    pub fn parent(&self, at: usize) -> Option<(usize, usize)> {
        let (previous, rule) = self.steps[at];
        (previous != ROOT).then_some((previous as usize, rule as usize))
    }

    // The bytes of the search paths: the step before each state, and the masked counters behind it.
    pub fn path_bytes(&self) -> usize {
        held(&self.steps) + self.real.bytes()
    }

    // The checkpoint of a state that has no parent.
    pub fn checkpoint(&self, at: usize) -> usize {
        self.steps[at].1 as usize
    }
}

pub type Stop<'a> = dyn Fn(usize) -> bool + Sync + 'a;

// How to search: what to leave out, and when to give up.
pub struct Search<'a> {
    // The counters to leave out, one entry per variable.
    pub mask: &'a [bool],
    // For each stage, the variables nothing reads from there on.
    // They go back to their start value, so states that differ only in them are one.
    pub forgotten: &'a [Bits],
    pub limit: usize,
    pub threads: usize,
    // Whether to find out where the time went.
    pub profile: bool,
    // Asked between batches: true once nobody wants the result any more. It may take its time, to let others go first.
    pub stop: &'a Stop<'a>,
}

// What a search is for. Each thread visits states in a row with a visitor of its own, and `join` puts them together in order.
pub trait Visit: Send {
    // `maybe_stop`: a real state behind the abstract one may stop while it cannot tell.
    fn visit(
        &mut self,
        at: usize,
        state: &State,
        choices: &Choices,
        from_start: bool,
        maybe_stop: bool,
    );
    fn join(&mut self, later: Self);
    // The bytes of what it keeps, which grows with the states.
    fn kept_bytes(&self) -> usize;
}

// States taken at a time for each four threads, where more is hardly faster but calls a search off later.
const BATCH: usize = if cfg!(test) { 64 } else { 1 << 15 };
// Rules tried at a time, which bounds the memory of a batch when a stage has very many.
const BATCH_RULES: usize = 1 << 22;
// The same for a story with very many variables: how many words of packed states a batch may find.
const BATCH_WORDS: usize = 1 << 27;
// A state has 31 bits for its number plus one: tables and edges use the last bit as a mark.
pub const STATE_LIMIT: usize = i32::MAX as usize;
// Below this many bytes a search does not look at how much memory is left.
const SMALL: usize = 1 << 30;
// Next states that are looked up together: the memory fetches for all of them at once, which a lookup alone waits for.
// From 8 to 48 the time is the same; with 128 a story of many variables was 18% slower.
const TOGETHER: usize = 16;
// Fewer states than this are not worth a thread.
const SHARE: usize = if cfg!(test) { 4 } else { 512 };
// How many pieces of a batch there are for each thread: with 4 a search took 3 to 18% less time than with 1, and 8 was no better.
const PIECES: usize = 4;

// Breadth-first, so each reported trace is a shortest one.
// The `start` checkpoint is explored first; only it decides whether an ending is reachable.
// States are taken in batches, and every step of a batch is shared between threads.
// New states get their numbers in the order one thread would find them in, so the result does not depend on the threads.
pub fn explore<V: Visit>(model: &Model, search: &Search, visitor: impl Fn() -> V) -> (Graph, V) {
    let crew = Crew::new();
    std::thread::scope(|scope| {
        let crew = &crew;
        // A search has at most one piece of work for each shard, so more threads would only wait.
        // Numbers have no gaps: a round for n workers wakes those numbered below n, so the first thread the system refuses ends the crew.
        let spawned =
            (0..(search.threads.max(1) as u64 - 1).min(SHARDS as u64 - 1)).map_while(|number| {
                std::thread::Builder::new()
                    .spawn_scoped(scope, move || crew.work(number))
                    .ok()
            });
        crew.workers
            .get_or_init(|| spawned.map(|handle| handle.thread().clone()).collect());
        let _dismiss = Dismiss(crew);
        explore_with(model, search, visitor, crew)
    })
}

fn explore_with<V: Visit>(
    model: &Model,
    search: &Search,
    visitor: impl Fn() -> V,
    crew: &Crew,
) -> (Graph, V) {
    // More pieces than threads, so that a thread that is done takes another piece.
    let pieces = if crew.workers().is_empty() {
        1
    } else {
        ((crew.workers().len() + 1) * PIECES).min(SHARDS)
    };
    let masked: Vec<usize> = (0..search.mask.len()).filter(|&v| search.mask[v]).collect();
    let real = Stored::new(
        masked
            .iter()
            .map(|&v| (model.variables[v].min, model.variables[v].max)),
    );
    let mut graph = Graph {
        states: States::new(model, search.mask),
        steps: Vec::new(),
        truncated: None,
        real,
        undecided: None,
        phases: Default::default(),
        buffers: 0,
    };
    let mut visited = visitor();
    let effects = same_effects(model, search.mask);
    let forget = |state: &mut State| forget(model, search, state);
    let most_rules = model
        .stages
        .iter()
        .map(|s| s.rules.len() + s.fallback.len())
        .max()
        .unwrap_or(0)
        .max(1);
    let size = graph.states.size();
    let batch = (BATCH_RULES.min(BATCH_WORDS / size) / most_rules)
        .clamp(1, BATCH.saturating_mul((search.threads / 4).max(1)));
    let mut all_shares: Vec<Share> = Vec::new();
    // Kept from batch to batch: where each share's finds start, and the state and choices each visit reads.
    let mut start: Vec<usize> = Vec::new();
    let mut visit_buffers: Vec<Visiting> = Vec::new();
    // Phases are timed only for the profile: reading the clock four times a batch costs much when a batch is one state.
    let clock = || search.profile.then(Instant::now);
    let lap = |phase: &mut Duration, started: Option<Instant>| {
        if let Some(started) = started {
            *phase += started.elapsed();
        }
    };
    let (mut head, mut memory_checked) = (0, 0);
    for (checkpoint_index, checkpoint) in model.checkpoints.iter().enumerate() {
        let mut first = checkpoint.state.clone();
        forget(&mut first);
        let mut packed = Vec::new();
        graph.states.pack(&first, &mut packed);
        if graph.states.find(hash(&packed), &packed).is_none() {
            graph.truncated = too_many(&graph, 1, search.limit);
            if graph.truncated.is_some() {
                return (graph, visited);
            }

            graph.states.add(&packed);
            graph.steps.push((ROOT, checkpoint_index as u32));
            if !masked.is_empty() {
                graph.real.pack(
                    &masked
                        .iter()
                        .map(|&v| checkpoint.state[v + 1])
                        .collect::<State>(),
                    &mut packed,
                );
                graph.real.append(&packed);
            }
        }

        while head < graph.states.len() {
            // Whether to go on is asked every batch; memory, which takes longer to work out, once enough states are added.
            if (search.stop)(graph.states.len()) {
                graph.truncated = Some("the search was called off".to_string());
                return (graph, visited);
            }

            if graph.states.len() >= memory_checked + SHARE {
                memory_checked = graph.states.len();
                graph.truncated = short_of_memory(&graph, masked.is_empty(), visited.kept_bytes());
                if graph.truncated.is_some() {
                    return (graph, visited);
                }
            }

            let end = graph.states.len().min(head + batch);
            let used = pieces.min((end - head).div_ceil(SHARE));
            let each = (end - head).div_ceil(used);
            if all_shares.len() < used {
                all_shares.resize_with(used, Share::default);
                visit_buffers.resize_with(used, Default::default);
            }

            // Shares left out of this batch keep the memory of an earlier one.
            let idle: usize = all_shares[used..].iter().map(|share| share.held).sum();
            let shares = &mut all_shares[..used];
            for (i, share) in shares.iter_mut().enumerate() {
                share.range = (head + i * each).min(end)..(head + (i + 1) * each).min(end);
            }

            head = end;
            let started = clock();
            crew.each(shares, |_, share| {
                expand(
                    model,
                    search,
                    &graph.states,
                    &masked,
                    &forget,
                    &effects,
                    share,
                )
            });
            lap(&mut graph.phases[0], started);

            // Each shard settles on its own which finds are new; the first find in order wins.
            // One share needs no other thread, so it goes through the shards here, with no list of groups.
            let started = clock();
            let per_group = SHARDS.div_ceil(used);
            let (shards, reader) = graph.states.split();
            if used == 1 {
                for (i, shard) in shards.iter_mut().enumerate() {
                    claim(shard, reader, shares, size, i);
                }
            } else {
                let mut groups: Vec<&mut [Shard]> = shards.chunks_mut(per_group).collect();
                crew.each(&mut groups, |group, shards| {
                    for (i, shard) in shards.iter_mut().enumerate() {
                        claim(shard, reader, shares, size, group * per_group + i);
                    }
                });
            }

            lap(&mut graph.phases[1], started);
            let started = clock();
            crew.each(shares, |i, share| {
                gather(model, &graph, &masked, &forget, i as u32, share)
            });
            shares
                .iter_mut()
                .for_each(|share| share.held = share.bytes());
            graph.buffers = graph
                .buffers
                .max(idle + shares.iter().map(|share| share.held).sum::<usize>());
            // A batch that is not added takes back what it claimed, so every state the shards hold has a number.
            if let Some(at) = shares.iter().find_map(|share| share.undecided) {
                graph.undecided = Some(at);
                graph.states.split().0.iter_mut().for_each(Shard::unclaim);
                return (graph, visited);
            }

            graph.truncated = too_many(
                &graph,
                shares.iter().map(|share| share.steps.len()).sum(),
                search.limit,
            );
            if graph.truncated.is_some() {
                graph.states.split().0.iter_mut().for_each(Shard::unclaim);
                return (graph, visited);
            }

            // Only this is left for one thread: counting, and putting the pieces one after another.
            start.clear();
            for share in shares.iter() {
                start.push(graph.states.len());
                graph.states.append(&share.new);
                graph.steps.extend_from_slice(&share.steps);
                graph.real.append(&share.real);
            }

            lap(&mut graph.phases[2], started);
            let started = clock();
            let shares = &*shares;
            let start = &start;
            let number = |(share, place): Find| {
                start[share as usize] + shares[share as usize].order[place as usize] as usize
            };
            let (shards, reader) = graph.states.split();
            let visit = |i: usize, visited: &mut V, (state, choices): &mut Visiting| {
                let share = &shares[i];
                let mut from = 0;
                for (at, &(count, maybe_stop)) in share.range.clone().zip(&share.states) {
                    choices.clear();
                    choices.extend(share.choices[from..from + count].iter().map(
                        |(rule, sure, next)| {
                            let next = match next {
                                Ok(Next::Known(known)) => Ok(*known),
                                Ok(Next::Found(place)) => Ok(number(share.first(*place))),
                                Err(error) => Err(error.clone()),
                            };

                            (*rule, *sure, next)
                        },
                    ));
                    from += count;
                    reader.read(at, state);
                    visited.visit(at, state, choices, checkpoint_index == 0, maybe_stop);
                }
            };
            if used == 1 {
                shards.iter_mut().for_each(|shard| shard.number(number));
                visit(0, &mut visited, &mut visit_buffers[0]);
            } else {
                let mut groups = shards.chunks_mut(per_group);
                // The first share follows on what was visited before; a visitor for each batch would cost much when the batches are small.
                let mut later: Vec<V> = (1..used).map(|_| visitor()).collect();
                let visitors = std::iter::once(&mut visited).chain(&mut later);
                let mut visits: Vec<_> = visitors
                    .zip(visit_buffers.iter_mut())
                    .map(|(visitor, buffers)| (groups.next().unwrap_or_default(), visitor, buffers))
                    .collect();
                crew.each(&mut visits, |i, (shards, visited, buffers)| {
                    shards.iter_mut().for_each(|shard| shard.number(number));
                    visit(i, visited, buffers);
                });
                later.into_iter().for_each(|later| visited.join(later));
            }

            lap(&mut graph.phases[3], started);
        }
    }

    (graph, visited)
}

// Puts the variables that nothing reads from this stage on back to their start value.
#[inline]
pub fn forget(model: &Model, search: &Search, state: &mut State) {
    search.forgotten[state[0] as usize]
        .iter()
        .for_each(|v| state[v + 1] = model.variables[v].initial);
}

// Numbers the rules by what they do to a state apart from masked counters: those with the same number do the same.
// A rule whose condition can fail has none, because it can also fail while it is taken.
fn same_effects(model: &Model, mask: &[bool]) -> Vec<Option<u32>> {
    let mut numbers = HashMap::new();
    let mut effects = Vec::with_capacity(model.rules.len());
    for rule in &model.rules {
        // No skip leads past the change of a counter, so the others mean the same without it.
        let counts =
            |change: &Change| matches!(change, Change::Update { variable, .. } if mask[*variable]);
        let changes: Vec<&Change> = rule
            .changes
            .iter()
            .filter(|change| !counts(change))
            .collect();
        let next = numbers.len() as u32;
        effects.push(
            rule.condition
                .places
                .is_none()
                .then(|| *numbers.entry(changes).or_insert(next)),
        );
    }

    effects
}

// Whether this many new states would be more than the limit.
fn too_many(graph: &Graph, new: usize, limit: usize) -> Option<String> {
    (graph.states.len() + new > limit).then(|| format!("state space is larger than {limit} states"))
}

// Why a search cannot go on for memory, if it cannot.
fn short_of_memory(graph: &Graph, all_real: bool, visited: usize) -> Option<String> {
    let states = graph.states.len();
    // The packed state, its place in a table, the step to it, its masked counters, what the visitor keeps, and the work of a batch.
    // Arrays double as they grow, so half as much again has to stay free.
    let real = if all_real { 0 } else { graph.real.size() };
    let used = states * ((graph.states.size() + real) * 4 + 24) + visited + graph.buffers;
    (used > SMALL && memory::available() < used / 2)
        .then(|| format!("memory ran short after {states} states"))
}
