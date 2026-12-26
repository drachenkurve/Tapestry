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

pub fn default_threads() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get())
}

// Items that threads take one by one, each by the next number, with no lock between them.
struct Taken<'a, T, W> {
    next: AtomicUsize,
    first: *mut T,
    count: usize,
    work: &'a W,
}

// SAFETY: every number is given out once, so no two threads have the same item.
unsafe impl<T: Send, W: Sync> Sync for Taken<'_, T, W> {}

impl<'a, T: Send, W: Fn(usize, &mut T) + Sync> Taken<'a, T, W> {
    fn new(items: &'a mut [T], work: &'a W) -> Self {
        Taken {
            next: AtomicUsize::new(0),
            first: items.as_mut_ptr(),
            count: items.len(),
            work,
        }
    }

    // Works on the items that are left, until none is.
    fn run(&self) {
        loop {
            let i = self.next.fetch_add(1, Ordering::Relaxed);
            if i >= self.count {
                break;
            }

            // SAFETY: `i` is below the length, and only this thread got it.
            (self.work)(i, unsafe { &mut *self.first.add(i) });
        }
    }
}

// Runs `work` on every item, on as many threads as there are items; if the system gives fewer, those do the rest too.
pub fn on_threads<T: Send>(items: &mut [T], work: impl Fn(usize, &mut T) + Sync) {
    let threads = items.len();
    let taken = Taken::new(items, &work);
    std::thread::scope(|scope| {
        for _ in 1..threads {
            if std::thread::Builder::new()
                .spawn_scoped(scope, || taken.run())
                .is_err()
            {
                break;
            }
        }

        taken.run();
    });
}

type Job<'a> = &'a (dyn Fn() + Sync);

// Threads that stay for a whole search and do one job after another, with no lock between them.
// Making threads for every step of a batch would take as long as a small batch itself.
struct Crew {
    // The job of the round, as a pointer of one word.
    job: AtomicPtr<Job<'static>>,
    // The number of the round, and in its low bits how many of the workers it is for.
    round: AtomicU64,
    // The workers that are not done with the round.
    left: AtomicUsize,
    quit: AtomicBool,
    // Whether a worker panicked in a job.
    failed: AtomicBool,
    caller: Thread,
    workers: OnceLock<Vec<Thread>>,
}

// A waiting thread looks this many times before it sleeps: the steps of a batch follow each other at once.
// With 20,000 a search on every processor took 6% longer, and with 200,000 up to twice as long.
const LOOKS: u32 = 2_000;
// The low bits of a round hold a number of workers.
const WORKERS: u64 = 1 << 16;

// Stops the workers when the search ends, also by a panic.
struct Dismiss<'a>(&'a Crew);

impl Drop for Dismiss<'_> {
    fn drop(&mut self) {
        self.0.quit.store(true, Ordering::Release);
        self.0.workers().iter().for_each(Thread::unpark);
    }
}

impl Crew {
    fn new() -> Self {
        Crew {
            job: AtomicPtr::new(std::ptr::null_mut()),
            round: AtomicU64::new(0),
            left: AtomicUsize::new(0),
            quit: AtomicBool::new(false),
            failed: AtomicBool::new(false),
            caller: std::thread::current(),
            workers: OnceLock::new(),
        }
    }

    fn workers(&self) -> &[Thread] {
        self.workers.get().map_or(&[], Vec::as_slice)
    }

    // Waits until `done` holds: looking first, because the wait is mostly short, then asleep until another thread wakes it.
    fn wait(done: impl Fn() -> bool) {
        let mut looks = 0;
        while !done() {
            if looks < LOOKS {
                looks += 1;
                std::hint::spin_loop();
            } else {
                std::thread::park();
            }
        }
    }

    // What the worker with this number does until the search ends.
    fn work(&self, number: u64) {
        let mut seen = 0;
        loop {
            Self::wait(|| {
                self.round.load(Ordering::Acquire) != seen || self.quit.load(Ordering::Acquire)
            });
            let round = self.round.load(Ordering::Acquire);
            if round == seen {
                return;
            }

            seen = round;
            if number >= round % WORKERS {
                continue;
            }

            // SAFETY: `run` keeps the job alive until every worker of the round is done with it.
            let job: Job = unsafe { *self.job.load(Ordering::Acquire) };
            if catch_unwind(AssertUnwindSafe(job)).is_err() {
                self.failed.store(true, Ordering::Release);
            }

            if self.left.fetch_sub(1, Ordering::AcqRel) == 1 {
                self.caller.unpark();
            }
        }
    }

    // Runs `job` on this thread and on that many workers, and comes back when all are done.
    fn run(&self, workers: usize, job: Job) {
        let woken = &self.workers()[..workers];
        // SAFETY: only the lifetime changes, and no worker has the job any more when this returns.
        let kept = unsafe { std::mem::transmute::<Job<'_>, Job<'static>>(job) };
        self.left.store(woken.len(), Ordering::Release);
        self.job
            .store(std::ptr::from_ref(&kept).cast_mut(), Ordering::Release);
        self.round.store(
            (self.round.load(Ordering::Relaxed) / WORKERS + 1) * WORKERS + woken.len() as u64,
            Ordering::Release,
        );
        woken.iter().for_each(Thread::unpark);
        let own = catch_unwind(AssertUnwindSafe(job));
        Self::wait(|| self.left.load(Ordering::Acquire) == 0);
        if let Err(panic) = own {
            resume_unwind(panic);
        }

        assert!(
            !self.failed.load(Ordering::Acquire),
            "a search thread panicked"
        );
    }

    // Runs `work` on every item; each thread takes the next one that is left, so none waits for a slower one.
    fn each<T: Send>(&self, items: &mut [T], work: impl Fn(usize, &mut T) + Sync) {
        let workers = self.workers().len().min(items.len().saturating_sub(1));
        let taken = Taken::new(items, &work);
        if workers == 0 {
            return taken.run();
        }

        self.run(workers, &|| taken.run());
    }
}

// Where a choice leads: to a state that had a number, or to one of the thread's finds.
#[derive(Clone, Copy)]
enum Next {
    Known(usize),
    Found(u32),
}

// What one thread works out about its share of a batch.
#[derive(Default)]
struct Share {
    range: Range<usize>,
    // For each state, how many of `choices` are its own, and whether a real state behind it may stop while it cannot tell.
    states: Vec<(usize, bool)>,
    choices: Vec<(usize, bool, Result<Next, Box<Fault>>)>,
    // The next states that wait to be looked up, packed, with their hashes, and what the lookups gave.
    waiting: Vec<u32>,
    waiting_hashes: Vec<u64>,
    settled: Vec<Next>,
    // The states it met that had no number: packed, their hashes, and their places by shard.
    found: Vec<u32>,
    hashes: Vec<u64>,
    by_shard: Vec<Vec<u32>>,
    // For each find, who found that state first, as two 32-bit halves.
    first: Vec<AtomicU64>,
    // For each find that was the first of its state, how many such finds this thread has before it.
    order: Vec<u32>,
    // Those finds, ready to be added: the packed states, the steps that led to them and their packed masked counters.
    new: Vec<u32>,
    steps: Vec<(u32, u32)>,
    real: Vec<u32>,
    undecided: Option<(usize, usize)>,
    state: State,
    // The last next state that was looked up.
    last: State,
    packed: Vec<u32>,
    buffers: StepBuffers,
    // What `bytes` gave after its last batch, so a share left out of a batch is not counted again.
    held: usize,
}

impl Share {
    fn bytes(&self) -> usize {
        let lists = held(&self.states)
            + held(&self.choices)
            + held(&self.waiting)
            + held(&self.waiting_hashes)
            + held(&self.settled);
        let finds = held(&self.found)
            + held(&self.hashes)
            + held(&self.by_shard)
            + self.by_shard.iter().map(held).sum::<usize>();
        lists
            + finds
            + held(&self.first)
            + held(&self.order)
            + held(&self.new)
            + held(&self.steps)
            + held(&self.real)
    }
}

impl Share {
    fn first(&self, place: u32) -> Find {
        let first = self.first[place as usize].load(Ordering::Relaxed);
        ((first >> 32) as u32, first as u32)
    }
}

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

// Works out the choices of a share's states, and which of the states they lead to have no number yet.
fn expand(
    model: &Model,
    search: &Search,
    known: &States,
    masked: &[usize],
    forget: &impl Fn(&mut State),
    effects: &[Option<u32>],
    share: &mut Share,
) {
    let Share {
        range,
        states,
        choices,
        waiting,
        waiting_hashes,
        settled,
        found,
        hashes,
        by_shard,
        first,
        state,
        last,
        packed,
        buffers,
        ..
    } = share;
    states.clear();
    choices.clear();
    // Only the lists of the shards the last finds went to have anything in them.
    by_shard.resize_with(SHARDS, Vec::new);
    hashes
        .iter()
        .for_each(|&hash| by_shard[shard_of(hash)].clear());
    found.clear();
    hashes.clear();
    let size = known.size();
    // The first choice whose next state still waits.
    let mut unsettled = 0;
    for at in range.clone() {
        known.read(at, state);
        let before = choices.len();
        let mut led = None;
        let maybe_stop = model.each_step(
            state,
            search.mask,
            masked,
            effects,
            buffers,
            |rule, sure, repeats, next| {
                let next = next.map(|next| {
                    if let (Some(led), true) = (led, repeats) {
                        return led;
                    }

                    forget(next);
                    // Neighbors often lead to the same state even if they do not do the same.
                    if let Some(led) = led
                        && next == last
                    {
                        return led;
                    }

                    last.clone_from(next);
                    known.pack(next, packed);
                    // Until it is looked up, a choice holds the place of its next state among those that wait.
                    let to = Next::Found(waiting_hashes.len() as u32);
                    waiting.extend_from_slice(packed);
                    waiting_hashes.push(hash(packed));
                    led = Some(to);
                    to
                });
                choices.push((rule, sure, next));
            },
        );
        states.push((choices.len() - before, maybe_stop));
        if waiting_hashes.len() < TOGETHER && at + 1 != range.end {
            continue;
        }

        waiting_hashes.iter().for_each(|&hash| known.expect(hash));
        waiting_hashes
            .iter()
            .for_each(|&hash| known.expect_state(hash));
        settled.clear();
        for (packed, &hash) in waiting.chunks_exact(size).zip(waiting_hashes.iter()) {
            settled.push(known.find(hash, packed).map_or_else(
                || {
                    let place = hashes.len() as u32;
                    found.extend_from_slice(packed);
                    hashes.push(hash);
                    by_shard[shard_of(hash)].push(place);
                    Next::Found(place)
                },
                Next::Known,
            ));
        }

        for (_, _, next) in &mut choices[unsettled..] {
            if let Ok(Next::Found(waits)) = next {
                *next = Ok(settled[*waits as usize]);
            }
        }

        unsettled = choices.len();
        waiting.clear();
        waiting_hashes.clear();
    }

    first.resize_with(hashes.len(), AtomicU64::default);
}

// Settles who found each new state of one shard first.
fn claim(shard: &mut Shard, states: Reader, shares: &[Share], size: usize, number: usize) {
    let finds = shares
        .iter()
        .map(|share| share.by_shard[number].len())
        .sum();
    if finds == 0 {
        return;
    }

    shard.make_room(states, finds);
    let packed = |(share, place): Find| {
        &shares[share as usize].found[place as usize * size..(place as usize + 1) * size]
    };
    for (i, share) in shares.iter().enumerate() {
        let places = &share.by_shard[number];
        for (j, &place) in places.iter().enumerate() {
            if let Some(&later) = places.get(j + TOGETHER) {
                shard.expect(share.hashes[later as usize]);
            }

            let (by, at) = shard.claim(share.hashes[place as usize], (i as u32, place), packed);
            share.first[place as usize]
                .store(u64::from(by) << 32 | u64::from(at), Ordering::Relaxed);
        }
    }
}

// Collects the states a share found first, in order.
fn gather(
    model: &Model,
    graph: &Graph,
    masked: &[usize],
    forget: &impl Fn(&mut State),
    me: u32,
    share: &mut Share,
) {
    let size = graph.states.size();
    share.new.clear();
    share.steps.clear();
    share.real.clear();
    share.undecided = None;
    share.order.clear();
    share.order.resize(share.hashes.len(), 0);
    // Several choices in a row can share a find, and the first one has collected it.
    let (mut from, mut collected) = (0, 0);
    for (at, &(count, _)) in share.range.clone().zip(&share.states) {
        for (rule, sure, next) in &share.choices[from..from + count] {
            let Ok(Next::Found(place)) = *next else {
                continue;
            };

            if place < collected || share.first(place) != (me, place) {
                continue;
            }

            collected = place + 1;
            let packed_next = &share.found[place as usize * size..(place as usize + 1) * size];
            share.order[place as usize] = share.steps.len() as u32;
            share.new.extend_from_slice(packed_next);
            share.steps.push((at as u32, *rule as u32));
            // A sure rule never reads or changes a masked counter, so its real step keeps the counters as they were.
            if *sure {
                if !masked.is_empty() {
                    share.real.extend_from_slice(graph.real.packed_at(at));
                }

                continue;
            }

            // A new abstract state needs a real one behind it, or the counters were masked too early.
            let Some(Ok(mut real)) = model.step(&real_state(graph, masked, at), *rule) else {
                share.undecided = Some((at, *rule));
                return;
            };

            share.state.clear();
            share.state.extend(masked.iter().map(|&v| real[v + 1]));
            graph.real.pack(&share.state, &mut share.packed);
            share.real.extend_from_slice(&share.packed);
            graph.states.read(at, &mut share.state);
            masked
                .iter()
                .for_each(|&v| real[v + 1] = share.state[v + 1]);
            forget(&mut real);
            graph.states.pack(&real, &mut share.packed);
            if share.packed != packed_next {
                share.undecided = Some((at, *rule));
                return;
            }
        }

        from += count;
    }
}

// The real state behind abstract state `at`: the abstract one with its masked counters filled in.
pub fn real_state(graph: &Graph, masked: &[usize], at: usize) -> State {
    let mut real = graph.states.get(at);
    if !masked.is_empty() {
        let mut counters = State::new();
        graph.real.read(at, &mut counters);
        masked
            .iter()
            .zip(counters)
            .for_each(|(&v, value)| real[v + 1] = value);
    }

    real
}
