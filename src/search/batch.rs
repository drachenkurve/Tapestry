use super::*;

// What one thread works out about its share of a batch.
#[derive(Default)]
pub(super) struct Share {
    pub(super) range: Range<usize>,
    // For each state, how many of `choices` are its own, and whether a real state behind it may stop while it cannot tell.
    pub(super) states: Vec<(usize, bool)>,
    pub(super) choices: Vec<(usize, bool, Result<Next, Box<Fault>>)>,
    // The next states that wait to be looked up, packed, with their hashes, and what the lookups gave.
    pub(super) waiting: Vec<u32>,
    pub(super) waiting_hashes: Vec<u64>,
    pub(super) settled: Vec<Next>,
    // The states it met that had no number: packed, their hashes, and their places by shard.
    pub(super) found: Vec<u32>,
    pub(super) hashes: Vec<u64>,
    pub(super) by_shard: Vec<Vec<u32>>,
    // For each find, who found that state first, as two 32-bit halves.
    pub(super) first: Vec<AtomicU64>,
    // For each find that was the first of its state, how many such finds this thread has before it.
    pub(super) order: Vec<u32>,
    // Those finds, ready to be added: the packed states, the steps that led to them and their packed masked counters.
    pub(super) new: Vec<u32>,
    pub(super) steps: Vec<(u32, u32)>,
    pub(super) real: Vec<u32>,
    pub(super) undecided: Option<(usize, usize)>,
    pub(super) state: State,
    // The last next state that was looked up.
    pub(super) last: State,
    pub(super) packed: Vec<u32>,
    pub(super) buffers: StepBuffers,
    // What `bytes` gave after its last batch, so a share left out of a batch is not counted again.
    pub(super) held: usize,
}

impl Share {
    pub(super) fn bytes(&self) -> usize {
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
    pub(super) fn first(&self, place: u32) -> Find {
        let first = self.first[place as usize].load(Ordering::Relaxed);
        ((first >> 32) as u32, first as u32)
    }
}

// Works out the choices of a share's states, and which of the states they lead to have no number yet.
pub(super) fn expand(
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
    by_shard.resize_with(known.shards(), Vec::new);
    hashes
        .iter()
        .for_each(|&hash| by_shard[known.shard_of(hash)].clear());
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
                    by_shard[known.shard_of(hash)].push(place);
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
pub(super) fn claim(
    shard: &mut Shard,
    states: Reader,
    shares: &[Share],
    size: usize,
    number: usize,
) {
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
pub(super) fn gather(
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
