use super::*;

// For each variable, the rule whose `limit` counts with it, if any.
pub(super) fn counter_owners(model: &Model) -> Vec<Option<usize>> {
    let mut owners = vec![None; model.variables.len()];
    for (index, rule) in model.rules.iter().enumerate() {
        if let Some((counter, _)) = rule.limit {
            owners[counter] = Some(index);
        }
    }

    owners
}

// The masked counters that the `limit` of any of these rules reads.
pub(super) fn counters_of(
    mask: &[bool],
    owners: &[Option<usize>],
    rules: &HashSet<usize>,
) -> Vec<usize> {
    (0..owners.len())
        .filter(|&v| mask[v] && owners[v].is_some_and(|rule| rules.contains(&rule)))
        .collect()
}

// Counters behind one choice that the real state behind an abstract one does not take as the abstract one does: those of its rule.
// A fallback rule applies only when no main rule does, so for one the counters of those come back too; with none at all, every counter of the stage.
pub(super) fn blamed(
    model: &Model,
    mask: &[bool],
    owners: &[Option<usize>],
    state: &State,
    rule: usize,
) -> Vec<usize> {
    let stage = &model.stages[state[0] as usize];
    let mut rules = HashSet::from([rule]);
    if stage.fallback.binary_search(&rule).is_ok() {
        rules.extend(&stage.rules);
    }

    let counters = counters_of(mask, owners, &rules);
    if !counters.is_empty() {
        return counters;
    }

    counters_of(
        mask,
        owners,
        &stage.rules.iter().chain(&stage.fallback).copied().collect(),
    )
}

// Counters behind the choices of an abstract state that it could not decide.
pub(super) fn undecided(
    model: &Model,
    mask: &[bool],
    owners: &[Option<usize>],
    state: &State,
) -> Vec<usize> {
    let masked: Vec<usize> = (0..mask.len()).filter(|&v| mask[v]).collect();
    let mut unsure = HashSet::new();
    model.each_step(
        state,
        mask,
        &masked,
        &[],
        &mut StepBuffers::default(),
        |rule, sure, _, _| {
            if !sure {
                unsure.insert(rule);
            }
        },
    );
    let counters = counters_of(mask, owners, &unsure);
    if !counters.is_empty() {
        return counters;
    }

    // A rule that failed although the abstract state was sure about it: keep every counter of this stage.
    let stage = &model.stages[state[0] as usize];
    counters_of(
        mask,
        owners,
        &stage.rules.iter().chain(&stage.fallback).copied().collect(),
    )
}

// The most states of which the choices are looked into when a claim cannot be told for sure.
pub(super) const UNSURE_STATES: usize = 64;

// From these states on, the first states with a choice that is not sure for every real state behind them.
// It looks as far as it must to find them, so it gives up the abstraction only where there are none; `stop` is asked between blocks.
pub(super) fn unsure_from(
    edges: &Edges,
    from: impl Iterator<Item = usize>,
    stop: &Stop,
) -> Vec<usize> {
    let (mut from, mut seen, mut queue) = (from, Bits::new(edges.count.len()), VecDeque::new());
    let (mut found, mut looked) = (Vec::new(), 0usize);
    // The states it starts from come first, taken one by one, so many of them cost no more than the states looked at.
    while found.len() < UNSURE_STATES {
        if looked.is_multiple_of(BLOCK) && looked > 0 && stop(0) {
            break;
        }

        let Some(at) = from
            .by_ref()
            .find(|&at| seen.add(at))
            .or_else(|| queue.pop_front())
        else {
            break;
        };

        looked += 1;
        if edges.of(at).iter().any(|to| to & SURE == 0) {
            found.push(at);
        }

        queue.extend(
            edges
                .of(at)
                .iter()
                .map(|to| (to & !SURE) as usize)
                .filter(|&to| seen.add(to)),
        );
    }

    found
}

// Searching this many states takes about a second, so counters that add fewer are not worth a hint.
pub(super) const COSTLY_STATES: usize = if cfg!(test) { 1_000 } else { 1_000_000 };

// How many rules a hint names.
pub(super) const NAMED_RULES: usize = 5;

// SplitMix64's last step: sums of what it returns are as good as different for different states.
pub(super) fn mix(value: u64) -> u64 {
    let value = value.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    value ^ (value >> 31)
}

// HyperLogLog: about how many different hashes were added, within some 3%, in 1 KB.
#[derive(Clone)]
pub(super) struct Sketch([u8; SKETCH]);

pub(super) const SKETCH: usize = 1 << 10;

impl Sketch {
    pub(super) fn add(&mut self, hash: u64) {
        let most = &mut self.0[(hash >> 54) as usize];
        *most = (*most).max((hash << 10).leading_zeros() as u8 + 1);
    }

    pub(super) fn count(&self) -> f64 {
        let size = SKETCH as f64;
        0.7213 / (1.0 + 1.079 / size) * size * size
            / self
                .0
                .iter()
                .map(|&most| 0.5f64.powi(i32::from(most)))
                .sum::<f64>()
    }
}

// Rule counters (`limit`, `optional`) that split one declared state into many.
// Worth knowing, because a model that does not need how often a rule fired can drop the `limit` and check far faster.
// None too once `stop` calls it off, which it asks before each round over the states.
pub(super) fn counter_cost(
    model: &Model,
    graph: &Graph,
    threads: usize,
    stop: &Stop,
) -> Option<Diagnostic> {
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
                kept.iter()
                    .for_each(|&v| hasher.write_i64(graph.states.value(at, v + 1)));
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
    let counters: Vec<usize> = varying
        .iter()
        .copied()
        .filter(|&v| model.variables[v].hidden)
        .collect();
    let mut rules: Vec<&[usize]> = counters
        .chunk_by(|&a, &b| model.variables[a].declaration == model.variables[b].declaration)
        .collect();

    // Counting exactly takes a round over all states for each rule, so an estimate in one round picks the ones to name.
    let unnamed = rules.len().saturating_sub(NAMED_RULES);
    if rules.len() > NAMED_RULES {
        if stop(0) {
            return None;
        }

        // A sum, so that the part of one rule can be taken out again.
        let part = |at: usize, place: usize| {
            mix((place as u64) << 32 ^ graph.states.value(at, place) as u64)
        };
        let mut sketches = vec![vec![Sketch([0; SKETCH]); rules.len()]; threads];
        on_threads(&mut sketches, |i, sketches| {
            for at in share(i) {
                let all = varying
                    .iter()
                    .fold(part(at, 0), |sum, &v| sum.wrapping_add(part(at, v + 1)));
                for (rule, sketch) in rules.iter().zip(sketches.iter_mut()) {
                    sketch.add(
                        rule.iter()
                            .fold(all, |sum, &v| sum.wrapping_sub(part(at, v + 1))),
                    );
                }
            }
        });
        let estimate = |rule: usize| {
            Sketch(std::array::from_fn(|i| {
                sketches.iter().map(|s| s[rule].0[i]).max().unwrap_or(0)
            }))
            .count()
        };
        let mut ranked: Vec<(f64, usize)> = (0..rules.len())
            .map(|rule| (estimate(rule), rule))
            .collect();
        ranked.sort_by(|a, b| a.0.total_cmp(&b.0));
        ranked.truncate(NAMED_RULES);
        ranked.sort_by_key(|(_, rule)| *rule);
        rules = ranked.into_iter().map(|(_, rule)| rules[rule]).collect();
    }

    // How much each rule's counters alone split the states, worst first.
    // Counters that follow from each other split nothing alone, but still do together.
    let mut costs: Vec<(f64, &[usize])> = rules
        .into_iter()
        .map(|rule| {
            distinct_without(&|v| rule.binary_search(&v).is_ok())
                .map(|distinct| (states as f64 / distinct as f64, rule))
        })
        .collect::<Option<_>>()?;
    costs.sort_by(|a, b| b.0.total_cmp(&a.0));
    let (_, worst) = *costs.first()?;

    // What adds the counters of a rule: its `limit`, its `total`, or its being `optional`, by the names the grounder gives them.
    let kinds: Vec<&str> = [
        ("limit(", "`limit`"),
        ("total(", "`total`"),
        ("decided(", "`optional`"),
    ]
    .into_iter()
    .filter(|(prefix, _)| {
        worst
            .iter()
            .any(|&v| model.variables[v].name.starts_with(prefix))
    })
    .map(|(_, word)| word)
    .collect();
    let what = kinds.join(" and ");
    let splits = if kinds.len() == 1 { "splits" } else { "split" };
    let mut diagnostic = Diagnostic::hint(
        format!(
            "rule counters multiply the states by {:.1}x ({visible} declared states, {states} in all)",
            states as f64 / visible as f64
        ),
        model.variables[worst[0]].declaration.clone(),
        format!("its {what} {splits} the states the most"),
    );
    for (cost, rule) in &costs {
        let declaration = &model.variables[rule[0]].declaration;
        let name = model
            .schemas
            .iter()
            .find(|s| s.span == *declaration)
            .map_or("?", |s| s.name.as_str());
        diagnostic = diagnostic.note(format!("`{name}` alone: x{cost:.1}"));
    }

    if unnamed > 0 {
        diagnostic = diagnostic.note(format!("{unnamed} more rules with counters are left out: by an estimate, each splits the states less"));
    }

    Some(diagnostic.note(format!("states that differ only in how often or whether a rule fired are searched apart; if no check needs that, drop its {what}")))
}
