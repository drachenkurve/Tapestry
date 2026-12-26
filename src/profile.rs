use std::hint::black_box;
use std::time::{Duration, Instant};

use crate::memory::{self, megabytes};
use crate::model::{Model, State};
use crate::search::{Graph, Search, forget};
use crate::store::hash;

// States whose work is done again to see what it costs, taken evenly from the whole search.
const SAMPLE: usize = 2048;
// The most bytes the sample may take, so a story with very many variables samples fewer states.
const SAMPLE_BYTES: usize = 64 << 20;
// How many rules and asserts to list.
const LISTED: usize = 10;

// An assert condition: where it is among the `invariably` or `possibly` ones, and how many states had it worked out.
pub struct Judged {
    pub name: String,
    pub invariably: bool,
    pub condition: usize,
    pub states: usize,
}

struct Cost {
    name: String,
    time: Duration,
    note: String,
}

// Where the time of a finished search went.
// The search only times its phases; what is inside them is measured afterwards on a sample, so it does not slow the search down.
// `kept` is the bytes of the edges, and of what the checks keep for each state; `labels` is what each claim is in each state.
pub fn describe(
    model: &Model,
    search: &Search,
    graph: &Graph,
    kept: (usize, usize),
    judged: &[Judged],
    labels: &[Vec<u8>],
) -> String {
    let count = graph.states.len();
    if count == 0 {
        return String::new();
    }

    let width = (graph.states.width() + model.claims.len()) * std::mem::size_of::<i64>();
    let sample = count.min(SAMPLE).min((SAMPLE_BYTES / width).max(1));
    let taken: Vec<usize> = (0..sample).map(|i| i * count / sample).collect();
    let started = Instant::now();
    let states: Vec<State> = taken.iter().map(|&at| graph.states.get(at)).collect();
    let reading = started.elapsed();
    let masked: Vec<usize> = (0..search.mask.len()).filter(|&v| search.mask[v]).collect();
    let (mut conditions, mut changes, mut lookups, mut choices) =
        (Duration::ZERO, Duration::ZERO, Duration::ZERO, 0);
    let mut costs: Vec<Cost> = Vec::new();
    let mut main_applies = vec![false; sample];
    for fallback in [false, true] {
        // A fallback rule is only tried where no main rule surely applies.
        let settled = if fallback {
            main_applies.clone()
        } else {
            vec![false; sample]
        };
        let mut by_schema = vec![Vec::new(); model.schemas.len()];
        for stage in &model.stages {
            let rules = if fallback {
                &stage.fallback
            } else {
                &stage.rules
            };
            rules
                .iter()
                .for_each(|&rule| by_schema[model.rules[rule].schema].push(rule));
        }

        for (schema, rules) in by_schema
            .iter()
            .enumerate()
            .filter(|(_, rules)| !rules.is_empty())
        {
            let stage = model.rules[rules[0]].stage as i64;
            let tried: Vec<usize> = (0..sample)
                .filter(|&i| states[i][0] == stage && !settled[i])
                .collect();
            let mut held = Vec::new();
            let started = Instant::now();
            for &i in &tried {
                let mut memo = crate::model::Memo::default();
                for &rule in rules {
                    let holds = model.applies_masked(rule, &states[i], search.mask, &mut memo);
                    if holds != Some(false) {
                        held.push((i, rule));
                        main_applies[i] |= holds == Some(true);
                    }
                }
            }

            let condition = started.elapsed();
            let (mut next, mut packed) = (State::new(), Vec::new());
            let take = |i: usize, rule: usize, next: &mut State| {
                next.clone_from(&states[i]);
                let done = model.take(rule, next).is_ok();
                masked.iter().for_each(|v| next[v + 1] = states[i][v + 1]);
                done
            };

            let started = Instant::now();
            for &(i, rule) in &held {
                black_box(take(i, rule, &mut next));
            }

            let change = started.elapsed();
            // The search looks up what the choice before it of the same state led to only once.
            let (mut last, mut last_of) = (State::new(), None);
            let started = Instant::now();
            for &(i, rule) in &held {
                if take(i, rule, &mut next) {
                    forget(model, search, &mut next);
                    if last_of == Some(i) && last == next {
                        continue;
                    }

                    last_of = Some(i);
                    last.clone_from(&next);
                    graph.states.pack(&next, &mut packed);
                    black_box(graph.states.find(hash(&packed), &packed));
                }
            }

            let lookup = started.elapsed().saturating_sub(change);
            conditions += condition;
            changes += change;
            lookups += lookup;
            choices += held.len();
            costs.push(Cost {
                name: format!("rule `{}`", model.schemas[schema].name),
                time: condition + change + lookup,
                note: format!(
                    "instances: {}, choices per state: {:.1}",
                    rules.len(),
                    held.len() as f64 / sample as f64
                ),
            });
        }
    }

    // What a condition asks to be claims stands behind the variables, as they were judged, so it takes the same way through its steps.
    let mut states = states;
    for (state, &at) in states.iter_mut().zip(&taken) {
        let variables = state.len();
        state.resize(variables + model.claims.len(), 0);
        for (claim, labels) in labels.iter().enumerate() {
            state[variables + claim] = labels.get(at).map_or(0, |&label| i64::from(label));
        }
    }

    for Judged {
        name,
        invariably,
        condition,
        states: seen,
    } in judged
    {
        let code = if *invariably {
            &model.invariably[*condition]
        } else {
            &model.possibly[*condition]
        };
        let started = Instant::now();
        states.iter().for_each(|state| {
            black_box(code.holds(state).is_ok());
        });
        let time = started.elapsed().mul_f64(*seen as f64 / count as f64);
        costs.push(Cost {
            name: format!("assert `{name}`"),
            time,
            note: format!("steps: {}", code.steps.len()),
        });
    }

    // The sample says how trying rules divides; the search says how long it took, on all its threads.
    let whole = (reading + conditions + changes + lookups)
        .as_secs_f64()
        .max(f64::MIN_POSITIVE);
    let scale = graph.phases[0].as_secs_f64() / whole;
    let line = |time: f64, name: &str| format!("{time:8.2} s  {name}\n");
    let [trying, telling, collecting, judging] = graph.phases.map(|time| time.as_secs_f64());
    let mut out = format!(
        "{count} states, {} bytes each, choices per state: {:.1}\n",
        graph.states.size() * 4,
        choices as f64 / sample as f64
    );
    // What the last search holds at its end, as allocated; the work of a batch comes and goes beside it, so the parts do not add up to the peak.
    let (stored, tables) = graph.states.bytes();
    let parts = [
        ("stored states", stored),
        ("lookup tables", tables),
        ("search paths", graph.path_bytes()),
        ("edges", kept.0),
        ("what the checks keep per state", kept.1),
    ];
    out += &format!(
        "memory: {} at most\n  held at the end of the search:\n",
        megabytes(memory::peak())
    );
    parts
        .iter()
        .for_each(|(name, bytes)| out += &format!("  {:>9}  {name}\n", megabytes(Some(*bytes))));
    out += &format!(
        "  the work of one batch: {} at most\n",
        megabytes(Some(graph.buffers))
    );

    out += &line(trying, "trying rules, of which about:");
    let parts = [
        ("reading states", reading),
        ("conditions", conditions),
        ("changes", changes),
        ("looking up next states", lookups),
    ];
    parts
        .iter()
        .for_each(|(name, time)| out += &format!("  {}", line(time.as_secs_f64() * scale, name)));
    out += &line(telling, "telling new states apart");
    out += &line(collecting, "collecting new states");
    out += &line(judging, "judging states");

    costs.sort_by_key(|cost| std::cmp::Reverse(cost.time));
    out += &format!("most costly, estimated from {sample} states:\n");
    for Cost { name, time, note } in costs.iter().take(LISTED) {
        out += &line(time.as_secs_f64() * scale, &format!("{name} ({note})"));
    }

    out
}
