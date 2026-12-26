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
use crate::search::{
    Choices, Graph, Search, Stop, Visit, explore, forget, on_threads, real_state, usable_threads,
};
use crate::slim::{simplified, slim};
use crate::store::{Bits, FxHasher, States, held};
use crate::syntax::{Arithmetic, Operator, Span};

mod claims;
mod counters;
mod edges;
mod ends;
mod findings;
mod liveness;
mod masked;
mod traces;

use claims::*;
use counters::*;
use edges::*;
use ends::*;
use findings::*;
use liveness::*;
use masked::*;
pub use traces::*;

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
