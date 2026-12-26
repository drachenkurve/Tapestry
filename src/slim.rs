use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap, HashSet};
use std::sync::Arc;

use crate::model::{Change, Code, Model, Op, Part, ReadSets, Rule};

mod settle;
mod unused;

pub use settle::*;
use unused::*;

const NEVER: [Op; 1] = [Op::Constant(false)];
const ALWAYS: [Op; 1] = [Op::Constant(true)];

// The same story for the search, without what is settled before it starts: conditions that never change, rules that never apply
// and variables that keep their start value. Rules, stages, endings, asserts and checkpoints keep their numbers.
pub fn slim(model: &Model) -> Model {
    let mut model = model.clone();
    let count = model.variables.len();
    let starts_fixed: Vec<bool> = model
        .variables
        .iter()
        .enumerate()
        .map(|(v, variable)| {
            model
                .checkpoints
                .iter()
                .all(|checkpoint| checkpoint.state[v + 1] == variable.initial)
        })
        .collect();
    let mut writes = vec![0usize; count];
    model
        .rules
        .iter()
        .flat_map(written)
        .for_each(|variable| writes[variable] += 1);
    let mut fixed: Vec<Option<i64>> = (0..count)
        .map(|v| (writes[v] == 0 && starts_fixed[v]).then_some(model.variables[v].initial))
        .collect();

    // A rule that never applies writes nothing, and neither does a block never taken, which can fix more variables, which can settle more conditions.
    // Only the conditions decide what is written, so only they are settled again, each after variables it reads are fixed; the rest is settled once at the end.
    let mut flows: Vec<Flow> = Vec::with_capacity(model.rules.len());
    let mut readers: Vec<Vec<usize>> = vec![Vec::new(); count];
    let mut waiting: Vec<Waiting> = Vec::new();
    let mut sets = ReadSets::default();
    let mut left: Vec<usize> = Vec::new();
    let initial: Vec<i64> = model
        .variables
        .iter()
        .map(|variable| variable.initial)
        .collect();
    // A rule of a stage that no play gets to never applies, so what it writes fixes nothing.
    let reached = reached_stages(&model);
    let mut in_reached = vec![false; model.rules.len()];
    for stage in model
        .stages
        .iter()
        .zip(&reached)
        .filter(|(_, reached)| **reached)
        .map(|(stage, _)| stage)
    {
        stage
            .rules
            .iter()
            .chain(&stage.fallback)
            .for_each(|&rule| in_reached[rule] = true);
    }

    let fix = |variable: usize,
               writes: &mut [usize],
               fixed: &mut [Option<i64>],
               left: &mut Vec<usize>| {
        writes[variable] -= 1;
        if writes[variable] == 0 && starts_fixed[variable] && fixed[variable].is_none() {
            fixed[variable] = Some(initial[variable]);
            left.push(variable);
        }
    };
    for (index, rule) in model.rules.iter_mut().enumerate() {
        if !in_reached[index] {
            rule.condition = Code::new(NEVER.to_vec());
        }

        settle_condition(&mut rule.condition, &fixed);
        for change in &mut rule.changes {
            if let Change::Unless(condition, _) = change {
                settle_condition(condition, &fixed);
            }
        }

        let parts = std::iter::once((CONDITION, &rule.condition)).chain(
            rule.changes.iter().enumerate().filter_map(|(at, change)| {
                if let Change::Unless(condition, _) = change {
                    Some((at, condition))
                } else {
                    None
                }
            }),
        );
        for (part, code) in parts {
            let mut read: Vec<usize> = sets
                .of(code)
                .into_iter()
                .filter(|&variable| variable < count)
                .collect();
            read.sort_unstable();
            read.dedup();
            read.iter()
                .for_each(|&variable| readers[variable].push(waiting.len()));
            waiting.push(Waiting {
                rule: index,
                part,
                unfixed: read.len(),
                fixed: 0,
                steps: code.steps.len(),
            });
        }

        let flow = Flow::new(&rule.changes);
        for (at, change) in rule.changes.iter().enumerate() {
            if let Change::Update { variable, .. } | Change::Set { variable, .. } = change
                && !flow.reached[at]
            {
                fix(*variable, &mut writes, &mut fixed, &mut left);
            }
        }

        flows.push(flow);
        if rule.condition.steps == NEVER {
            flows[index].cut(&rule.changes, ENTRY, &mut |variable| {
                fix(variable, &mut writes, &mut fixed, &mut left)
            });
        }
    }

    // A condition is settled again once half of what it still reads is fixed, so a long one is settled only a few times.
    // The others wait until nothing else is left, and then the shortest goes first, as it costs the least and may fix more.
    let mut ready: Vec<usize> = Vec::new();
    let mut later: BinaryHeap<Reverse<(usize, usize)>> = BinaryHeap::new();
    loop {
        if let Some(variable) = left.pop() {
            for reader in std::mem::take(&mut readers[variable]) {
                let part = &mut waiting[reader];
                part.fixed += 1;
                if part.fixed * 2 >= part.unfixed {
                    ready.push(reader);
                } else if part.fixed == 1 {
                    later.push(Reverse((part.steps, reader)));
                }
            }

            continue;
        }

        let Some(reader) = ready
            .pop()
            .or_else(|| later.pop().map(|Reverse((_, reader))| reader))
        else {
            break;
        };

        let Waiting {
            rule: index,
            part,
            fixed: newly,
            ..
        } = waiting[reader];
        if newly == 0 {
            continue;
        }

        waiting[reader].unfixed -= newly;
        waiting[reader].fixed = 0;
        let rule = &mut model.rules[index];
        if part == CONDITION {
            let before = rule.condition.steps == NEVER;
            settle_condition(&mut rule.condition, &fixed);
            waiting[reader].steps = rule.condition.steps.len();
            if !before && rule.condition.steps == NEVER {
                flows[index].cut(&rule.changes, ENTRY, &mut |variable| {
                    fix(variable, &mut writes, &mut fixed, &mut left)
                });
            }

            continue;
        }

        if !flows[index].reached[part] {
            continue;
        }

        let Change::Unless(condition, to) = &mut rule.changes[part] else {
            continue;
        };

        let before = decided(condition);
        settle_condition(condition, &fixed);
        waiting[reader].steps = condition.steps.len();
        // A condition that never holds leaves out the block after it, and one that always holds the jump past it.
        let cut = match (before, decided(condition)) {
            (None, Some(false)) => Some(part + 1),
            (None, Some(true)) => Some(*to),
            _ => None,
        };
        if let Some(cut) = cut {
            flows[index].cut(&rule.changes, cut, &mut |variable| {
                fix(variable, &mut writes, &mut fixed, &mut left)
            });
        }
    }

    model
        .rules
        .iter_mut()
        .for_each(|rule| settle_rule(rule, &fixed));
    let mut writes = vec![0usize; count];
    model
        .rules
        .iter()
        .flat_map(written)
        .for_each(|variable| writes[variable] += 1);

    model
        .invariably
        .iter_mut()
        .chain(&mut model.possibly)
        .chain(&mut model.nested)
        .for_each(|condition| settle_condition(condition, &fixed));
    let rules = &model.rules;
    for stage in &mut model.stages {
        for list in [&mut stage.rules, &mut stage.fallback] {
            list.retain(|&rule| rules[rule].condition.steps != NEVER);
        }
    }

    drop_unused(&mut model, &writes);
    model
}

// The stages a play can be in: those of the checkpoints, and those a rule of one of them moves to.
fn reached_stages(model: &Model) -> Vec<bool> {
    let mut reached = vec![false; model.stages.len()];
    let mut left: Vec<usize> = model
        .checkpoints
        .iter()
        .map(|checkpoint| checkpoint.state[0] as usize)
        .collect();
    while let Some(stage) = left.pop() {
        if std::mem::replace(&mut reached[stage], true) {
            continue;
        }

        for &rule in model.stages[stage]
            .rules
            .iter()
            .chain(&model.stages[stage].fallback)
        {
            left.extend(model.rules[rule].changes.iter().filter_map(|change| {
                if let Change::Move(to) = change {
                    Some(*to)
                } else {
                    None
                }
            }));
        }
    }

    reached
}

// The part of a rule that is its condition, and the place before its first change.
const CONDITION: usize = usize::MAX;
const ENTRY: usize = usize::MAX;

// A condition of a rule that reads variables: how many of them are not fixed as it was last settled, how many were fixed since, and its length then.
struct Waiting {
    rule: usize,
    part: usize,
    unfixed: usize,
    fixed: usize,
    steps: usize,
}

// Which changes of a rule can be taken, with how many ways lead to each place: one past the changes is where they end.
// The ways only lead forward, so a place no way leads to any more is never taken, and neither is what only it leads to.
struct Flow {
    ways: Vec<u32>,
    reached: Vec<bool>,
}

impl Flow {
    fn new(changes: &[Change]) -> Self {
        let mut flow = Flow {
            ways: vec![0; changes.len() + 1],
            reached: vec![false; changes.len() + 1],
        };
        flow.ways[0] = 1;
        for at in 0..changes.len() {
            flow.reached[at] = flow.ways[at] > 0;
            if flow.reached[at] {
                leads(changes, at)
                    .into_iter()
                    .flatten()
                    .for_each(|to| flow.ways[to] += 1);
            }
        }

        flow.reached[changes.len()] = flow.ways[changes.len()] > 0;
        flow
    }

    // Takes away one way to a place, from the start of the rule with ENTRY, and with it what is no longer taken; each write left out is told.
    fn cut(&mut self, changes: &[Change], to: usize, left_out: &mut impl FnMut(usize)) {
        // The way asked for, then those of each place no longer taken.
        let mut lost = vec![if to == ENTRY { 0 } else { to }];
        while let Some(at) = lost.pop() {
            self.ways[at] -= 1;
            if self.ways[at] > 0 || !self.reached[at] {
                continue;
            }

            self.reached[at] = false;
            let Some(change) = changes.get(at) else {
                continue;
            };

            if let Change::Update { variable, .. } | Change::Set { variable, .. } = change {
                left_out(*variable);
            }

            lost.extend(leads(changes, at).into_iter().flatten());
        }
    }
}

// Where a change leads, as its condition is settled now.
fn leads(changes: &[Change], at: usize) -> [Option<usize>; 2] {
    match &changes[at] {
        Change::Unless(condition, to) => match decided(condition) {
            Some(false) => [Some(*to), None],
            Some(true) => [Some(at + 1), None],
            None => [Some(at + 1), Some(*to)],
        },
        Change::Skip(to) => [Some(*to), None],
        _ => [Some(at + 1), None],
    }
}

// Whether a settled condition always or never holds, if it is one of those.
fn decided(condition: &Code) -> Option<bool> {
    match condition.steps.as_slice() {
        steps if steps == NEVER => Some(false),
        steps if steps == ALWAYS => Some(true),
        _ => None,
    }
}
