use std::collections::BTreeMap;

use crate::model::{Fault, Model, Part, State, ValueKind};

// Every value one part of a `print` had over the plays that reached it.
#[derive(Debug, Clone, Copy, Default)]
struct Shown {
    count: usize,
    sum: i128,
    // The least and the most; None before the first.
    range: Option<(i64, i64)>,
}

// What the endings print, put together over many plays.
#[derive(Default)]
pub struct Report {
    // For each ending and `print` that a play reached, each part: a number under one key, a bool or enum value under its own.
    prints: BTreeMap<(usize, usize), Vec<BTreeMap<i64, Shown>>>,
}

impl Report {
    // Adds what an ending prints in one state.
    pub fn add(&mut self, model: &Model, ending: usize, state: &State) -> Result<(), Box<Fault>> {
        let changes = &model.endings[ending].report;
        if changes.is_empty() {
            return Ok(());
        }

        model.apply_into(changes, &mut state.clone(), &mut |at, parts, state| {
            let print = self
                .prints
                .entry((ending, at))
                .or_insert_with(|| vec![BTreeMap::new(); parts.len()]);
            for (part, all) in parts.iter().zip(print) {
                let (value, kind) = match part {
                    Part::Text(_) => continue,
                    Part::Value(code, kind) => (code.value(state)?, *kind),
                    Part::Stage => (state[0], ValueKind::Stage),
                };
                let shown = all
                    .entry(if kind == ValueKind::Int { 0 } else { value })
                    .or_default();
                let (least, most) = shown.range.unwrap_or((value, value));
                *shown = Shown {
                    count: shown.count + 1,
                    sum: shown.sum + i128::from(value),
                    range: Some((least.min(value), most.max(value))),
                };
            }

            Ok(())
        })
    }

    // Works out what an ending prints without keeping it, for the faults it may have.
    pub fn check(model: &Model, ending: usize, state: &State) -> Result<(), Box<Fault>> {
        model.apply_into(
            &model.endings[ending].report,
            &mut state.clone(),
            &mut |_, parts, state| {
                parts.iter().try_for_each(|part| {
                    if let Part::Value(code, _) = part {
                        code.value(state).map(|_| ())
                    } else {
                        Ok(())
                    }
                })
            },
        )
    }

    pub fn join(&mut self, later: Report) {
        for (print, parts) in later.prints {
            let Some(known) = self.prints.get_mut(&print) else {
                self.prints.insert(print, parts);
                continue;
            };

            for (all, more) in known.iter_mut().zip(parts) {
                for (key, more) in more {
                    let shown = all.entry(key).or_default();
                    let range = match (shown.range, more.range) {
                        (Some((a, b)), Some((c, d))) => Some((a.min(c), b.max(d))),
                        (range, None) | (None, range) => range,
                    };
                    *shown = Shown {
                        count: shown.count + more.count,
                        sum: shown.sum + more.sum,
                        range,
                    };
                }
            }
        }
    }

    // Each line an ending prints, with `[least, most]` for a number and `{a, b}` for other values that differ.
    pub fn ranges(&self, model: &Model, ending: usize) -> Vec<String> {
        self.lines(model, ending, |kind, all| {
            match (kind, all.values().next().and_then(|shown| shown.range)) {
                (ValueKind::Int, Some((least, most))) if least == most => least.to_string(),
                (ValueKind::Int, Some((least, most))) => format!("[{least}, {most}]"),
                _ if all.len() == 1 => all.keys().map(|&value| model.format(kind, value)).collect(),
                _ => format!(
                    "{{{}}}",
                    all.keys()
                        .map(|&value| model.format(kind, value))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            }
        })
    }

    // The same with the least, average and most of a number, and how often each other value came.
    pub fn averages(&self, model: &Model, ending: usize) -> Vec<String> {
        self.lines(model, ending, |kind, all| {
            match (kind, all.values().next()) {
                (
                    ValueKind::Int,
                    Some(Shown {
                        count,
                        sum,
                        range: Some((least, most)),
                    }),
                ) => format!("{least} / {:.2} / {most}", *sum as f64 / *count as f64),
                _ => {
                    let total: usize = all.values().map(|shown| shown.count).sum();
                    all.iter()
                        .map(|(&value, shown)| {
                            format!(
                                "{} {:.0}%",
                                model.format(kind, value),
                                100.0 * shown.count as f64 / total as f64
                            )
                        })
                        .collect::<Vec<_>>()
                        .join(", ")
                }
            }
        })
    }

    fn lines(
        &self,
        model: &Model,
        ending: usize,
        show: impl Fn(ValueKind, &BTreeMap<i64, Shown>) -> String,
    ) -> Vec<String> {
        let changes = &model.endings[ending].report;
        let line = |(&(_, at), print): (&(usize, usize), &Vec<BTreeMap<i64, Shown>>)| {
            let crate::model::Change::Print(parts) = &changes[at] else {
                return String::new();
            };

            let shown = parts.iter().zip(print).map(|(part, all)| match part {
                Part::Text(text) => text.clone(),
                Part::Value(_, kind) => show(*kind, all),
                Part::Stage => show(ValueKind::Stage, all),
            });
            shown.collect()
        };
        self.prints
            .range((ending, 0)..(ending + 1, 0))
            .map(line)
            .collect()
    }
}
