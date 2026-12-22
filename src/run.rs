use std::collections::BTreeMap;
use std::io::{BufRead, Write};
use std::sync::atomic::AtomicBool;

use crate::model::{Fault, Model, State, ValueKind};
use crate::report::Report;
use crate::search::{Choices, Search, Visit, explore};
use crate::store::Bits;

// A play that is still going after this many steps counts as endless.
const STEP_LIMIT: usize = 100_000;

// SplitMix64: small, seedable and good enough for picking choices.
pub struct Random(u64);

impl Random {
    pub fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

enum Outcome {
    Ending(usize),
    DeadEnd,
    // The ending could not be worked out.
    Failed(Box<Fault>),
    Stuck,
    TooLong,
}

// Plays `runs` games picking among valid choices by rule weight and reports how they end.
pub fn random(model: &Model, checkpoint: usize, runs: usize, random: &mut Random) -> String {
    let mut outcomes: BTreeMap<String, usize> = BTreeMap::new();
    let mut total_steps = 0;
    let values: Vec<usize> = (0..model.variables.len()).filter(|&v| model.variables[v].kind == ValueKind::Int && !model.variables[v].hidden).collect();
    // The least, the sum and the most of each.
    let mut finals: Vec<Option<(i64, i128, i64)>> = vec![None; values.len()];
    let mut report = Report::default();
    for _ in 0..runs {
        let mut state = model.checkpoints[checkpoint].state.clone();
        let mut steps = 0;
        let outcome = loop {
            let choices = model.steps(&state);
            if choices.is_empty() {
                break match model.ending(&state) {
                    Ok(Some(ending)) => report.add(model, ending, &state).map_or_else(Outcome::Failed, |()| Outcome::Ending(ending)),
                    Ok(None) => Outcome::DeadEnd,
                    Err(fault) => Outcome::Failed(fault),
                };
            }

            let valid: Vec<(u32, State)> = choices.into_iter().filter_map(|choice| choice.next.ok().map(|next| (model.rules[choice.rule].weight, next))).collect();
            if valid.is_empty() {
                break Outcome::Stuck;
            }

            if steps == STEP_LIMIT {
                break Outcome::TooLong;
            }

            // Weighted pick: a rule with `weight 3` is three times as likely as one with the default 1.
            let total: u64 = valid.iter().map(|(weight, _)| u64::from(*weight)).sum();
            let mut pick = random.below(total);
            let chosen = valid.iter().find(|(weight, _)| {
                let hit = pick < u64::from(*weight);
                pick = pick.saturating_sub(u64::from(*weight));
                hit
            });

            state = chosen.map_or_else(|| valid[0].1.clone(), |(_, next)| next.clone());
            steps += 1;
        };

        let label = match outcome {
            Outcome::Ending(ending) => format!("ending `{}`", model.endings[ending].name),
            Outcome::DeadEnd => "dead end".to_string(),
            Outcome::Failed(fault) => format!("stuck: the ending {}", fault.brief()),
            Outcome::Stuck => "stuck: every choice goes out of range or fails".to_string(),
            Outcome::TooLong => format!("no end after {STEP_LIMIT} steps"),
        };

        *outcomes.entry(label).or_default() += 1;
        total_steps += steps;
        for (i, &variable) in values.iter().enumerate() {
            let value = state[variable + 1];
            let (least, sum, most) = finals[i].unwrap_or((value, 0, value));
            finals[i] = Some((least.min(value), sum + i128::from(value), most.max(value)));
        }
    }

    let mut out = format!("{runs} random plays from `{}`\n", model.checkpoints[checkpoint].name);
    let mut sorted: Vec<_> = outcomes.into_iter().collect();
    sorted.sort_by_key(|entry| std::cmp::Reverse(entry.1));
    for (label, n) in sorted {
        out += &format!("  {:>6.2}%  {label} ({n})\n", 100.0 * n as f64 / runs as f64);
    }

    for (index, ending) in model.endings.iter().enumerate() {
        let lines = report.averages(model, index);
        if !lines.is_empty() {
            out += &format!("ending `{}` prints (min / average / max):\n", ending.name);
            lines.iter().for_each(|line| out += &format!("  {line}\n"));
        }
    }

    out += &format!("average length: {:.1} steps\n", total_steps as f64 / runs.max(1) as f64);
    if !values.is_empty() {
        out += "final ints (min / average / max):\n";
    }

    for (i, &variable) in values.iter().enumerate() {
        let (least, sum, most) = finals[i].unwrap_or_default();
        out += &format!("  {}: {least} / {:.2} / {most}\n", model.variables[variable].name, sum as f64 / runs.max(1) as f64);
    }

    out
}

// Step-by-step play on the terminal: pick a numbered choice, `u` undoes, 0 quits.
pub fn play(model: &Model, checkpoint: usize, input: &mut impl BufRead, output: &mut impl Write) -> std::io::Result<()> {
    let mut state = model.checkpoints[checkpoint].state.clone();
    let mut history: Vec<State> = Vec::new();
    for line in &model.checkpoints[checkpoint].printed {
        writeln!(output, "{line}")?;
    }

    loop {
        writeln!(output, "\n{}", model.describe_state(&state))?;
        let choices = model.steps(&state);
        if choices.is_empty() {
            match model.ending(&state) {
                Ok(Some(ending)) => {
                    let ending = &model.endings[ending];
                    writeln!(output, "ending `{}`", ending.name)?;
                    for line in model.printed(&ending.report, &state) {
                        writeln!(output, "{line}")?;
                    }
                }
                Ok(None) => writeln!(output, "dead end: no rule applies and no ending matches")?,
                Err(fault) => writeln!(output, "stuck: the ending {}", fault.brief())?,
            }

            return Ok(());
        }

        for (i, choice) in choices.iter().enumerate() {
            let note = choice.next.as_ref().err().map_or_else(String::new, |fault| format!("  ({})", fault.brief()));
            writeln!(output, "  {}: {}{note}", i + 1, model.rule_label(choice.rule))?;
        }

        let undo = if history.is_empty() { "" } else { ", u: undo" };
        write!(output, "choice (0: quit{undo})> ")?;
        output.flush()?;

        let mut line = String::new();
        if input.read_line(&mut line)? == 0 {
            return Ok(());
        }

        let line = line.trim();
        if line == "u" {
            if let Some(previous) = history.pop() {
                state = previous;
            }

            continue;
        }

        match line.parse::<usize>() {
            Ok(0) => return Ok(()),
            Ok(n) if n <= choices.len() => match &choices[n - 1].next {
                Ok(next) => {
                    for line in model.printed(&model.rules[choices[n - 1].rule].changes, &state) {
                        writeln!(output, "{line}")?;
                    }

                    history.push(std::mem::replace(&mut state, next.clone()));
                }
                Err(fault) => writeln!(output, "that choice {}", fault.brief())?,
            },
            _ => writeln!(output, "enter a number from 0 to {}", choices.len())?,
        }
    }
}

#[derive(Default)]
struct Drawn {
    terminal: Vec<bool>,
    // From, to and the rule between them.
    edges: Vec<(usize, usize, usize)>,
}

impl Visit for Drawn {
    fn visit(&mut self, at: usize, _: &State, choices: &Choices, _: bool, _: bool) {
        self.terminal.push(choices.is_empty());
        self.edges.extend(choices.iter().filter_map(|(rule, _, next)| next.as_ref().ok().map(|&to| (at, to, *rule))));
    }

    fn edges(&self) -> usize {
        self.edges.len()
    }

    fn join(&mut self, later: Self) {
        self.terminal.extend(later.terminal);
        self.edges.extend(later.edges);
    }
}

// The full state graph in GraphViz format; endings are double circles, dead ends red.
pub fn dot(model: &Model, limit: usize) -> Result<String, String> {
    // Every state as it is: the graph is for reading.
    let search = Search { mask: &vec![false; model.variables.len()], forgotten: &vec![Bits::default(); model.stages.len()], limit, threads: 1, stop: &AtomicBool::new(false) };
    let (graph, Drawn { terminal, edges }) = explore(model, &search, Drawn::default);
    if let Some(stopped) = graph.truncated {
        return Err(format!("{stopped}; narrow the model or raise --limit"));
    }

    let escape = |text: &str| text.replace('"', "\\\"");
    let mut out = String::from("digraph tapestry {\n  node [shape=box, fontsize=10];\n");
    for (i, state) in graph.states.iter().enumerate() {
        let style = match (terminal[i], model.ending(&state).ok().flatten()) {
            (true, Some(ending)) => format!(", shape=doublecircle, xlabel=\"{}\"", escape(&model.endings[ending].name)),
            (true, None) => ", color=red".to_string(),
            _ => String::new(),
        };

        let root = if graph.parent(i).is_none() { ", penwidth=2" } else { "" };
        out += &format!("  s{i} [label=\"{}\"{style}{root}];\n", escape(&model.describe_state(&state)));
    }

    for &(from, to, rule) in &edges {
        out += &format!("  s{from} -> s{to} [label=\"{}\"];\n", escape(&model.rule_label(rule)));
    }

    out += "}\n";
    Ok(out)
}
