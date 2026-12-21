use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};

use crate::diagnostic::Diagnostic;
use crate::model::{Change, Check, Condition, Model, Number, RangeError, State, ValueKind};
use crate::parse::Span;

// Stops the search before memory runs out on a model that is too loose.
const STATE_LIMIT: usize = 2_000_000;

pub struct Summary {
    pub states: usize,
    pub reached: Vec<String>,
    // For each reached ending, how many distinct end states from `start` land on it.
    pub end_states: Vec<usize>,
}

// What one visited state offers: the rule and either the next state's index or the range error it hits.
pub type Choices = [(usize, Result<usize, RangeError>)];

// Every state reachable from any checkpoint, with the shortest way it was first reached.
// Edges are not kept: callers collect what they need from the choices they visit.
pub struct Graph {
    pub states: Vec<State>,
    pub parent: Vec<Option<(usize, usize)>>,
    pub root: Vec<usize>,
    pub truncated: bool,
}

// FxHash: states are small integer vectors from our own model, so a fast non-keyed hash is enough.
#[derive(Default, Clone, Copy)]
struct FxHasher(u64);

impl Hasher for FxHasher {
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(word));
        }
    }

    fn write_u64(&mut self, value: u64) {
        self.0 = (self.0.rotate_left(5) ^ value).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }

    fn write_i64(&mut self, value: i64) {
        self.write_u64(value as u64);
    }

    fn write_usize(&mut self, value: usize) {
        self.write_u64(value as u64);
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

type FxBuild = BuildHasherDefault<FxHasher>;

#[derive(Default)]
struct Findings {
    dead_end: Option<usize>,
    ending_at: Vec<Option<usize>>,
    // Distinct end states from `start` per ending, told apart only by what the writer declared.
    end_states: Vec<HashSet<State>>,
    // First state that breaks each `always`, and first state from `start` that satisfies each `sometimes`.
    always_broken: Vec<Option<usize>>,
    sometimes_at: Vec<Option<usize>>,
    // First state from `start` where a rule schema fires, and the rule instance.
    fired_from_start: Vec<Option<(usize, usize)>>,
    range_hits: Vec<Option<(usize, RangeError)>>,
    fired: Vec<bool>,
    terminal: Vec<bool>,
    // States from `start` where the play is over, whatever ending they reach.
    ends_from_start: Vec<usize>,
}

// Breadth-first, so each reported trace is a shortest one.
// The `start` checkpoint is explored first; only it decides whether an ending is reachable.
pub fn explore(model: &Model, limit: usize, mut visit: impl FnMut(usize, &State, &Choices, bool)) -> Graph {
    let mut graph = Graph { states: Vec::new(), parent: Vec::new(), root: Vec::new(), truncated: false };
    let mut index: HashMap<State, usize, FxBuild> = HashMap::default();
    let mut head = 0;
    for (checkpoint_index, checkpoint) in model.checkpoints.iter().enumerate() {
        if !index.contains_key(&checkpoint.state) {
            index.insert(checkpoint.state.clone(), graph.states.len());
            graph.states.push(checkpoint.state.clone());
            graph.parent.push(None);
            graph.root.push(checkpoint_index);
        }

        while head < graph.states.len() {
            if graph.states.len() > limit {
                graph.truncated = true;
                return graph;
            }

            let at = head;
            head += 1;

            let current = graph.states[at].clone();
            let mut choices = Vec::new();
            for step in model.steps(&current) {
                let next = match step.next {
                    Ok(next) => next,
                    Err(error) => {
                        choices.push((step.rule, Err(error)));
                        continue;
                    }
                };

                let next_index = match index.get(&next) {
                    Some(&known) => known,
                    None => {
                        index.insert(next.clone(), graph.states.len());
                        graph.states.push(next);
                        graph.parent.push(Some((at, step.rule)));
                        graph.root.push(graph.root[at]);
                        graph.states.len() - 1
                    }
                };

                choices.push((step.rule, Ok(next_index)));
            }

            visit(at, &current, &choices, checkpoint_index == 0);
        }
    }

    graph
}

pub fn trace(model: &Model, graph: &Graph, mut at: usize) -> String {
    let mut steps = Vec::new();
    while let Some((previous, rule)) = graph.parent[at] {
        steps.push(model.rule_label(rule));
        at = previous;
    }

    steps.reverse();
    let checkpoint = &model.checkpoints[graph.root[at]];
    let mut out = if graph.root[at] == 0 {
        format!("trace: start `{}`", model.stages[checkpoint.state[0] as usize].name)
    } else {
        format!("trace: checkpoint `{}`", checkpoint.name)
    };

    for step in steps {
        out += &format!(" -> {step}");
    }

    out
}

pub fn check(model: &Model) -> (Vec<Diagnostic>, Summary) {
    let mut findings = Findings {
        ending_at: vec![None; model.endings.len()],
        end_states: vec![HashSet::new(); model.endings.len()],
        always_broken: vec![None; model.always.len()],
        sometimes_at: vec![None; model.sometimes.len()],
        range_hits: vec![None; model.rules.len()],
        fired: vec![false; model.schemas.len()],
        fired_from_start: vec![None; model.schemas.len()],
        ..Findings::default()
    };

    let mut edges: Vec<(u32, u32)> = Vec::new();
    let graph = explore(model, STATE_LIMIT, |at, state, choices, from_start| {
        // A state whose every choice goes out of range is stuck, and that is reported as a range error.
        findings.terminal.push(choices.iter().all(|(_, next)| next.is_err()));
        for (i, condition) in model.always.iter().enumerate() {
            if findings.always_broken[i].is_none() && !condition.evaluate(state) {
                findings.always_broken[i] = Some(at);
            }
        }

        for (i, condition) in model.sometimes.iter().enumerate() {
            if from_start && findings.sometimes_at[i].is_none() && condition.evaluate(state) {
                findings.sometimes_at[i] = Some(at);
            }
        }

        // Many rules can lead to the same next state; the loop check needs each pair once.
        let first_edge = edges.len();
        for (_, next) in choices {
            if let Ok(next) = next
                && !edges[first_edge..].iter().any(|&(_, to)| to == *next as u32)
            {
                edges.push((at as u32, *next as u32));
            }
        }

        for (rule, next) in choices {
            let schema = model.rules[*rule].schema;
            findings.fired[schema] = true;
            if from_start && next.is_ok() {
                findings.fired_from_start[schema].get_or_insert((at, *rule));
            }

            if let Err(error) = next {
                findings.range_hits[*rule].get_or_insert((at, error.clone()));
            }
        }

        if !choices.is_empty() {
            return;
        }

        // No rule applies: the play is over, so it must land on an ending.
        if from_start {
            findings.ends_from_start.push(at);
        }

        match model.ending(state) {
            Some(ending) if from_start => {
                findings.ending_at[ending].get_or_insert(at);
                findings.end_states[ending].insert(model.visible(state));
            }
            Some(_) => {}
            None => {
                findings.dead_end.get_or_insert(at);
            }
        }
    });

    let mut diagnostics = Vec::new();
    if graph.truncated {
        diagnostics.push(Diagnostic::error(format!("state space is larger than {STATE_LIMIT} states"), 0..0, "search stopped")
            .note("narrow int ranges or split the story into smaller files"));
    }

    let describe = |at: usize| format!("state: {}", model.describe_state(&graph.states[at]));
    if let Some(at) = findings.dead_end {
        let stage = &model.stages[graph.states[at][0] as usize];
        diagnostics.push(Diagnostic::error("dead end: no rule applies and no ending matches", stage.span.clone(), "play gets stuck in this stage")
            .note(trace(model, &graph, at))
            .note(describe(at)));
    }

    if !graph.truncated
        && let Some(at) = endless(&edges, &findings.terminal)
    {
        let stage = &model.stages[graph.states[at][0] as usize];
        diagnostics.push(Diagnostic::error("endless loop: no ending can be reached from here", stage.span.clone(), "play loops forever in this stage")
            .note(trace(model, &graph, at))
            .note(describe(at)));
    }

    // Rules and endings an assert talks about keep quiet about never firing or being unreachable; the assert decides.
    let (mut asserted_rules, mut asserted_endings) = (HashSet::new(), HashSet::new());
    for assert in &model.asserts {
        for leaf in assert.check.leaves() {
            match leaf {
                Check::Fires(schema) => {
                    asserted_rules.insert(*schema);
                }
                Check::Reachable(ending) => {
                    asserted_endings.insert(*ending);
                }
                _ => {}
            }
        }
    }

    if !graph.truncated {
        for assert in &model.asserts {
            let holds = |leaf: &Check| match leaf {
                Check::Always(i) => findings.always_broken[*i].is_none(),
                Check::Sometimes(i) => findings.sometimes_at[*i].is_some(),
                Check::Reachable(e) => findings.ending_at[*e].is_some(),
                Check::Fires(s) => findings.fired_from_start[*s].is_some(),
                _ => unreachable!(),
            };

            if assert.check.evaluate(&holds) {
                continue;
            }

            let mut diagnostic = Diagnostic::error(format!("assert `{}` failed", assert.name), assert.span.clone(), "does not hold");
            for leaf in assert.check.leaves() {
                diagnostic = match leaf {
                    Check::Always(i) => match findings.always_broken[*i] {
                        Some(at) => diagnostic.note("`always` is broken").note(trace(model, &graph, at)).note(describe(at)),
                        None => diagnostic.note("`always` holds in every state"),
                    },
                    Check::Sometimes(i) => match findings.sometimes_at[*i] {
                        Some(at) => diagnostic.note("`sometimes` holds").note(trace(model, &graph, at)),
                        None => diagnostic.note("`sometimes` never holds in a play from `start`"),
                    },
                    Check::Reachable(e) => match findings.ending_at[*e] {
                        Some(at) => diagnostic.note(format!("ending `{}` is reached", model.endings[*e].name)).note(trace(model, &graph, at)),
                        None => diagnostic.note(format!("ending `{}` is never reached", model.endings[*e].name)),
                    },
                    Check::Fires(s) => match findings.fired_from_start[*s] {
                        Some((at, rule)) => diagnostic
                            .note(format!("rule `{}` fires", model.schemas[*s].name))
                            .note(format!("{} -> {}", trace(model, &graph, at), model.rule_label(rule))),
                        None => diagnostic.note(format!("rule `{}` never fires in a play from `start`", model.schemas[*s].name)),
                    },
                    _ => diagnostic,
                };
            }

            diagnostics.push(diagnostic);
        }
    }

    // One report per written effect, not per grounded rule instance.
    let mut reported = HashSet::new();
    for (rule, hit) in findings.range_hits.iter().enumerate() {
        let Some((at, error)) = hit else {
            continue;
        };

        if !reported.insert((model.rules[rule].schema, error.span.start)) {
            continue;
        }

        diagnostics.push(error.diagnostic(model).note(format!("{} -> {}", trace(model, &graph, *at), model.rule_label(rule))).note(describe(*at)));
    }

    if !graph.truncated {
        for (index, (ending, at)) in model.endings.iter().zip(&findings.ending_at).enumerate() {
            if at.is_none() && !asserted_endings.contains(&index) {
                diagnostics.push(Diagnostic::error(format!("ending `{}` is unreachable", ending.name), ending.span.clone(), "no play from `start` reaches this ending"));
                diagnostics.extend(explain_unreachable(model, &graph, &findings.ends_from_start, index));
            }
        }

        for (index, (schema, fired)) in model.schemas.iter().zip(&findings.fired).enumerate() {
            if !fired && !asserted_rules.contains(&index) {
                diagnostics.push(Diagnostic::warning(format!("rule `{}` never fires", schema.name), schema.span.clone(), "its condition never holds"));
            }
        }
    }

    diagnostics.extend(unread(model));
    if !graph.truncated {
        diagnostics.extend(counter_cost(model, &graph));
    }

    let reached: Vec<usize> = (0..model.endings.len()).filter(|&e| findings.ending_at[e].is_some()).collect();
    let summary = Summary {
        states: graph.states.len(),
        reached: reached.iter().map(|&e| model.endings[e].name.clone()).collect(),
        end_states: reached.iter().map(|&e| findings.end_states[e].len()).collect(),
    };

    (diagnostics, summary)
}

// Below this many states a search is fast whatever splits it.
const COSTLY_STATES: usize = 100_000;
// Hidden counters that multiply the states by at least this much are worth a hint.
const COSTLY_FACTOR: f64 = 4.0;

// Rule counters (`limit`, `offer`) that split one declared state into many.
// Worth knowing, because a model that does not need how often a rule fired can drop the `limit` and check far faster.
fn counter_cost(model: &Model, graph: &Graph) -> Option<Diagnostic> {
    let distinct_without = |skip: &dyn Fn(usize) -> bool| {
        let mut seen: HashSet<u64, FxBuild> = HashSet::default();
        for state in &graph.states {
            let mut hasher = FxHasher::default();
            for (variable, value) in state[1..].iter().enumerate() {
                if !skip(variable) {
                    hasher.write_i64(*value);
                }
            }

            hasher.write_i64(state[0]);
            seen.insert(hasher.finish());
        }

        seen.len()
    };

    let states = graph.states.len();
    let visible = distinct_without(&|v| model.variables[v].hidden);
    let factor = states as f64 / visible as f64;
    if states < COSTLY_STATES || factor < COSTLY_FACTOR {
        return None;
    }

    // How much each rule's counters alone split the states, worst first; a hidden counter's declaration is its rule.
    let mut rules: Vec<&Span> = model.variables.iter().filter(|v| v.hidden).map(|v| &v.declaration).collect();
    rules.dedup();
    let mut costs: Vec<(f64, &Span)> = rules
        .into_iter()
        .map(|rule| (states as f64 / distinct_without(&|v| model.variables[v].declaration == *rule) as f64, rule))
        .filter(|(cost, _)| *cost > 1.0)
        .collect();
    costs.sort_by(|a, b| b.0.total_cmp(&a.0));
    let (_, worst) = *costs.first()?;

    let mut diagnostic = Diagnostic::hint(
        format!("rule counters multiply the states by {factor:.0}x ({visible} declared states, {states} in all)"),
        worst.clone(),
        "its `limit` splits the states the most",
    );
    for (cost, rule) in costs.iter().take(5) {
        let name = model.schemas.iter().find(|s| s.span == **rule).map_or("?", |s| s.name.as_str());
        diagnostic = diagnostic.note(format!("`{name}` alone: x{cost:.1}"));
    }

    Some(diagnostic.note("states that differ only in how often a rule fired are searched apart; if no check needs that, drop the `limit`"))
}

// Variables that nothing reads: no condition, effect amount, ending or assert looks at them.
fn unread(model: &Model) -> Vec<Diagnostic> {
    fn number(n: &Number, read: &mut [bool]) {
        match n {
            Number::Constant(_) => {}
            Number::Variable(v) => read[*v] = true,
            Number::Sum(terms) => terms.iter().for_each(|(_, t)| number(t, read)),
            Number::Count(conditions) => conditions.iter().for_each(|c| condition(c, read)),
        }
    }

    fn condition(c: &Condition, read: &mut [bool]) {
        match c {
            Condition::Constant(_) | Condition::Stage(..) => {}
            Condition::Compare(left, _, right) => {
                number(left, read);
                number(right, read);
            }
            Condition::Not(inner) => condition(inner, read),
            Condition::And(parts) | Condition::Or(parts) => parts.iter().for_each(|p| condition(p, read)),
        }
    }

    fn changes(list: &[Change], read: &mut [bool]) {
        for change in list {
            match change {
                Change::Add { amount: n, .. } | Change::Set { value: n, .. } => number(n, read),
                Change::Move(_) => {}
                Change::If(c, then, otherwise) => {
                    condition(c, read);
                    changes(then, read);
                    changes(otherwise, read);
                }
            }
        }
    }

    let mut read = vec![false; model.variables.len()];
    for rule in &model.rules {
        condition(&rule.condition, &mut read);
        changes(&rule.changes, &mut read);
    }

    for c in model.endings.iter().map(|e| &e.condition).chain(&model.always).chain(&model.sometimes) {
        condition(c, &mut read);
    }

    // An indexed declaration counts as read if any of its instances is.
    let mut read_declarations = HashSet::new();
    for (variable, read) in model.variables.iter().zip(&read) {
        if *read {
            read_declarations.insert(variable.declaration.start);
        }
    }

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
            .note(format!("read it in an `assert`, for example `assert {name}_can_change: sometimes({changed})`, or remove it")));
    }

    out
}

// Why an ending is never reached: an earlier ending wins, a part never holds, or the parts never hold together.
fn explain_unreachable(model: &Model, graph: &Graph, ends: &[usize], ending: usize) -> Vec<Diagnostic> {
    let target = &model.endings[ending];
    if ends.is_empty() {
        return vec![Diagnostic::information("no play from `start` ever ends", target.span.clone(), "nothing to reach")];
    }

    let holds_at = |state: usize| target.condition.evaluate(&graph.states[state]);
    if let Some(&shadowed) = ends.iter().find(|&&s| holds_at(s)) {
        let winner = model.ending(&graph.states[shadowed]).unwrap_or(ending);
        return vec![
            Diagnostic::hint(format!("ending `{}` always matches first", model.endings[winner].name), model.endings[winner].span.clone(), "earlier ending")
                .note(format!("move `{}` above it, or narrow its condition", target.name)),
        ];
    }

    if target.parts.is_empty() {
        return vec![Diagnostic::information("its condition never holds when a play from `start` ends", target.span.clone(), "never true at an end of play")];
    }

    let never: Vec<Diagnostic> = target
        .parts
        .iter()
        .filter(|(_, part)| !ends.iter().any(|&s| part.evaluate(&graph.states[s])))
        .map(|(span, _)| Diagnostic::information("this part never holds when a play from `start` ends", span.clone(), "never true at an end of play"))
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
fn endless(edges: &[(u32, u32)], terminal: &[bool]) -> Option<usize> {
    // Edges grouped by target, as one flat list with offsets.
    let mut start = vec![0usize; terminal.len() + 1];
    for &(_, to) in edges {
        start[to as usize + 1] += 1;
    }

    for i in 0..terminal.len() {
        start[i + 1] += start[i];
    }

    let mut fill = start.clone();
    let mut back = vec![0u32; edges.len()];
    for &(from, to) in edges {
        back[fill[to as usize]] = from;
        fill[to as usize] += 1;
    }

    let mut can_stop = terminal.to_vec();
    let mut queue: Vec<usize> = (0..terminal.len()).filter(|&i| can_stop[i]).collect();
    while let Some(state) = queue.pop() {
        for &previous in &back[start[state]..start[state + 1]] {
            let previous = previous as usize;
            if !can_stop[previous] {
                can_stop[previous] = true;
                queue.push(previous);
            }
        }
    }

    can_stop.iter().position(|&stops| !stops)
}
