use std::collections::{HashMap, HashSet};

use crate::diagnostic::Diagnostic;
use crate::model::{Model, RangeError, State};

// Stops the search before memory runs out on a model that is too loose.
const STATE_LIMIT: usize = 2_000_000;

pub struct Summary {
    pub states: usize,
    pub reached: Vec<String>,
}

// What one visited state offers: the rule and either the next state's index or the range error it hits.
pub type Choices = [(usize, Result<usize, RangeError>)];

// Every state reachable from any scenario, with the shortest way it was first reached.
pub struct Graph {
    pub states: Vec<State>,
    pub parent: Vec<Option<(usize, usize)>>,
    pub root: Vec<usize>,
    pub edges: Vec<(usize, usize, usize)>,
    pub truncated: bool,
}

#[derive(Default)]
struct Findings {
    dead_end: Option<usize>,
    ending_at: Vec<Option<usize>>,
    invariant_at: Vec<Option<usize>>,
    range_hits: Vec<Option<(usize, RangeError)>>,
    fired: Vec<bool>,
    terminal: Vec<bool>,
    // States from `start` where the play is over, whatever ending they reach.
    ends_from_start: Vec<usize>,
}

// Breadth-first, so each reported trace is a shortest one.
// The `start` scenario is explored first; only it decides whether an ending is reachable.
pub fn explore(model: &Model, limit: usize, mut visit: impl FnMut(usize, &State, &Choices, bool)) -> Graph {
    let mut graph = Graph { states: Vec::new(), parent: Vec::new(), root: Vec::new(), edges: Vec::new(), truncated: false };
    let mut index: HashMap<State, usize> = HashMap::new();
    let mut head = 0;
    for (scenario_index, scenario) in model.scenarios.iter().enumerate() {
        if !index.contains_key(&scenario.state) {
            index.insert(scenario.state.clone(), graph.states.len());
            graph.states.push(scenario.state.clone());
            graph.parent.push(None);
            graph.root.push(scenario_index);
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

                let next_index = *index.entry(next.clone()).or_insert_with(|| {
                    graph.states.push(next);
                    graph.parent.push(Some((at, step.rule)));
                    graph.root.push(graph.root[at]);
                    graph.states.len() - 1
                });

                graph.edges.push((at, next_index, step.rule));
                choices.push((step.rule, Ok(next_index)));
            }

            visit(at, &current, &choices, scenario_index == 0);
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
    let scenario = &model.scenarios[graph.root[at]];
    let mut out = if graph.root[at] == 0 {
        format!("trace: start `{}`", model.stages[scenario.state[0] as usize].name)
    } else {
        format!("trace: scenario `{}`", scenario.name)
    };

    for step in steps {
        out += &format!(" -> {step}");
    }

    out
}

pub fn check(model: &Model) -> (Vec<Diagnostic>, Summary) {
    let mut findings = Findings {
        ending_at: vec![None; model.endings.len()],
        invariant_at: vec![None; model.invariants.len()],
        range_hits: vec![None; model.rules.len()],
        fired: vec![false; model.schemas.len()],
        ..Findings::default()
    };

    let graph = explore(model, STATE_LIMIT, |at, state, choices, from_start| {
        // A state whose every choice goes out of range is stuck, and that is reported as a range error.
        findings.terminal.push(choices.iter().all(|(_, next)| next.is_err()));
        for (i, invariant) in model.invariants.iter().enumerate() {
            if findings.invariant_at[i].is_none() && !invariant.condition.evaluate(state) {
                findings.invariant_at[i] = Some(at);
            }
        }

        for (rule, next) in choices {
            findings.fired[model.rules[*rule].schema] = true;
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
            .note("narrow value ranges or split the story into smaller files"));
    }

    let describe = |at: usize| format!("state: {}", model.describe_state(&graph.states[at]));
    if let Some(at) = findings.dead_end {
        let stage = &model.stages[graph.states[at][0] as usize];
        diagnostics.push(Diagnostic::error("dead end: no rule applies and no ending matches", stage.span.clone(), "play gets stuck in this stage")
            .note(trace(model, &graph, at))
            .note(describe(at)));
    }

    if !graph.truncated
        && let Some(at) = endless(&graph, &findings.terminal)
    {
        let stage = &model.stages[graph.states[at][0] as usize];
        diagnostics.push(Diagnostic::error("endless loop: no ending can be reached from here", stage.span.clone(), "play loops forever in this stage")
            .note(trace(model, &graph, at))
            .note(describe(at)));
    }

    for (invariant, at) in model.invariants.iter().zip(&findings.invariant_at) {
        if let Some(at) = *at {
            diagnostics.push(Diagnostic::error(format!("invariant `{}` is violated", invariant.name), invariant.span.clone(), "does not hold")
                .note(trace(model, &graph, at))
                .note(describe(at)));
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

        let variable = &model.variables[error.variable];
        diagnostics.push(
            Diagnostic::error(format!("`{}` goes out of range {}..{}", variable.name, variable.min, variable.max), error.span.clone(), format!("would become {}", error.value))
                .note(format!("{} -> {}", trace(model, &graph, *at), model.rule_label(rule)))
                .note(describe(*at)),
        );
    }

    if !graph.truncated {
        for (index, (ending, at)) in model.endings.iter().zip(&findings.ending_at).enumerate() {
            if at.is_none() {
                diagnostics.push(Diagnostic::error(format!("ending `{}` is unreachable", ending.name), ending.span.clone(), "no play from `start` reaches this ending"));
                diagnostics.extend(explain_unreachable(model, &graph, &findings.ends_from_start, index));
            }
        }

        for (schema, fired) in model.schemas.iter().zip(&findings.fired) {
            if !fired {
                diagnostics.push(Diagnostic::warning(format!("rule `{}` never fires", schema.name), schema.span.clone(), "its condition never holds"));
            }
        }
    }

    let reached = model.endings.iter().zip(&findings.ending_at).filter(|(_, at)| at.is_some()).map(|(ending, _)| ending.name.clone()).collect();
    (diagnostics, Summary { states: graph.states.len(), reached })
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
fn endless(graph: &Graph, terminal: &[bool]) -> Option<usize> {
    let mut back: Vec<Vec<usize>> = vec![Vec::new(); graph.states.len()];
    for &(from, to, _) in &graph.edges {
        back[to].push(from);
    }

    let mut can_stop = terminal.to_vec();
    let mut queue: Vec<usize> = (0..graph.states.len()).filter(|&i| can_stop[i]).collect();
    while let Some(state) = queue.pop() {
        for &previous in &back[state] {
            if !can_stop[previous] {
                can_stop[previous] = true;
                queue.push(previous);
            }
        }
    }

    can_stop.iter().position(|&stops| !stops)
}
