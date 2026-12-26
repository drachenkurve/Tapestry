use super::*;

// The shortest way from a state through states that do not get to a target, to one where the play ends.
// Without one, every such state has a next one like it, so the way goes on until it comes back to a state on it; the flag says which.
pub(super) fn missed_way(edges: &Edges, inevitable: &[bool], from: usize) -> (Vec<usize>, bool) {
    let mut parent = HashMap::from([(from, from)]);
    let mut queue = VecDeque::from([from]);
    let next = |state: usize| {
        edges
            .of(state)
            .iter()
            .map(|&to| (to & !SURE) as usize)
            .filter(|&to| !inevitable[to])
            .collect::<Vec<usize>>()
    };
    while let Some(state) = queue.pop_front() {
        let after = next(state);
        if after.is_empty() {
            let mut way = vec![state];
            while *way.last().unwrap_or(&from) != from {
                way.push(parent[way.last().unwrap_or(&from)]);
            }

            way.reverse();
            return (way, true);
        }

        for to in after {
            if let Entry::Vacant(entry) = parent.entry(to) {
                entry.insert(state);
                queue.push_back(to);
            }
        }
    }

    let (mut way, mut seen) = (vec![from], HashSet::from([from]));
    while let Some(to) = way.last().and_then(|&at| next(at).first().copied()) {
        way.push(to);
        if !seen.insert(to) {
            break;
        }
    }

    (way, false)
}

// The states a way that misses an `inevitably` from a state stays out of: those where it holds.
// Where it surely does not hold there, also those where working it out failed, so the way shows it surely missed and not a failure.
pub(super) fn kept_out(labels: &[u8], from: usize) -> Vec<bool> {
    let sure = labels[from] == NO;
    labels
        .iter()
        .map(|&label| if sure { label != NO } else { label == YES })
        .collect()
}

// The rules that go from state to state along a way of the search, found by playing each one from the real state of its first.
pub(super) fn rules_of(
    model: &Model,
    search: &Search,
    graph: &Graph,
    mut real: State,
    way: &[usize],
) -> Vec<usize> {
    let mut rules = Vec::new();
    for pair in way.windows(2) {
        let wanted = graph.states.get(pair[1]);
        // Only the rules of the stage it is in can go on from it.
        let Some(stage) = usize::try_from(real[0])
            .ok()
            .and_then(|stage| model.stages.get(stage))
        else {
            break;
        };

        let mut rules_here: Vec<usize> =
            stage.rules.iter().chain(&stage.fallback).copied().collect();
        rules_here.sort_unstable();
        let found = rules_here.into_iter().find_map(|rule| {
            let next = model.step(&real, rule)?.ok()?;
            let mut seen = next.clone();
            forget(model, search, &mut seen);
            (seen == wanted).then_some((rule, next))
        });
        let Some((rule, next)) = found else {
            break;
        };

        rules.push(rule);
        real = next;
    }

    rules
}

// The first fault of each place, with the state where it came up.
pub(super) type Faults = Vec<(usize, Box<Fault>)>;

pub(super) struct Findings<'a> {
    pub(super) model: &'a Model,
    // The variables the endings read.
    pub(super) told_apart: &'a [usize],
    pub(super) edges: Edges,
    pub(super) dead_end: Option<usize>,
    pub(super) ending_at: Vec<Option<usize>>,
    // Different end states from `start` per ending, told apart only by what the endings read.
    pub(super) end_states: Vec<Option<States>>,
    // First state from `start` that breaks each `invariably`, and that satisfies each `possibly`.
    pub(super) invariably_broken: Vec<Option<usize>>,
    pub(super) possibly_at: Vec<Option<usize>>,
    // First state from `start` where a rule schema fires, and the rule instance.
    pub(super) fired: Vec<Option<(usize, usize)>>,
    // For each rule instance, each place it fails at, with the first state where it does.
    pub(super) faults: Vec<Faults>,
    // The same for endings and their prints, by where it is written.
    pub(super) judging_faults: BTreeMap<(usize, usize), (usize, Box<Fault>)>,
    // The faults of each `invariably` and `possibly` condition, the first of each place.
    // One is kept only if no state before it settled the condition, as when one thread goes through the states in order.
    pub(super) condition_faults: [Vec<Faults>; 2],
    pub(super) report: Report,
    // First state from `start` where a rule schema applies, the rule instance, and whether it stays in range.
    pub(super) applied: Vec<Option<(usize, usize, bool)>>,
    pub(super) terminal: Vec<bool>,
    // The rules left open where some real state behind an abstract one might stop while it cannot tell; the mask is too coarse there.
    pub(super) unsure: HashSet<usize>,
    // The `invariably` and `possibly` conditions that read claims inside them; they are judged after the search.
    pub(super) later: [Vec<bool>; 2],
    // How many states come from `start`, which have the first numbers.
    pub(super) from_start: usize,
    // For each claim of `Model::claims` that is `ends` or `fires(rule)`, the states from `start` where it holds, each with whether it does for every real state behind it.
    pub(super) holds_at: Vec<Vec<(usize, bool)>>,
    // The claims `fires(rule)`, each with its rule; the search looks at these and no others.
    pub(super) fires: Vec<(usize, Fired)>,
    // Each rule of a `fires(rule, claim)`, once however many claims ask about it, and the firings of it from states from `start`: from where, to where, and whether sure.
    pub(super) firing_rules: Vec<Fired>,
    pub(super) firings: Vec<Vec<(usize, usize, bool)>>,
    // For each claim `fires(rule, claim)`, its place in `firing_rules`.
    pub(super) firings_of: Vec<usize>,
    // States from `start` where the play is over, whatever ending they reach.
    pub(super) ends_from_start: Vec<usize>,
    // For each claim of `Model::claims` that is an `inevitably` not met from `start`, the way of a play that misses it, and whether that play ends.
    pub(super) missed: Vec<Option<(Vec<usize>, bool)>>,
    // For each claim that is an `inevitably`, the states that get there, for what is shown when an assert breaks it inside `invariably`.
    pub(super) labels: Vec<Vec<u8>>,
    // For each claim about firing, and for each set of firings, the states where working out which instance is picked failed.
    pub(super) picks_failed: Vec<Vec<usize>>,
    pub(super) firings_failed: Vec<Vec<usize>>,
    // What the calls of the codes run on a state gave, kept between states so its memory is reused.
    pub(super) memo: Memo,
    // The choices of a state that fire, by rule schema and by rule instance, kept for the same reason: the first of each, then the next of each choice.
    // Only the schemas and instances a claim asks about are kept, NO_CHOICE between states; the others are UNASKED, and empty lists when no claim asks about firing.
    pub(super) first_of_schema: Vec<u32>,
    pub(super) first_of_rule: Vec<u32>,
    pub(super) next_choice: Vec<[u32; 2]>,
    // The choices put in those lists in this state, so only their places are cleared.
    pub(super) listed: Vec<usize>,
}

pub(super) const NO_CHOICE: u32 = u32::MAX;

pub(super) const UNASKED: u32 = u32::MAX - 1;

impl<'a> Findings<'a> {
    // The bytes of what grows with the states: the edges and what is known of each state.
    pub(super) fn bytes(&self) -> (usize, usize) {
        let edges = held(&self.edges.start) + held(&self.edges.count) + held(&self.edges.to);
        let claims = held(&self.holds_at)
            + self.holds_at.iter().map(held).sum::<usize>()
            + held(&self.firings)
            + self.firings.iter().map(held).sum::<usize>();
        let failed = self
            .picks_failed
            .iter()
            .chain(&self.firings_failed)
            .map(held)
            .sum::<usize>();
        let ends = self
            .end_states
            .iter()
            .flatten()
            .map(|states| states.bytes().0 + states.bytes().1)
            .sum::<usize>();
        (
            edges,
            held(&self.terminal) + claims + failed + held(&self.ends_from_start) + ends,
        )
    }

    pub(super) fn new(model: &'a Model, told_apart: &'a [usize]) -> Self {
        let mut findings = Self::empty(model, told_apart);
        let asked: Vec<Fired> = model
            .claims
            .iter()
            .filter_map(|claim| {
                if let Claim::Fires(fired) | Claim::FiresThen(fired, _) = *claim {
                    Some(fired)
                } else {
                    None
                }
            })
            .collect();
        if !asked.is_empty() {
            findings.first_of_schema = vec![UNASKED; model.schemas.len()];
            findings.first_of_rule = vec![UNASKED; model.rules.len()];
            for fired in asked {
                match fired {
                    Fired::Schema(schema) => findings.first_of_schema[schema] = NO_CHOICE,
                    Fired::Instance(rule) => findings.first_of_rule[rule] = NO_CHOICE,
                    Fired::Picked(pick) => model.picks[pick]
                        .rules
                        .iter()
                        .for_each(|&rule| findings.first_of_rule[rule] = NO_CHOICE),
                }
            }
        }

        let mut places: HashMap<Fired, usize> = HashMap::new();
        for (claim, asked) in model.claims.iter().enumerate() {
            if let Claim::FiresThen(fired, _) = *asked {
                let place = *places.entry(fired).or_insert_with(|| {
                    findings.firing_rules.push(fired);
                    findings.firings.push(Vec::new());
                    findings.firings_failed.push(Vec::new());
                    findings.firing_rules.len() - 1
                });
                findings.firings_of[claim] = place;
            }
        }

        findings
    }

    pub(super) fn empty(model: &'a Model, told_apart: &'a [usize]) -> Self {
        Findings {
            model,
            told_apart,
            edges: Edges::default(),
            dead_end: None,
            ending_at: vec![None; model.endings.len()],
            end_states: model.endings.iter().map(|_| None).collect(),
            invariably_broken: vec![None; model.invariably.len()],
            possibly_at: vec![None; model.possibly.len()],
            fired: vec![None; model.schemas.len()],
            faults: vec![Vec::new(); model.rules.len()],
            judging_faults: BTreeMap::new(),
            condition_faults: [model.invariably.len(), model.possibly.len()]
                .map(|count| vec![Vec::new(); count]),
            report: Report::default(),
            applied: vec![None; model.schemas.len()],
            terminal: Vec::new(),
            unsure: HashSet::new(),
            later: [&model.invariably, &model.possibly].map(|codes| {
                codes
                    .iter()
                    .map(|code| {
                        code.own_reads()
                            .iter()
                            .any(|&place| place >= model.variables.len())
                    })
                    .collect()
            }),
            from_start: 0,
            holds_at: vec![Vec::new(); model.claims.len()],
            fires: model
                .claims
                .iter()
                .enumerate()
                .filter_map(|(claim, asked)| {
                    if let Claim::Fires(fired) = *asked {
                        Some((claim, fired))
                    } else {
                        None
                    }
                })
                .collect(),
            firing_rules: Vec::new(),
            firings: Vec::new(),
            firings_failed: Vec::new(),
            firings_of: vec![usize::MAX; model.claims.len()],
            ends_from_start: Vec::new(),
            missed: vec![None; model.claims.len()],
            labels: Vec::new(),
            picks_failed: vec![Vec::new(); model.claims.len()],
            memo: Memo::default(),
            first_of_schema: Vec::new(),
            first_of_rule: Vec::new(),
            next_choice: Vec::new(),
            listed: Vec::new(),
        }
    }

    // The answer, or None after keeping why there is none.
    pub(super) fn judge<T>(&mut self, at: usize, answer: Result<T, Box<Fault>>) -> Option<T> {
        answer
            .map_err(|fault| {
                self.judging_faults
                    .entry(fault.place())
                    .or_insert((at, fault))
            })
            .ok()
    }

    // The same for condition `i` of the `invariably` (0) or `possibly` (1) conditions.
    pub(super) fn judge_condition(
        &mut self,
        kind: usize,
        i: usize,
        at: usize,
        answer: Result<bool, Box<Fault>>,
    ) -> Option<bool> {
        answer
            .map_err(|fault| keep_fault(&mut self.condition_faults[kind][i], at, fault))
            .ok()
    }

    // Moves the faults of the conditions to the others, leaving out those after the state that settled each condition.
    pub(super) fn settle_condition_faults(&mut self) {
        for (kind, settled) in [&self.invariably_broken, &self.possibly_at]
            .into_iter()
            .enumerate()
        {
            for (faults, settled) in self.condition_faults[kind].iter_mut().zip(settled) {
                for (at, fault) in faults
                    .drain(..)
                    .filter(|(at, _)| settled.is_none_or(|settled| *at < settled))
                {
                    let kept = self
                        .judging_faults
                        .entry(fault.place())
                        .or_insert((at, fault.clone()));
                    if at < kept.0 {
                        *kept = (at, fault);
                    }
                }
            }
        }
    }
}

impl Visit for Findings<'_> {
    fn visit(
        &mut self,
        at: usize,
        state: &State,
        choices: &Choices,
        from_start: bool,
        maybe_stop: bool,
    ) {
        let model = self.model;
        // A state whose every choice goes out of range is stuck, and that is reported as a range error.
        let stuck = choices.iter().all(|(_, _, next)| next.is_err());
        self.terminal.push(stuck);
        if maybe_stop {
            self.unsure.extend(
                choices
                    .iter()
                    .filter(|(_, sure, _)| !sure)
                    .map(|(rule, ..)| *rule),
            );
        }

        // The codes below all run on this state, so a function they call is worked out once.
        let mut memo = std::mem::take(&mut self.memo);
        memo.clear();
        for (i, condition) in model.invariably.iter().enumerate() {
            if from_start
                && !self.later[0][i]
                && self.invariably_broken[i].is_none()
                && self.judge_condition(0, i, at, condition.holds_in(state, &mut memo))
                    == Some(false)
            {
                self.invariably_broken[i] = Some(at);
            }
        }

        for (i, condition) in model.possibly.iter().enumerate() {
            if from_start
                && !self.later[1][i]
                && self.possibly_at[i].is_none()
                && self.judge_condition(1, i, at, condition.holds_in(state, &mut memo))
                    == Some(true)
            {
                self.possibly_at[i] = Some(at);
            }
        }

        self.edges.add(choices);
        self.from_start += usize::from(from_start);
        if from_start && !(self.fires.is_empty() && self.firing_rules.is_empty()) {
            // The choices that fire, by rule schema and by rule instance, so each claim looks only at its own.
            // A choice whose change goes out of range does not fire: that is reported on its own.
            let (mut first_of_schema, mut first_of_rule, mut next_choice) = (
                std::mem::take(&mut self.first_of_schema),
                std::mem::take(&mut self.first_of_rule),
                std::mem::take(&mut self.next_choice),
            );
            if next_choice.len() < choices.len() {
                next_choice.resize(choices.len(), [NO_CHOICE; 2]);
            }

            self.listed.clear();
            // Taken from the last, so each list goes in the order of the choices; a list is followed only from its first, so other places need no clearing.
            for (choice, (rule, _, next)) in choices.iter().enumerate().rev() {
                let schema = model.rules[*rule].schema;
                let firsts = [first_of_schema[schema], first_of_rule[*rule]];
                if firsts == [UNASKED; 2] || next.is_err() || model.rules[*rule].declines {
                    continue;
                }

                next_choice[choice] = firsts;
                self.listed.push(choice);
                if firsts[0] != UNASKED {
                    first_of_schema[schema] = choice as u32;
                }

                if firsts[1] != UNASKED {
                    first_of_rule[*rule] = choice as u32;
                }
            }

            // The choices that fire the rule a claim names in this state: one that indexes following the state picks it here.
            // None where working out which one is picked failed; that is shown only where the claim is read.
            let firing = |fired: Fired, memo: &mut Memo| -> Option<(u32, usize)> {
                let rule = match fired {
                    Fired::Schema(schema) => return Some((first_of_schema[schema], 0)),
                    Fired::Instance(rule) => Some(rule),
                    Fired::Picked(pick) => {
                        usize::try_from(model.picks[pick].code.value_in(state, memo).ok()?)
                            .ok()
                            .and_then(|place| model.picks[pick].rules.get(place).copied())
                    }
                };
                Some((rule.map_or(NO_CHOICE, |rule| first_of_rule[rule]), 1))
            };
            let next_of = &next_choice;
            let found = |(first, list): (u32, usize)| {
                std::iter::successors((first < UNASKED).then_some(first), move |&choice| {
                    Some(next_of[choice as usize][list]).filter(|&next| next < UNASKED)
                })
                .map(|choice| choice as usize)
            };
            for i in 0..self.fires.len() {
                let (claim, fired) = self.fires[i];
                match firing(fired, &mut memo) {
                    None => self.picks_failed[claim].push(at),
                    Some(first) => {
                        let sure = found(first)
                            .map(|choice| choices[choice].1)
                            .reduce(|a, b| a || b);
                        self.holds_at[claim].extend(sure.map(|sure| (at, sure)));
                    }
                }
            }

            for i in 0..self.firing_rules.len() {
                match firing(self.firing_rules[i], &mut memo) {
                    None => self.firings_failed[i].push(at),
                    Some(first) => self.firings[i].extend(found(first).filter_map(|choice| {
                        choices[choice]
                            .2
                            .as_ref()
                            .ok()
                            .map(|&next| (at, next, choices[choice].1))
                    })),
                }
            }

            for &choice in &self.listed {
                let rule = choices[choice].0;
                for first in [
                    &mut first_of_schema[model.rules[rule].schema],
                    &mut first_of_rule[rule],
                ] {
                    if *first != UNASKED {
                        *first = NO_CHOICE;
                    }
                }
            }

            (self.first_of_schema, self.first_of_rule, self.next_choice) =
                (first_of_schema, first_of_rule, next_choice);
        }

        self.memo = memo;
        for (rule, _, next) in choices {
            let schema = model.rules[*rule].schema;
            if from_start && !model.rules[*rule].declines {
                self.applied[schema].get_or_insert((at, *rule, next.is_ok()));
                if next.is_ok() {
                    self.fired[schema].get_or_insert((at, *rule));
                }
            }

            // Each place a rule fails at is kept from the first state it does there.
            if let Err(error) = next
                && !self.faults[*rule]
                    .iter()
                    .any(|(_, known)| known.span == error.span)
            {
                self.faults[*rule].push((at, error.clone()));
            }
        }

        if !choices.is_empty() {
            return;
        }

        // No rule applies: the play is over, so it must land on an ending.
        if from_start {
            self.ends_from_start.push(at);
        }

        let (ending, faults) = model.ending_and_faults(state);
        if !faults.is_empty() {
            for fault in faults {
                self.judging_faults
                    .entry(fault.place())
                    .or_insert((at, Box::new(fault)));
            }

            return;
        }

        match ending {
            Some(ending) if from_start => {
                let added = self.report.add(model, ending, state);
                self.judge(at, added);
                self.ending_at[ending].get_or_insert(at);
                for (_, there) in
                    model
                        .claims
                        .iter()
                        .zip(&mut self.holds_at)
                        .filter(|(claim, _)| {
                            matches!(**claim, Claim::Ends(None))
                                || **claim == Claim::Ends(Some(ending))
                        })
                {
                    there.push((at, true));
                }

                let shown = std::iter::once(state[0])
                    .chain(self.told_apart.iter().map(|&v| state[v + 1]))
                    .collect();
                let mut packed = Vec::new();
                let states = self.end_states[ending]
                    .get_or_insert_with(|| States::of(model, self.told_apart.iter().copied()));
                states.pack(&shown, &mut packed);
                states.add(&packed);
            }
            // A play from a checkpoint is not counted, but what its ending prints is checked.
            Some(ending) => {
                self.judge(at, Report::check(model, ending, state));
            }
            None => {
                self.dead_end.get_or_insert(at);
            }
        }
    }

    fn kept_bytes(&self) -> usize {
        let (edges, rest) = self.bytes();
        edges + rest
    }

    fn join(&mut self, later: Self) {
        // What was found first stays.
        fn first<T>(found: &mut Option<T>, later: Option<T>) {
            if found.is_none() {
                *found = later;
            }
        }

        fn firsts<T>(found: &mut [Option<T>], later: Vec<Option<T>>) {
            found
                .iter_mut()
                .zip(later)
                .for_each(|(found, later)| first(found, later));
        }

        self.edges.join(&later.edges);
        first(&mut self.dead_end, later.dead_end);
        firsts(&mut self.ending_at, later.ending_at);
        for (states, later) in self.end_states.iter_mut().zip(later.end_states) {
            match (states, later) {
                (Some(states), Some(later)) => states.join(&later),
                (states, Some(later)) => *states = Some(later),
                (_, None) => {}
            }
        }

        firsts(&mut self.invariably_broken, later.invariably_broken);
        firsts(&mut self.possibly_at, later.possibly_at);
        firsts(&mut self.fired, later.fired);
        for (faults, later) in self.faults.iter_mut().zip(later.faults) {
            later
                .into_iter()
                .for_each(|(at, fault)| keep_fault(faults, at, fault));
        }

        later.judging_faults.into_iter().for_each(|(place, fault)| {
            self.judging_faults.entry(place).or_insert(fault);
        });
        for (kind, later) in later.condition_faults.into_iter().enumerate() {
            for (faults, later) in self.condition_faults[kind].iter_mut().zip(later) {
                later
                    .into_iter()
                    .for_each(|(at, fault)| keep_fault(faults, at, fault));
            }
        }
        self.report.join(later.report);
        firsts(&mut self.applied, later.applied);
        self.terminal.extend(later.terminal);
        self.unsure.extend(later.unsure);
        self.ends_from_start.extend(later.ends_from_start);
        self.from_start += later.from_start;
        self.holds_at
            .iter_mut()
            .zip(later.holds_at)
            .for_each(|(there, later)| there.extend(later));
        self.firings
            .iter_mut()
            .zip(later.firings)
            .for_each(|(firings, later)| firings.extend(later));
        self.picks_failed
            .iter_mut()
            .zip(later.picks_failed)
            .for_each(|(failed, later)| failed.extend(later));
        self.firings_failed
            .iter_mut()
            .zip(later.firings_failed)
            .for_each(|(failed, later)| failed.extend(later));
    }
}

// The search path to a state, with what the rules on it print.
pub fn trace(model: &Model, graph: &Graph, at: usize) -> String {
    trace_and(model, graph, at, None)
}

// The same with one more rule, which may fail.
pub(super) fn trace_and(model: &Model, graph: &Graph, at: usize, last: Option<usize>) -> String {
    let (root, mut steps) = path(graph, at);
    steps.extend(last);
    trace_of(model, root, steps)
}

// Where `invariably` breaks because an `inevitably` inside it does not hold, how a play goes on from there without it.
// Only an `inevitably` that would make the condition hold there, had it held, is why it broke.
pub(super) fn missed_after(
    model: &Model,
    search: &Search,
    graph: &Graph,
    findings: &Findings,
    condition: usize,
    at: usize,
) -> Vec<String> {
    let code = &model.invariably[condition];
    let reads: HashSet<usize> = code.own_reads().into_iter().collect();
    // The state as the condition reads it: the values, then what each claim is there.
    let variables = graph.states.width() - 1;
    let mut state = vec![0; variables + 1 + findings.labels.len()];
    graph.states.read_front(at, &mut state);
    findings
        .labels
        .iter()
        .enumerate()
        .for_each(|(claim, labels)| state[variables + 1 + claim] = i64::from(labels[at]));
    let mut notes = Vec::new();
    for (claim, inevitable) in findings
        .labels
        .iter()
        .enumerate()
        .filter(|(claim, _)| matches!(model.claims[*claim], Claim::Inevitably(_)))
    {
        if !reads.contains(&(model.variables.len() + claim)) || inevitable[at] == YES {
            continue;
        }

        let before = std::mem::replace(&mut state[variables + 1 + claim], i64::from(YES));
        let to_blame = matches!(code.holds(&state), Ok(true));
        state[variables + 1 + claim] = before;
        if !to_blame {
            continue;
        }

        let (way, ends) = missed_way(&findings.edges, &kept_out(inevitable, at), at);
        let rules = rules_of(model, search, graph, played(model, graph, at), &way);
        let then = if ends {
            "and then, without the condition of `inevitably`, until the play ends"
        } else {
            "and then, without the condition of `inevitably`, around forever"
        };
        let steps: Vec<String> = rules.iter().map(|&rule| model.rule_label(rule)).collect();
        notes.push(format!(
            "{then}: {}",
            if steps.is_empty() {
                "nothing applies".to_string()
            } else {
                steps.join(" -> ")
            }
        ));
    }

    notes
}

// The rules from a checkpoint on, with what they print.
pub(super) fn trace_of(model: &Model, root: usize, steps: Vec<usize>) -> String {
    let checkpoint = &model.checkpoints[root];
    let mut out = if root == 0 {
        format!(
            "trace: start `{}`",
            model.stages[checkpoint.state[0] as usize].name
        )
    } else {
        format!("trace: checkpoint `{}`", checkpoint.name)
    };

    let quote = |lines: Vec<String>| {
        if lines.is_empty() {
            String::new()
        } else {
            format!(" (\"{}\")", lines.join("\", \""))
        }
    };
    out += &quote(checkpoint.printed.clone());
    let prints = steps.iter().any(|&rule| {
        model.rules[rule]
            .changes
            .iter()
            .any(|change| matches!(change, Change::Print(_)))
    });
    let mut state = prints.then(|| checkpoint.state.clone());
    let mut shown: Vec<String> = Vec::new();
    for rule in steps {
        shown.push(
            model.rule_label(rule)
                + &state.as_ref().map_or_else(String::new, |state| {
                    quote(model.printed(&model.rules[rule].changes, state))
                }),
        );
        state = state.and_then(|state| model.step(&state, rule)?.ok());
    }

    // The same step many times in a row is written once.
    for same in shown.chunk_by(|a, b| a == b) {
        out += &format!(" -> {}", same[0]);
        if same.len() > 1 {
            out += &format!(" x{}", same.len());
        }
    }

    out
}

// The checkpoint a search path starts from, and the rules on it.
pub(super) fn path(graph: &Graph, mut at: usize) -> (usize, Vec<usize>) {
    let mut rules = Vec::new();
    while let Some((previous, rule)) = graph.parent(at) {
        rules.push(rule);
        at = previous;
    }

    rules.reverse();
    (graph.checkpoint(at), rules)
}
