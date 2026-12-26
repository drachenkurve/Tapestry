use super::*;

impl<'a> Grounder<'a> {
    // An assertion as a row of claims, each `!`, `&&` and `||` after what it applies to.
    pub(super) fn checks(&mut self, claim: usize, out: &mut Assertions) -> Vec<Check> {
        enum Task {
            Claim(usize),
            Done(Check),
        }

        let tree = self.tree;
        let (mut checks, mut left) = (Vec::new(), vec![Task::Claim(claim)]);
        while let Some(task) = left.pop() {
            let claim = match task {
                Task::Claim(claim) => &tree.expressions[claim],
                Task::Done(check) => {
                    checks.push(check);
                    continue;
                }
            };

            let (after, inside): (Check, &[usize]) = match &claim.kind {
                ExpressionKind::Invariably(condition) => {
                    out.invariably
                        .push(self.condition(*condition, &Bindings::default()));
                    (Check::Invariably(out.invariably.len() - 1), &[])
                }
                ExpressionKind::Possibly(condition) => {
                    out.possibly
                        .push(self.condition(*condition, &Bindings::default()));
                    (Check::Possibly(out.possibly.len() - 1), &[])
                }
                ExpressionKind::Inevitably(_) => (
                    Check::Inevitably(self.claim(&claim.kind, &Bindings::default())),
                    &[],
                ),
                // On its own it would ask only about the start.
                ExpressionKind::Ends(_) | ExpressionKind::Fires(..) => {
                    self.claim(&claim.kind, &Bindings::default());
                    let error = Diagnostic::error(
                        "this asks about the state it is asked in, so it needs a claim around it",
                        claim.span.clone(),
                        "the start only",
                    );
                    self.errors.push(error.note("write it inside `invariably`, `possibly` or `inevitably`, as in `possibly(ends(escape))`"));
                    (Check::And(0), &[])
                }
                ExpressionKind::Not(inner) => (Check::Not, std::slice::from_ref(inner)),
                ExpressionKind::And(parts) => (Check::And(parts.len()), parts),
                ExpressionKind::Or(parts) => (Check::Or(parts.len()), parts),
                _ => {
                    self.errors.push(not_a_claim(&claim.span));
                    (Check::And(0), &[])
                }
            };

            left.push(Task::Done(after));
            left.extend(inside.iter().rev().map(|&part| Task::Claim(part)));
        }

        checks
    }

    // The place in `claims` of a claim inside a condition, after the places of the claims inside it.
    pub(super) fn claim(&mut self, claim: &'a ExpressionKind, bindings: &Bindings<'a>) -> usize {
        let nested = |g: &mut Self, condition: usize| {
            let code = g.condition(condition, bindings);
            g.nested.place(code)
        };
        let found = match claim {
            ExpressionKind::Ends(None) => Claim::Ends(None),
            ExpressionKind::Ends(Some(reference)) => {
                let symbol =
                    self.known(self.names.find(&reference.path, &[Space::Ending], "ending"));
                Claim::Ends(Some(
                    symbol
                        .and_then(|symbol| self.ending_index.get(&symbol))
                        .copied()
                        .unwrap_or(0),
                ))
            }
            ExpressionKind::Fires(reference, None) => Claim::Fires(self.fired(reference, bindings)),
            ExpressionKind::Fires(reference, Some(condition)) => {
                let fired = self.fired(reference, bindings);
                Claim::FiresThen(fired, nested(self, *condition))
            }
            ExpressionKind::Invariably(condition) => Claim::Invariably(nested(self, *condition)),
            ExpressionKind::Possibly(condition) => Claim::Possibly(nested(self, *condition)),
            ExpressionKind::Inevitably(condition) => Claim::Inevitably(nested(self, *condition)),
            _ => unreachable!("only claims are claims"),
        };
        self.claims.place(found)
    }

    // The rule that a claim names: every instance of it; with constants, that instance; with indexes that follow the state, the one they name in each state.
    pub(super) fn fired(&mut self, reference: &'a Reference, bindings: &Bindings<'a>) -> Fired {
        let Some(schema) = self.schema(reference) else {
            return Fired::Schema(0);
        };

        if reference.brackets != Brackets::Square {
            return Fired::Schema(schema);
        }

        // The instance is picked by a value of the state; a claim is known only once the search is done, so it cannot pick one.
        let tree = self.tree;
        let mut left: Vec<usize> = reference.arguments.clone();
        while let Some(at) = left.pop() {
            match &tree.expressions[at].kind {
                ExpressionKind::Invariably(_)
                | ExpressionKind::Possibly(_)
                | ExpressionKind::Inevitably(_)
                | ExpressionKind::Ends(_)
                | ExpressionKind::Fires(..) => {
                    let error = Diagnostic::error(
                        "a claim cannot pick the instance of `fires`",
                        tree.expressions[at].span.clone(),
                        "a claim",
                    );
                    self.errors.push(error.note("the instance is picked by a value of the state: put the claim around `fires` instead"));
                    return Fired::Schema(schema);
                }
                ExpressionKind::Name(inner) => left.extend(&inner.arguments),
                ExpressionKind::Negate(inner) | ExpressionKind::Not(inner) => left.push(*inner),
                ExpressionKind::Arithmetic(_, a, b) | ExpressionKind::Compare(_, a, b) => {
                    left.extend([*a, *b])
                }
                ExpressionKind::And(parts) | ExpressionKind::Or(parts) => left.extend(parts),
                ExpressionKind::Clamp(_, parts) => left.extend(parts),
                ExpressionKind::Fold(_, _, body) => left.push(*body),
                ExpressionKind::Integer(_) => {}
            }
        }

        let types = self.schemas[schema].types.clone();
        let Some(chosen) = self.arguments(reference, &types, bindings) else {
            return Fired::Schema(schema);
        };

        let constants: Option<Vec<usize>> = chosen
            .iter()
            .map(|chosen| {
                if let Chosen::Constant(constant) = chosen {
                    Some(*constant)
                } else {
                    None
                }
            })
            .collect();
        if let Some(constants) = constants {
            return self.schemas[schema]
                .instances
                .get(&constants)
                .copied()
                .map_or(Fired::Schema(schema), Fired::Instance);
        }

        // The place of the instance in `rules`: the positions of the indexes, the first the most significant.
        let sizes: Vec<usize> = types
            .iter()
            .map(|&enumeration| self.enumerations[enumeration].constants.len())
            .collect();
        let (mut tasks, mut stride) = (Vec::new(), 1usize);
        for (&argument, &size) in reference.arguments.iter().zip(&sizes).rev() {
            tasks.push(Task::Value(argument, bindings.clone(), stride as i64));
            stride = stride.saturating_mul(size);
        }

        if !self.grow(stride.saturating_mul(std::mem::size_of::<usize>())) {
            return Fired::Schema(schema);
        }

        let code = self.code(&reference.span, tasks);
        let mut rules = Vec::with_capacity(stride);
        for place in 0..stride {
            let (mut rest, mut constants) = (place, vec![0; types.len()]);
            for (at, &enumeration) in types.iter().enumerate().rev() {
                constants[at] = self.enumerations[enumeration].constants[rest % sizes[at]];
                rest /= sizes[at];
            }

            rules.push(
                self.schemas[schema]
                    .instances
                    .get(&constants)
                    .copied()
                    .unwrap_or(0),
            );
        }

        self.picks.push(Pick { code, rules });
        Fired::Picked(self.picks.len() - 1)
    }

    // A counter the grounder adds for a rule; its declaration is the rule's name.
    pub(super) fn hidden(&mut self, name: String, max: i64, rule: &Span) -> usize {
        self.variables.push(Variable {
            name,
            kind: ValueKind::Int,
            hidden: true,
            min: 0,
            max,
            initial: 0,
            clamp: false,
            declaration: rule.clone(),
        });
        self.variables.len() - 1
    }

    // Grounds every const and function once on its own, so a mistake in one that nothing uses is reported too.
    pub(super) fn check_definitions(&mut self, loaded: &'a Loaded) {
        self.checking = true;
        for definition in loaded.items().filter_map(|item| Definition::of(&item.kind)) {
            let Definition::Const(declaration) = definition else {
                continue;
            };

            self.at = definition.name().span.clone();
            let Some(kind) = self.result_kind(definition.type_name()) else {
                continue;
            };

            for value in values_of(declaration.body, &declaration.entries) {
                self.fixed = Some(self.span(value).clone());
                self.typed(value, kind, &Bindings::default());
                self.fixed = None;
            }
        }

        self.checking = false;
    }

    // The constant after `limit` or `total`; one below 0 is reported and raised to it.
    pub(super) fn limit(&mut self, written: Option<usize>, word: &str) -> Option<u32> {
        let written = written?;
        let value = self.constant(written, ValueKind::Int)?;
        if value < 0 {
            self.errors.push(Diagnostic::error(
                format!("`{word}` must be at least 0"),
                self.tree.expressions[written].span.clone(),
                format!("this is {value}"),
            ));
        }

        Some(value.clamp(0, i64::from(u32::MAX)) as u32)
    }
}
