use super::*;

impl<'a> Grounder<'a> {
    // The type of an expression, from its outermost part alone.
    pub(super) fn kind(&mut self, expression: usize, bindings: &Bindings<'a>) -> Option<ValueKind> {
        let tree = self.tree;
        Some(match &tree.expressions[expression].kind {
            ExpressionKind::Name(reference) => self.find(reference, bindings)?.kind(),
            ExpressionKind::Integer(_)
            | ExpressionKind::Negate(_)
            | ExpressionKind::Arithmetic(..)
            | ExpressionKind::Clamp(..) => ValueKind::Int,
            ExpressionKind::Fold(Fold::Count | Fold::Sum | Fold::Min | Fold::Max, ..) => {
                ValueKind::Int
            }
            _ => ValueKind::Bool,
        })
    }

    pub(super) fn wrong_type(
        &mut self,
        found: ValueKind,
        wanted: ValueKind,
        expression: usize,
    ) -> Diagnostic {
        let name = self
            .name_of(expression)
            .map(|name| name.path.name.text.as_str());
        let subject = name.map_or_else(|| "this expression".to_string(), |n| format!("`{n}`"));
        let span = self.tree.expressions[expression].span.clone();
        let mut error = Diagnostic::error(
            format!(
                "{subject} is {}, not {}",
                self.describe(found),
                self.describe(wanted)
            ),
            span,
            "wrong type",
        );
        if let (ValueKind::Bool, Some(name)) = (wanted, name) {
            let example = match found {
                ValueKind::Enum(enumeration) => format!(
                    "{name} == {}",
                    self.constants[self.enumerations[enumeration].constants[0]].name
                ),
                _ => format!("{name} >= 1"),
            };

            error = error.note(format!("compare it, for example `{example}`"));
        }

        error
    }

    // The bindings with the parameter bound, once per constant of its enum; none when that is too many.
    pub(super) fn each(
        &mut self,
        parameter: &'a Parameter,
        bindings: &Bindings<'a>,
    ) -> Vec<Bindings<'a>> {
        if bindings.get(&parameter.name.text).is_some() {
            self.errors.push(duplicate("name", &parameter.name));
        }

        let Some(&[enumeration]) = self.enum_types(std::slice::from_ref(parameter)).as_deref()
        else {
            return Vec::new();
        };

        if !self.grow(
            self.enumerations[enumeration]
                .constants
                .len()
                .saturating_mul(STEP),
        ) {
            return Vec::new();
        }

        self.enumerations[enumeration]
            .constants
            .iter()
            .map(|&constant| {
                bindings
                    .clone()
                    .with(&parameter.name.text, Bound::Constant(constant))
            })
            .collect()
    }

    pub(super) fn condition(&mut self, expression: usize, bindings: &Bindings<'a>) -> Code {
        self.code(
            self.span(expression),
            vec![Task::Condition(expression, bindings.clone(), false)],
        )
    }

    // An expression of this type as a number; a bool is 0 or 1: how many of this one condition hold.
    pub(super) fn value(
        &mut self,
        expression: usize,
        kind: ValueKind,
        bindings: &Bindings<'a>,
    ) -> Code {
        self.code(
            self.span(expression),
            value_tasks(expression, kind, bindings),
        )
    }

    // The same if the type is what is wanted; the mistake is reported otherwise.
    pub(super) fn typed(
        &mut self,
        expression: usize,
        wanted: ValueKind,
        bindings: &Bindings<'a>,
    ) -> Option<Code> {
        let found = self.kind(expression, bindings)?;
        if found != wanted {
            self.mismatch(found, wanted, expression);
        }

        // Going on finds the mistakes inside too.
        let code = self.value(expression, found, bindings);
        (found == wanted).then_some(code)
    }

    // Reports an expression of another type than the one that is wanted.
    // Checks the types all through an expression without compiling it, so a nested call is not compiled again for each level.
    // The parts wait in a list, not in calls, so any depth fits.
    pub(super) fn check_types(
        &mut self,
        expression: usize,
        wanted: ValueKind,
        bindings: &Bindings<'a>,
    ) {
        let tree = self.tree;
        let mut left = vec![(expression, Some(wanted), bindings.clone())];
        while let Some((expression, wanted, bindings)) = left.pop() {
            let found = match &tree.expressions[expression].kind {
                ExpressionKind::Integer(_) => ValueKind::Int,
                ExpressionKind::Name(_) => match self.kind(expression, &bindings) {
                    Some(found) => found,
                    None => continue,
                },
                ExpressionKind::Negate(inner) => {
                    left.push((*inner, Some(ValueKind::Int), bindings.clone()));
                    ValueKind::Int
                }
                ExpressionKind::Arithmetic(_, a, b) => {
                    left.extend([
                        (*a, Some(ValueKind::Int), bindings.clone()),
                        (*b, Some(ValueKind::Int), bindings.clone()),
                    ]);
                    ValueKind::Int
                }
                ExpressionKind::Clamp(_, parts) => {
                    left.extend(
                        parts
                            .iter()
                            .map(|&part| (part, Some(ValueKind::Int), bindings.clone())),
                    );
                    ValueKind::Int
                }
                ExpressionKind::Not(inner) => {
                    left.push((*inner, Some(ValueKind::Bool), bindings.clone()));
                    ValueKind::Bool
                }
                ExpressionKind::And(parts) | ExpressionKind::Or(parts) => {
                    left.extend(
                        parts
                            .iter()
                            .map(|&part| (part, Some(ValueKind::Bool), bindings.clone())),
                    );
                    ValueKind::Bool
                }
                ExpressionKind::Compare(operator, a, b) => {
                    // Both sides have the type of the left one; `stage == <name>` is checked where it is compiled.
                    if tree.stage_test(*operator, *a, *b).is_none()
                        && let Some(side) = self.kind(*a, &bindings)
                    {
                        left.extend([
                            (*a, None, bindings.clone()),
                            (*b, Some(side), bindings.clone()),
                        ]);
                    }

                    ValueKind::Bool
                }
                ExpressionKind::Fold(fold, parameter, body) => {
                    let (gives, body_kind) = match fold {
                        Fold::All | Fold::Any => (ValueKind::Bool, ValueKind::Bool),
                        Fold::Count => (ValueKind::Int, ValueKind::Bool),
                        Fold::Sum | Fold::Min | Fold::Max => (ValueKind::Int, ValueKind::Int),
                    };
                    // The body is the same for each constant, so the first one stands for all.
                    if let Some(inner) = self.each(parameter, &bindings).into_iter().next() {
                        left.push((*body, Some(body_kind), inner));
                    }

                    gives
                }
                ExpressionKind::Invariably(_)
                | ExpressionKind::Possibly(_)
                | ExpressionKind::Inevitably(_)
                | ExpressionKind::Ends(_)
                | ExpressionKind::Fires(..) => ValueKind::Bool,
            };

            if let Some(wanted) = wanted
                && found != wanted
            {
                self.mismatch(found, wanted, expression);
            }
        }
    }

    // Checks the arguments waiting to be checked all through, from a list; one met while it is at work only joins the list.
    pub(super) fn check_unchecked(&mut self) {
        if self.checking_arguments {
            return;
        }

        self.checking_arguments = true;
        while let Some((argument, wanted, bindings)) = self.unchecked.pop() {
            self.check_types(argument, wanted, &bindings);
        }

        self.checking_arguments = false;
    }

    pub(super) fn mismatch(&mut self, found: ValueKind, wanted: ValueKind, expression: usize) {
        let error = match (found, wanted, self.name_of(expression)) {
            (ValueKind::Enum(_), ValueKind::Enum(enumeration), Some(name)) => {
                self.not_a(&name.path.name.text, &name.span, enumeration)
            }
            _ => self.wrong_type(found, wanted, expression),
        };
        self.errors.push(error);
    }

    // Reports a value where a constant of an enum is wanted and it is none; the steps of a bool or an int report their own mistakes.
    pub(super) fn expect(&mut self, expression: usize, wanted: ValueKind, bindings: &Bindings<'a>) {
        if let ValueKind::Enum(_) = wanted
            && let Some(found) = self.kind(expression, bindings)
            && found != wanted
        {
            self.mismatch(found, wanted, expression);
        }
    }

    // The type that a const or a function gives; an unknown enum is reported.
    pub(super) fn result_kind(&mut self, type_name: &TypeName) -> Option<ValueKind> {
        Some(match type_name {
            TypeName::Bool => ValueKind::Bool,
            TypeName::Int => ValueKind::Int,
            TypeName::Enum(path) => ValueKind::Enum(self.enumeration_of(path)?),
        })
    }
}
