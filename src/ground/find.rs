use super::*;

impl<'a> Grounder<'a> {
    // What a name means where a value is expected: a parameter, a variable, a const, a function, an enum constant, or `true` and `false`, the first that fits.
    // A parameter hides everything declared outside, as in C#.
    // One with arguments is found after the names with arguments nested in them, from the innermost out, and each is remembered:
    // finding the outer one then only looks them up, so a deep nesting costs a loop and not the stack.
    pub(super) fn find(
        &mut self,
        reference: &'a Reference,
        bindings: &Bindings<'a>,
    ) -> Option<Found<'a>> {
        if reference.arguments.is_empty() {
            return self.find_now(reference, bindings);
        }

        let opened = self.open_scope();
        let found = self.find_remembered(reference, bindings);
        if opened {
            self.close_scope();
        }

        found
    }

    // What names with arguments and enum arguments stand for is remembered while the outermost expression is worked on.
    pub(super) fn open_scope(&mut self) -> bool {
        let opened = self.found.is_none();
        if opened {
            self.found = Some(HashMap::new());
        }

        opened
    }

    pub(super) fn close_scope(&mut self) {
        self.found = None;
    }

    pub(super) fn find_remembered(
        &mut self,
        reference: &'a Reference,
        bindings: &Bindings<'a>,
    ) -> Option<Found<'a>> {
        let key = |reference: &Reference| {
            (
                std::ptr::from_ref(reference) as usize,
                bindings.0.as_ref().map_or(0, |b| Rc::as_ptr(b) as usize),
            )
        };
        let remembered = |g: &Self, reference: &Reference| {
            g.found
                .as_ref()
                .is_some_and(|found| found.contains_key(&key(reference)))
        };
        if let Some((_, found)) = self
            .found
            .as_ref()
            .and_then(|found| found.get(&key(reference)))
        {
            return found.clone();
        }

        // The ones nested in it that are not remembered yet, innermost last, so they are found innermost first.
        let tree = self.tree;
        let (mut nested, mut left) = (Vec::new(), reference.arguments.clone());
        while let Some(expression) = left.pop() {
            if let ExpressionKind::Name(inner) = &tree.expressions[expression].kind
                && !inner.arguments.is_empty()
                && !remembered(self, inner)
            {
                nested.push(expression);
                left.extend(inner.arguments.iter().copied());
            }
        }

        for &expression in nested.iter().rev() {
            let _ = self.kind(expression, bindings);
        }

        let found = self.find_now(reference, bindings);
        if let Some(memory) = &mut self.found {
            memory.insert(key(reference), (bindings.clone(), found.clone()));
        }

        found
    }

    // What a name bound in a block is, for a message.
    pub(super) fn bound_kind(&self, bound: &Bound<'a>) -> &'static str {
        match bound {
            Bound::Local(.., true) | Bound::Kept(.., true) => "value of its block",
            Bound::Local(..) | Bound::Kept(..) => "const",
            // A const of a function before any value of it changes is written where it is read, as an argument is.
            Bound::Written(body, ..) if self.tree.statements.iter().any(|statement| matches!(statement, Statement::Local(declaration) if declaration.body == *body)) => "const",
            _ => "parameter",
        }
    }

    pub(super) fn find_now(
        &mut self,
        reference: &'a Reference,
        bindings: &Bindings<'a>,
    ) -> Option<Found<'a>> {
        let (path, span) = (&reference.path, &reference.span);
        if reference.is_stage() {
            self.errors.push(
                Diagnostic::error(
                    "`stage` is not a value of its own",
                    span.clone(),
                    "the current stage",
                )
                .note("compare it, as in `stage == <name>`"),
            );
            return None;
        }

        let n = path.name.text.as_str();
        if let Some(bound) = path.alone().and_then(|name| bindings.get(name)) {
            if reference.brackets != Brackets::None {
                let what = self.bound_kind(bound);
                self.errors.push(Diagnostic::error(
                    format!("`{n}` is a {what} and takes no arguments"),
                    span.clone(),
                    "here",
                ));
                return None;
            }

            return Some(match bound {
                Bound::Constant(constant) => {
                    let c = &self.constants[*constant];
                    Found::Constant(c.enumeration, c.position)
                }
                Bound::Written(value, kind, around) => {
                    Found::Written(*value, *kind, around.clone())
                }
                Bound::Local(place, kind, _) => Found::Variable(*place, *kind),
                Bound::Kept(place, kind, _) | Bound::Parameter(place, kind) => {
                    Found::Kept(*place, *kind)
                }
            });
        }

        let spaces = [Space::Value, Space::Constant];
        let Some(symbol) = self.known(self.names.look(path, &spaces))? else {
            if let (Some("true" | "false"), true) =
                (path.alone(), reference.brackets == Brackets::None)
            {
                return Some(Found::Bool(n == "true"));
            }

            let beside: Vec<&str> = bindings.iter().map(|binding| binding.name).collect();
            let error = self.names.unknown_beside(path, &spaces, "name", &beside);
            self.errors.push(match n {
                "min" | "max" | "clamp" => error.note(format!("the function is `math.{n}(...)`")),
                "all" | "any" | "count" | "sum" => {
                    error.note(format!("the fold is `fold.{n}(T x, ...)`"))
                }
                _ => error,
            });
            return None;
        };

        match self.names.symbols[symbol].kind {
            kind @ (SymbolKind::Const | SymbolKind::Function) => {
                // One that refers to itself was reported.
                let definition = *self.definitions.get(&symbol)?;
                let table = if let Definition::Const(declaration) = definition {
                    Some(declaration).filter(|declaration| !declaration.indices.is_empty())
                } else {
                    None
                };
                let (what, wanted, how) = match (kind, table) {
                    (SymbolKind::Function, _) => {
                        ("function", Brackets::Round, "call it with `( )`")
                    }
                    (_, Some(_)) => ("const", Brackets::Square, "index it with `[ ]`"),
                    _ => ("const", Brackets::None, "write it without brackets"),
                };
                if reference.brackets != wanted {
                    self.errors.push(Diagnostic::error(
                        format!("`{n}` is a {what}; {how}"),
                        span.clone(),
                        what,
                    ));
                    return None;
                }

                let gives = self.result_kind(definition.type_name())?;
                if let Some(declaration) = table {
                    // The value that is written for these constants, or the one for all of them; by a position where an index follows the state.
                    let indices = self.tables.get(&symbol)?.indices.clone();
                    let chosen = self.arguments(reference, &indices, bindings)?;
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
                    let Some(constants) = constants else {
                        // A table with more entries than a number holds is too large.
                        let Some(position) = self.position(&chosen, &indices) else {
                            self.grow(usize::MAX);
                            return None;
                        };

                        return Some(Found::Tabled(symbol, gives, bindings.clone(), position));
                    };

                    // An entry worked out already is its value; written in again, a table that reads another one twice would double at every step.
                    if let Some(Some(entries)) = self.entries.get(&symbol)
                        && let Some(value) = entries
                            .written
                            .get(&constants)
                            .copied()
                            .or(entries.otherwise)
                    {
                        return Some(Found::Value(value, gives));
                    }

                    let entry = self
                        .tables
                        .get(&symbol)?
                        .entries
                        .get(&constants)
                        .copied()
                        .unwrap_or(declaration.body);
                    return Some(Found::Written(entry, gives, Bindings::default()));
                }

                let types = self.parameter_types(definition.parameters())?;
                if !self.count_arguments(reference, types.len()) {
                    return None;
                }

                // Every argument is checked, all through, also one the function never reads: its own type here, what is inside it from a list,
                // so calls nested in sums nested in calls, however deep, take no more stack.
                // Types follow the names in scope and not their values, so each call is checked once, whichever constants a fold or a rule gives it.
                // One of a wrong type was reported, and a function given it would work out nothing that means anything.
                let call = std::ptr::from_ref(reference) as usize;
                let fine = match self.checked_calls.get(&call) {
                    Some(&fine) => fine,
                    None => {
                        let errors = self.errors.len();
                        for (&argument, &wanted) in reference.arguments.iter().zip(&types) {
                            if let Some(found) = self.kind(argument, bindings)
                                && found != wanted
                            {
                                self.mismatch(found, wanted, argument);
                            }

                            self.unchecked.push((argument, wanted, bindings.clone()));
                        }

                        let fine = self.errors.len() == errors;
                        self.checked_calls.insert(call, fine);
                        self.check_unchecked();
                        fine
                    }
                };
                if !fine {
                    return None;
                }

                Some(match definition {
                    Definition::Const(_) => {
                        Found::Definition(symbol, definition, Bindings::default(), gives)
                    }
                    Definition::Function(_) => {
                        Found::Call(symbol, &reference.arguments, bindings.clone(), gives)
                    }
                })
            }
            SymbolKind::Constant => {
                if reference.brackets != Brackets::None {
                    self.errors.push(Diagnostic::error(
                        format!("`{n}` is a constant and takes no arguments"),
                        span.clone(),
                        "here",
                    ));
                    return None;
                }

                let c = &self.constants[*self.constant_index.get(&symbol)?];
                Some(Found::Constant(c.enumeration, c.position))
            }
            kind => {
                if self.not_fixed(
                    if kind == SymbolKind::Bool {
                        "bool"
                    } else {
                        "number"
                    },
                    span,
                ) {
                    return None;
                }

                if reference.brackets == Brackets::Round && reference.arguments.is_empty() {
                    self.errors.push(Diagnostic::error(
                        format!("`{n}` is a variable; write it without `( )`"),
                        span.clone(),
                        "drop the `( )`",
                    ));
                    return None;
                }

                if reference.brackets == Brackets::Round {
                    let written = |&argument: &usize| {
                        self.name_of(argument)
                            .map_or("...", |name| name.path.name.text.as_str())
                    };
                    let arguments: Vec<&str> = reference.arguments.iter().map(written).collect();
                    self.errors.push(
                        Diagnostic::error(
                            format!("`{n}` is a variable; index it with `[ ]`"),
                            span.clone(),
                            "use `[ ]`",
                        )
                        .note(format!("write `{n}[{}]`", arguments.join(", "))),
                    );
                    return None;
                }

                // A variable whose type is unknown was reported.
                let Declaration {
                    base,
                    indices,
                    kind,
                } = self.declarations.get(&symbol)?;
                let (base, indices, kind) = (*base, indices.clone(), *kind);
                let chosen = self.arguments(reference, &indices, bindings)?;
                let position = self.position(&chosen, &indices)?;
                let count = indices
                    .iter()
                    .map(|&enumeration| self.enumerations[enumeration].constants.len())
                    .product();
                let fixed: Option<i64> = position
                    .iter()
                    .map(|&(chosen, times, _)| {
                        if let Chosen::Constant(constant) = chosen {
                            Some(times * self.constants[constant].position as i64)
                        } else {
                            None
                        }
                    })
                    .sum();
                Some(match fixed {
                    Some(offset) => Found::Variable(base + offset as usize, kind),
                    None => Found::Indexed(base, count, kind, bindings.clone(), position),
                })
            }
        }
    }

    // Reports something that changes in a play where the value has to be known before the search.
    pub(super) fn not_fixed(&mut self, wanted: &str, span: &Span) -> bool {
        let Some(fixed) = &self.fixed else {
            return false;
        };

        let error = if fixed.start <= span.start && span.end <= fixed.end {
            Diagnostic::error(
                format!("expected a constant {wanted}"),
                span.clone(),
                "not constant",
            )
        } else {
            Diagnostic::error(
                format!("expected a constant {wanted}"),
                fixed.clone(),
                "calls a function that reads the state",
            )
        };
        self.errors.push(error.note("this value is worked out once, before the story starts; for one that follows the state, write a function: `int name() { return ...; }`"));
        true
    }
}
