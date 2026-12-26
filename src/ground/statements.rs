use super::*;

impl<'a> Grounder<'a> {
    // The statements of a rule, a checkpoint or an ending, with every `if` as skips over the block that is not taken.
    // An ending only looks: nothing in it can change the state.
    pub(super) fn statements(
        &mut self,
        statements: &'a [usize],
        bindings: &Bindings<'a>,
        only_looks: bool,
    ) -> Vec<Change> {
        let tree = self.tree;
        let mut out = Vec::new();
        let mut left = vec![Step::Block(statements, bindings.clone(), 0)];
        while let Some(step) = left.pop() {
            if !self.grow(STEP) {
                break;
            }

            let (statement, rest, bindings, locals) = match step {
                Step::Block([], ..) => continue,
                Step::Block([first, rest @ ..], bindings, locals) => {
                    (&tree.statements[*first], rest, bindings, locals)
                }
                Step::Else(unless, otherwise, bindings, locals) => {
                    if !otherwise.is_empty() {
                        left.extend([
                            Step::Land(out.len()),
                            Step::Block(otherwise, bindings, locals),
                        ]);
                        out.push(Change::Skip(0));
                    }

                    land(&mut out, unless);
                    continue;
                }
                Step::Land(skip) => {
                    land(&mut out, skip);
                    continue;
                }
            };

            if let Statement::Local(declaration) = statement {
                let name = &declaration.name;
                if bindings.get(&name.text).is_some() {
                    self.errors.push(duplicate("name", name));
                }

                let Some(kind) = self.result_kind(&declaration.type_name) else {
                    left.push(Step::Block(rest, bindings, locals));
                    continue;
                };

                let place = self.variables.len() + locals;
                if let Some(code) = self.typed(declaration.body, kind, &bindings) {
                    // Any 64-bit number, if it can fail.
                    let largest = self.largest(&code.steps, code.links()).unwrap_or(1 << 63);
                    self.locals.truncate(locals);
                    self.locals.push(largest);
                    out.push(Change::Keep(place, code));
                }

                left.push(Step::Block(
                    rest,
                    bindings.with(&name.text, Bound::Local(place, kind, declaration.changes)),
                    locals + 1,
                ));
                continue;
            }

            left.push(Step::Block(rest, bindings.clone(), locals));
            // A value of the block can change; only the story cannot.
            if let Statement::Assign(reference, arithmetic, value, span) = statement
                && let Some(&Bound::Local(place, kind, true)) = reference
                    .path
                    .alone()
                    .and_then(|name| bindings.get(name))
                    .filter(|_| reference.brackets == Brackets::None)
            {
                out.extend(self.change_local((place, kind), *arithmetic, *value, span, &bindings));
                continue;
            }

            if only_looks
                && let Statement::Move(Path {
                    name: Name { span, .. },
                    ..
                })
                | Statement::Assign(.., span) = statement
            {
                self.errors.push(Diagnostic::error("an ending cannot change the story", span.clone(), "a change").note("its block only prints and works out values of its own: use `print`, `if`, `foreach` and values of the block"));
                continue;
            }

            match statement {
                Statement::Move(path) => out.extend(self.stage(path).map(Change::Move)),
                Statement::Foreach(parameter, body) => {
                    left.extend(
                        self.each(parameter, &bindings)
                            .into_iter()
                            .rev()
                            .map(|inner| Step::Block(body, inner, locals)),
                    );
                }
                Statement::If(condition, then, otherwise) => {
                    let condition = self.condition(*condition, &bindings);
                    left.extend([
                        Step::Else(out.len(), otherwise, bindings.clone(), locals),
                        Step::Block(then, bindings, locals),
                    ]);
                    out.push(Change::Unless(condition, 0));
                }
                Statement::Assign(reference, arithmetic, value, span) => self.assign(
                    reference,
                    *arithmetic,
                    *value,
                    span,
                    (&bindings, locals),
                    &mut out,
                ),
                Statement::Print(pieces) => {
                    let parts = pieces.iter().filter_map(|piece| match piece {
                        Piece::Text(text) => Some(Part::Text(text.clone())),
                        Piece::Value(value)
                            if self.name_of(*value).is_some_and(Reference::is_stage) =>
                        {
                            Some(Part::Stage)
                        }
                        Piece::Value(value) => {
                            let kind = self.kind(*value, &bindings)?;
                            Some(Part::Value(self.value(*value, kind, &bindings), kind))
                        }
                    });
                    out.push(Change::Print(parts.collect()));
                }
                Statement::Return(_, span) => self.errors.push(Diagnostic::error(
                    "`return` stands only in a function",
                    span.clone(),
                    "here",
                )),
                Statement::Local(_) => unreachable!("handled above"),
            }
        }

        out
    }

    // `x = value` or `x += n` for a value of the block, kept in its place after the variables.
    pub(super) fn change_local(
        &mut self,
        (place, kind): (usize, ValueKind),
        arithmetic: Option<Arithmetic>,
        value: usize,
        span: &'a Span,
        bindings: &Bindings<'a>,
    ) -> Option<Change> {
        let code = match arithmetic {
            None => self.typed(value, kind, bindings),
            Some(_) if kind != ValueKind::Int => {
                let n = self
                    .name_of(value)
                    .map_or("it", |name| name.path.name.text.as_str())
                    .to_string();
                self.errors.push(
                    Diagnostic::error(
                        format!(
                            "`+=` and the like take an int, and this value is {}",
                            self.describe(kind)
                        ),
                        span.clone(),
                        "not an int",
                    )
                    .note(format!("write `{n} = ...;`")),
                );
                None
            }
            Some(arithmetic) => {
                let tasks = vec![
                    Task::Begin,
                    Task::Emit(Op::Add(1, place as u32)),
                    Task::Begin,
                    Task::Number(value, bindings.clone(), 1),
                    Task::Combine(arithmetic, span, false),
                    Task::Join(1),
                ];
                Some(self.code(span, tasks))
            }
        };

        let code = code?;
        // Any 64-bit number, if it can fail; it only grows, so what was read before keeps a bound that holds.
        let largest = self.largest(&code.steps, code.links()).unwrap_or(1 << 63);
        let local = place - self.variables.len();
        if let Some(bound) = self.locals.get_mut(local) {
            *bound = (*bound).max(largest);
        }

        Some(Change::Keep(place, code))
    }

    // `x = value` for any variable, `x += n` and the like for an int.
    // With an index that follows the state, its position is worked out once and kept in the place after the values of the block, and the one variable it names then is changed.
    pub(super) fn assign(
        &mut self,
        reference: &'a Reference,
        arithmetic: Option<Arithmetic>,
        value: usize,
        span: &Span,
        (bindings, locals): (&Bindings<'a>, usize),
        out: &mut Vec<Change>,
    ) {
        let n = reference.path.name.text.as_str();
        // Its brackets and arguments are checked the same way as where it is read.
        let Some(found) = self.find(reference, bindings) else {
            return;
        };

        let fixed = match (
            reference.path.alone().and_then(|name| bindings.get(name)),
            &found,
        ) {
            // A const table gives what is written for the constants.
            (Some(Bound::Local(.., false) | Bound::Kept(.., false)), _)
            | (
                None,
                Found::Definition(_, Definition::Const(_), ..)
                | Found::Written(..)
                | Found::Tabled(..)
                | Found::Value(..),
            ) => Some("const"),
            (None, Found::Call(..)) => Some("function"),
            (Some(bound), _) => Some(self.bound_kind(bound)),
            (None, Found::Constant(..)) => Some("constant"),
            (None, Found::Bool(_)) => Some("bool value"),
            _ => None,
        };

        if let Some(what) = fixed {
            self.errors.push(Diagnostic::error(
                format!("`{n}` is a {what} and cannot be changed"),
                reference.span.clone(),
                what,
            ));
        }

        if fixed.is_some() {
            return;
        }

        let (variables, declared): (Vec<(Option<Code>, usize)>, ValueKind) = match found {
            Found::Variable(variable, kind) => (vec![(None, variable)], kind),
            Found::Indexed(base, count, kind, around, position) => {
                let positions = self.positions(&position);
                if !self.grow(positions.len().saturating_mul(3 * STEP)) {
                    return;
                }

                let place = self.variables.len() + locals;
                let tasks = self.position_tasks(&position, &around);
                let worked = self.code(&reference.span, tasks);
                self.locals.truncate(locals);
                self.locals.push(count as u128);
                out.push(Change::Keep(place, worked));
                let variables = positions.into_iter().map(|at| {
                    (
                        Some(Code::new(vec![Op::TestVariable(
                            place as u32,
                            Operator::Equal,
                            at,
                        )])),
                        base + at as usize,
                    )
                });
                (variables.collect(), kind)
            }
            _ => return,
        };
        let span = span.clone();
        // A value for one of many variables is worked out once and kept in the place after the position, so each change reads it instead of holding all of it.
        let shared = (variables.len() > 1).then_some(self.variables.len() + locals + 1);
        let change: Box<dyn Fn(usize) -> Change> = match arithmetic {
            None => {
                let Some(value) = self.typed(value, declared, bindings) else {
                    return;
                };

                let value = self.shared_value(value, shared, out);
                Box::new(move |variable| Change::Set {
                    variable,
                    value: value.clone(),
                    span: span.clone(),
                })
            }
            Some(_) if declared != ValueKind::Int => {
                let error = Diagnostic::error(
                    format!(
                        "`{n}` is {}; `+=` and the like take an int",
                        self.describe(declared)
                    ),
                    span,
                    "not an int",
                )
                .note(format!("write `{n} = ...;`"));
                return self.errors.push(error);
            }
            Some(arithmetic) => {
                // Taking away is adding the negative.
                let (arithmetic, times) = if arithmetic == Arithmetic::Subtract {
                    (Arithmetic::Add, -1)
                } else {
                    (arithmetic, 1)
                };
                let amount = self.code(
                    self.span(value),
                    vec![Task::Number(value, bindings.clone(), times)],
                );
                if matches!(arithmetic, Arithmetic::Divide | Arithmetic::Remainder)
                    && matches!(amount.steps.as_slice(), [Op::AddConstant(0)])
                {
                    self.certain(Some(Reason::DivisionByZero), &span, true);
                }

                let amount = self.shared_value(amount, shared, out);
                Box::new(move |variable| Change::Update {
                    variable,
                    arithmetic,
                    amount: amount.clone(),
                    span: span.clone(),
                })
            }
        };

        // Each but the last is skipped unless it is at the position, and ends by going past the rest.
        let (first, last) = (out.len(), variables.len() - 1);
        let end = first + 3 * last + 1;
        for (i, (at, variable)) in variables.into_iter().enumerate() {
            match at {
                Some(at) if i < last => out.extend([
                    Change::Unless(at, first + 3 * (i + 1)),
                    change(variable),
                    Change::Skip(end),
                ]),
                _ => {
                    out.push(change(variable));
                    break;
                }
            }
        }
    }

    // A value kept in `place` before the changes that read it, if it is more than one step; otherwise the value itself.
    pub(super) fn shared_value(
        &mut self,
        code: Code,
        place: Option<usize>,
        out: &mut Vec<Change>,
    ) -> Code {
        let Some(place) = place.filter(|_| code.steps.len() > 1) else {
            return code;
        };

        // Any 64-bit number, if it can fail.
        let largest = self.largest(&code.steps, code.links()).unwrap_or(1 << 63);
        self.locals.truncate(place - self.variables.len());
        self.locals.push(largest);
        out.push(Change::Keep(place, code));
        Code::new(vec![Op::Add(1, place as u32)])
    }
}
