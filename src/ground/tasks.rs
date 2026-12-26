use super::*;

impl<'a> Grounder<'a> {
    // The first statement of a block of a function, then the rest of it.
    pub(super) fn block_tasks(
        &mut self,
        statements: &'a [usize],
        bindings: Bindings<'a>,
        function: (ValueKind, usize, bool),
        skips: &mut Vec<Vec<usize>>,
        tasks: &mut Vec<Task<'a>>,
    ) {
        let [first, rest @ ..] = statements else {
            return;
        };

        let (kind, end, last) = function;
        let mut inner = bindings.clone();
        match &self.tree.statements[*first] {
            Statement::Return(value, _) => {
                self.expect(*value, kind, &bindings);
                tasks.push(written(*value, kind, bindings));
                if !last || !rest.is_empty() {
                    tasks.push(Task::Skip(end));
                }
            }
            Statement::Local(declaration) => {
                let name = &declaration.name;
                if bindings.get(&name.text).is_some() {
                    self.errors.push(duplicate("name", name));
                }

                // A const of an unknown enum was reported, and so is every use of it.
                if let Some(kind) = self.result_kind(&declaration.type_name) {
                    self.expect(declaration.body, kind, &bindings);
                    // Once a value can change, a const is kept as it is at its line, not worked out again where it is read.
                    // So is one that is more than a number or a name: written in where it is read, a chain of them that read each other would grow at every link.
                    let tree = self.tree;
                    let single = matches!(
                        &tree.expressions[declaration.body].kind,
                        ExpressionKind::Integer(_)
                            | ExpressionKind::Name(Reference {
                                brackets: Brackets::None,
                                ..
                            })
                    );
                    if declaration.changes || self.kept > 0 || !single {
                        let place = self.kept;
                        self.kept += 1;
                        let span = &self.tree.expressions[declaration.body].span;
                        tasks.push(Task::Begin);
                        tasks.extend(kept_tasks(declaration.body, kind, &bindings));
                        tasks.extend([Task::Store(place, span), Task::Join(0)]);
                        inner =
                            inner.with(&name.text, Bound::Kept(place, kind, declaration.changes));
                    } else {
                        // A const that only names another const of its type stands for what that one stands for, so a chain of them is not followed again at every link.
                        let alias = match &tree.expressions[declaration.body].kind {
                            ExpressionKind::Name(reference) => reference.path.alone().and_then(|alone| bindings.get(alone)).filter(|bound| matches!(bound, Bound::Written(_, named, _) if *named == kind)).cloned(),
                            _ => None,
                        };
                        tasks.extend([
                            Task::Begin,
                            written(declaration.body, kind, bindings.clone()),
                            Task::Attempt,
                        ]);
                        inner = inner.with(
                            &name.text,
                            alias.unwrap_or(Bound::Written(declaration.body, kind, bindings)),
                        );
                    }
                }
            }
            Statement::If(condition, then, otherwise) => {
                let (no, after) = (landing(skips), landing(skips));
                tasks.extend([
                    Task::Condition(*condition, bindings.clone(), false),
                    Task::SkipIf(false, no),
                    Task::Block(then, bindings.clone(), kind, end, false),
                ]);
                if !otherwise.is_empty() {
                    tasks.push(Task::Skip(after));
                }

                tasks.extend([
                    Task::Land(no),
                    Task::Block(otherwise, bindings, kind, end, false),
                    Task::Land(after),
                ]);
            }
            Statement::Foreach(parameter, body) => {
                tasks.extend(
                    self.each(parameter, &bindings)
                        .into_iter()
                        .map(|inner| Task::Block(body, inner, kind, end, false)),
                );
            }
            // A value of its own can change; the story cannot.
            Statement::Assign(reference, arithmetic, value, span)
                if let Some(&Bound::Kept(place, kind, true)) = reference
                    .path
                    .alone()
                    .and_then(|name| bindings.get(name))
                    .filter(|_| reference.brackets == Brackets::None) =>
            {
                tasks.push(Task::Begin);
                match arithmetic {
                    None => {
                        self.expect(*value, kind, &bindings);
                        tasks.extend(kept_tasks(*value, kind, &bindings));
                    }
                    Some(_) if kind != ValueKind::Int => {
                        self.errors.push(Diagnostic::error(
                            format!(
                                "`+=` and the like take an int, and this value is {}",
                                self.describe(kind)
                            ),
                            span.clone(),
                            "not an int",
                        ));
                    }
                    Some(arithmetic) => {
                        self.expect(*value, ValueKind::Int, &bindings);
                        tasks.extend([
                            Task::Begin,
                            Task::Emit(Op::Load(1, place)),
                            Task::Begin,
                            Task::Number(*value, bindings.clone(), 1),
                            Task::Combine(*arithmetic, span, false),
                            Task::Join(1),
                        ]);
                    }
                }

                tasks.extend([Task::Store(place, span), Task::Join(0)]);
            }
            // A const and a parameter of the function stay as they are.
            Statement::Assign(reference, ..)
                if let Some(bound) = reference.path.alone().and_then(|name| bindings.get(name)) =>
            {
                let (n, what) = (&reference.path.name.text, self.bound_kind(bound));
                let message = if reference.brackets == Brackets::None {
                    format!("`{n}` is a {what} and cannot be changed")
                } else {
                    format!("`{n}` is a {what} and takes no arguments")
                };
                self.errors
                    .push(Diagnostic::error(message, reference.span.clone(), what));
            }
            Statement::Move(Path {
                name: Name { span, .. },
                ..
            })
            | Statement::Assign(.., span) => {
                self.errors.push(
                    Diagnostic::error(
                        "a function cannot change the story",
                        span.clone(),
                        "a change",
                    )
                    .note(
                        "it works out a value: use `return`, `if`, `foreach` and values of its own",
                    ),
                );
            }
            Statement::Print(..) => {
                self.errors.push(
                    Diagnostic::error("a function cannot print", self.at.clone(), "prints")
                        .note("use `print` in a rule, a checkpoint or an ending"),
                );
            }
        }

        tasks.push(Task::Block(rest, inner, kind, end, last));
    }

    pub(super) fn condition_tasks(
        &mut self,
        expression: usize,
        bindings: Bindings<'a>,
        operand: bool,
        skips: &mut Vec<Vec<usize>>,
        tasks: &mut Vec<Task<'a>>,
    ) {
        // `&&` stops at the first part that fails, `||` at the first that holds.
        let mut join = |all: bool, parts: Vec<Task<'a>>| {
            let landing = landing(skips);
            for (i, part) in parts.into_iter().enumerate() {
                if i > 0 {
                    tasks.push(Task::SkipIf(!all, landing));
                }

                tasks.push(part);
            }

            tasks.push(Task::Land(landing));
        };

        let tree = self.tree;
        match &tree.expressions[expression].kind {
            ExpressionKind::Name(reference) => {
                if let Some(found) = self.find(reference, &bindings) {
                    if found.kind() == ValueKind::Bool {
                        return self.found_tasks(found, 1, tasks);
                    }

                    let error = self.wrong_type(found.kind(), ValueKind::Bool, expression);
                    self.errors
                        .push(if operand { binds_first(error) } else { error });
                }
            }
            ExpressionKind::Compare(operator, left, right) => {
                self.compare(*left, *operator, *right, bindings, tasks)
            }
            ExpressionKind::Not(inner) => tasks.extend([
                Task::Condition(*inner, bindings, true),
                Task::Emit(Op::Flip),
            ]),
            ExpressionKind::And(parts) => join(
                true,
                parts
                    .iter()
                    .map(|&part| Task::Condition(part, bindings.clone(), false))
                    .collect(),
            ),
            ExpressionKind::Or(parts) => join(
                false,
                parts
                    .iter()
                    .map(|&part| Task::Condition(part, bindings.clone(), false))
                    .collect(),
            ),
            ExpressionKind::Fold(fold @ (Fold::All | Fold::Any), parameter, body) => {
                let parts = self
                    .each(parameter, &bindings)
                    .into_iter()
                    .map(|inner| Task::Condition(*body, inner, false))
                    .collect();
                join(*fold == Fold::All, parts);
            }
            // A claim with a condition of its own: the condition goes into steps of its own, on top of these, and then the claim is read here.
            ExpressionKind::Invariably(condition)
            | ExpressionKind::Possibly(condition)
            | ExpressionKind::Inevitably(condition)
            | ExpressionKind::Fires(_, Some(condition)) => {
                let shape = match &tree.expressions[expression].kind {
                    ExpressionKind::Invariably(_) => Shape::Invariably,
                    ExpressionKind::Possibly(_) => Shape::Possibly,
                    ExpressionKind::Inevitably(_) => Shape::Inevitably,
                    ExpressionKind::Fires(reference, _) => {
                        Shape::FiresThen(self.fired(reference, &bindings))
                    }
                    _ => unreachable!("only these claims have a condition"),
                };
                let span = &tree.expressions[expression].span;
                tasks.extend([
                    Task::ClaimOpen,
                    Task::Condition(*condition, bindings, false),
                    Task::ClaimClose(shape, span),
                ]);
            }
            // A claim about firing whose instance a value of the state picks fails where working that value out fails; the others cannot fail.
            claim @ (ExpressionKind::Ends(_) | ExpressionKind::Fires(..)) => {
                let found = self.claim(claim, &bindings);
                let place = (self.variables.len() + found) as u32;
                if let Claim::Fires(Fired::Picked(_)) = self.claims.items[found] {
                    tasks.push(Task::ClaimRead(place, &tree.expressions[expression].span));
                } else {
                    tasks.push(Task::Emit(Op::TestVariable(place, Operator::Equal, 1)));
                }
            }
            _ => {
                let error = self.wrong_type(ValueKind::Int, ValueKind::Bool, expression);
                self.errors
                    .push(if operand { binds_first(error) } else { error });
                tasks.push(Task::Number(expression, bindings, 1));
            }
        }
    }

    pub(super) fn number_tasks(
        &mut self,
        expression: usize,
        bindings: Bindings<'a>,
        times: i64,
        tasks: &mut Vec<Task<'a>>,
    ) {
        let tree = self.tree;
        let span = &tree.expressions[expression].span;
        // An argument can be a constant in one use and not in the next.
        let certain = || !bindings.written();
        match &tree.expressions[expression].kind {
            ExpressionKind::Integer(n) => tasks.push(Task::Emit(Op::AddConstant(times * n))),
            ExpressionKind::Name(reference) => {
                if let Some(found) = self.find(reference, &bindings) {
                    if found.kind() == ValueKind::Int {
                        return self.found_tasks(found, times, tasks);
                    }

                    let error = self.wrong_type(found.kind(), ValueKind::Int, expression);
                    self.errors.push(error);
                }
            }
            ExpressionKind::Negate(inner) => tasks.push(Task::Number(*inner, bindings, -times)),
            ExpressionKind::Arithmetic(
                sign @ (Arithmetic::Add | Arithmetic::Subtract),
                left,
                right,
            ) => {
                let right_times = if *sign == Arithmetic::Add {
                    times
                } else {
                    -times
                };
                tasks.extend([
                    Task::Number(*left, bindings.clone(), times),
                    Task::Number(*right, bindings, right_times),
                ]);
            }
            ExpressionKind::Arithmetic(arithmetic, left, right) => {
                let certain = certain();
                tasks.extend([
                    Task::Begin,
                    Task::Number(*left, bindings.clone(), 1),
                    Task::Begin,
                    Task::Number(*right, bindings, 1),
                ]);
                tasks.extend([Task::Combine(*arithmetic, span, certain), Task::Join(times)]);
            }
            ExpressionKind::Clamp(bounded, parts) => {
                tasks.extend(
                    parts
                        .iter()
                        .flat_map(|&part| [Task::Begin, Task::Number(part, bindings.clone(), 1)]),
                );
                tasks.extend([Task::Clamp(*bounded, span, certain()), Task::Join(times)]);
            }
            ExpressionKind::Fold(Fold::Count, parameter, body) => {
                for inner in self.each(parameter, &bindings) {
                    tasks.extend([
                        Task::Emit(Op::Save),
                        Task::Condition(*body, inner, false),
                        Task::Emit(Op::Count(times)),
                    ]);
                }
            }
            ExpressionKind::Fold(Fold::Sum, parameter, body) => {
                tasks.extend(
                    self.each(parameter, &bindings)
                        .into_iter()
                        .map(|inner| Task::Number(*body, inner, times)),
                );
            }
            ExpressionKind::Fold(fold @ (Fold::Min | Fold::Max), parameter, body) => {
                let arithmetic = if *fold == Fold::Min {
                    Arithmetic::Min
                } else {
                    Arithmetic::Max
                };
                let each = self.each(parameter, &bindings);
                if each.is_empty() {
                    return;
                }

                for (i, inner) in each.into_iter().enumerate() {
                    tasks.extend([Task::Begin, Task::Number(*body, inner, 1)]);
                    if i > 0 {
                        tasks.push(Task::Combine(arithmetic, span, false));
                    }
                }

                tasks.push(Task::Join(times));
            }
            _ => {
                let error = self.wrong_type(ValueKind::Bool, ValueKind::Int, expression);
                self.errors.push(error);
                tasks.push(Task::Condition(expression, bindings, false));
            }
        }
    }

    pub(super) fn schema(&mut self, reference: &Reference) -> Option<usize> {
        let symbol = self.known(self.names.find_rule(&reference.path))?;
        self.schema_index.get(&symbol).copied()
    }

    // `==` and `!=` compare two ints, two bools, two values of one enum, or `stage` with a stage; ordering compares only ints.
    pub(super) fn compare(
        &mut self,
        left: usize,
        operator: Operator,
        right: usize,
        bindings: Bindings<'a>,
        tasks: &mut Vec<Task<'a>>,
    ) {
        let tree = self.tree;
        let span = tree.expressions[left].span.start..tree.expressions[right].span.end;
        match tree.stage_test(operator, left, right) {
            Some(Ok(path)) => {
                if self.not_fixed("bool", &span) {
                    return;
                }

                if let Some(stage) = self.stage(path) {
                    tasks.push(Task::Emit(Op::Stage(
                        stage as u32,
                        operator == Operator::Equal,
                    )));
                }

                return;
            }
            Some(Err(())) => {
                return self.errors.push(Diagnostic::error(
                    "`stage` compares only with the name of a stage, by `==` or `!=`",
                    span,
                    "here",
                ));
            }
            None => {}
        }

        let kinds = [left, right].map(|side| self.kind(side, &bindings));
        // The steps are of no use after a mistake here, but a side that is more than a name can hold others.
        let longer: Vec<Task> = [left, right]
            .into_iter()
            .zip(kinds)
            .filter(|(side, kind)| self.name_of(*side).is_none() && *kind == Some(ValueKind::Int))
            .map(|(side, _)| Task::Number(side, bindings.clone(), 1))
            .collect();
        let [Some(a), Some(b)] = kinds else {
            return tasks.extend(longer);
        };

        if a != b {
            // A bool beside another type is most often a comparison that was meant to stand inside.
            let error = match [(a, left, b), (b, right, a)]
                .into_iter()
                .find(|(kind, ..)| *kind == ValueKind::Bool)
            {
                Some((_, side, other)) => {
                    let (place, other) =
                        (tree.expressions[side].span.clone(), self.describe(other));
                    match self.name_of(side) {
                        Some(name) => {
                            let name = &name.path.name.text;
                            Diagnostic::error(
                                format!("`{name}` is a bool and cannot be compared with {other}"),
                                place,
                                "bool",
                            )
                            .note(format!("use it as a condition: `{name}` or `!{name}`"))
                        }
                        None => binds_first(Diagnostic::error(
                            format!("a condition cannot be compared with {other}"),
                            place,
                            "this is a condition",
                        )),
                    }
                }
                None => Diagnostic::error(
                    format!(
                        "cannot compare {} with {}",
                        self.describe(a),
                        self.describe(b)
                    ),
                    span,
                    "different types",
                ),
            };
            self.errors.push(error);
            return tasks.extend(longer);
        }

        if a != ValueKind::Int && !matches!(operator, Operator::Equal | Operator::NotEqual) {
            let what = if a == ValueKind::Bool {
                "bools"
            } else {
                "enums"
            };
            self.errors.push(Diagnostic::error(
                format!("{what} can only be compared with `==` or `!=`"),
                span,
                "here",
            ));
            return;
        }

        if a == ValueKind::Bool {
            // Each side counts 1 if it holds, and their difference is compared with 0.
            let counted = |side: usize, times: i64, bindings: Bindings<'a>| {
                [
                    Task::Emit(Op::Save),
                    Task::Condition(side, bindings, false),
                    Task::Emit(Op::Count(times)),
                ]
            };
            tasks.push(Task::Open);
            tasks.extend(counted(left, 1, bindings.clone()));
            tasks.extend(counted(right, -1, bindings));
            return tasks.push(Task::Close(operator));
        }

        // `left - right` is compared with 0.
        tasks.extend([
            Task::Open,
            Task::Value(left, bindings.clone(), 1),
            Task::Value(right, bindings, -1),
            Task::Close(operator),
        ]);
    }
}

// Reads a value by a position: a bool into the answer, with the running number left as it was; any other added this many times.
pub(super) fn read_tasks<'a>(
    kind: ValueKind,
    position: Vec<Task<'a>>,
    read: Task<'a>,
    times: i64,
    tasks: &mut Vec<Task<'a>>,
) {
    if kind == ValueKind::Bool {
        tasks.push(Task::Emit(Op::Save));
        tasks.extend(position);
        tasks.extend([
            read,
            Task::Emit(Op::Test(Operator::Equal, 1)),
            Task::Emit(Op::Count(0)),
        ]);
        return;
    }

    tasks.push(Task::Begin);
    tasks.extend(position);
    tasks.extend([read, Task::Join(times)]);
}

// A new place to skip to.
pub(super) fn landing(skips: &mut Vec<Vec<usize>>) -> usize {
    skips.push(Vec::new());
    skips.len() - 1
}

// The steps of an expression of this type as a number; a bool is 0 or 1: how many of this one condition hold.
pub(super) fn value_tasks<'a>(
    expression: usize,
    kind: ValueKind,
    bindings: &Bindings<'a>,
) -> Vec<Task<'a>> {
    match kind {
        ValueKind::Bool => vec![
            Task::Emit(Op::Save),
            Task::Condition(expression, bindings.clone(), false),
            Task::Emit(Op::Count(1)),
        ],
        _ => vec![Task::Value(expression, bindings.clone(), 1)],
    }
}

// The steps that leave a value of this type as the running number, with its type checked: a bool as 0 or 1.
pub(super) fn kept_tasks<'a>(
    expression: usize,
    kind: ValueKind,
    bindings: &Bindings<'a>,
) -> Vec<Task<'a>> {
    if kind == ValueKind::Int {
        vec![Task::Number(expression, bindings.clone(), 1)]
    } else {
        value_tasks(expression, kind, bindings)
    }
}

// The steps of a value of this type.
pub(super) fn written(expression: usize, kind: ValueKind, bindings: Bindings<'_>) -> Task<'_> {
    match kind {
        ValueKind::Bool => Task::Condition(expression, bindings, false),
        ValueKind::Int => Task::Number(expression, bindings, 1),
        ValueKind::Enum(_) | ValueKind::Stage => Task::Value(expression, bindings, 1),
    }
}

pub(super) fn binds_first(error: Diagnostic) -> Diagnostic {
    error.note("`!` applies before a comparison: write `!(a == b)`, and join comparisons with `&&`")
}
