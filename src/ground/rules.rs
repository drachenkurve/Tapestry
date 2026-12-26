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

    pub(super) fn declare_schemas(&mut self, loaded: &'a Loaded) -> Vec<Schema> {
        let mut schemas = Vec::new();
        for item in loaded.items() {
            let ItemKind::Stage(stage_name, rules) = &item.kind else {
                continue;
            };

            // A second stage with the same name was already reported.
            let Some(&stage) = self
                .names
                .declared(stage_name)
                .and_then(|symbol| self.stage_index.get(&symbol))
            else {
                continue;
            };

            let stage_label = self.stages[stage].name.clone();
            for written in rules {
                self.at = written.name.span.clone();
                let Some(symbol) = self.names.declared(&written.name) else {
                    continue;
                };

                let limit = self.limit(written.limit, "limit");
                let total = self.limit(written.total, "total").map(|total| {
                    self.hidden(
                        format!("total({stage_label}.{})", written.name.text),
                        i64::from(total),
                        &written.name.span,
                    )
                });
                let types = self.enum_types(&written.parameters).unwrap_or_default();
                let (mut counters, mut decided) = (HashMap::new(), HashMap::new());
                for arguments in self.combinations(&types) {
                    let instance = format!(
                        "{stage_label}.{}",
                        self.instance_name(&written.name.text, &arguments, "[]")
                    );
                    if let Some(limit) = limit {
                        counters.insert(
                            arguments.clone(),
                            self.hidden(
                                format!("limit({instance})"),
                                i64::from(limit),
                                &written.name.span,
                            ),
                        );
                    }

                    if written.optional {
                        decided.insert(
                            arguments.clone(),
                            self.hidden(format!("decided({instance})"), 1, &written.name.span),
                        );
                    }
                }

                schemas.push(Schema {
                    name: format!("{stage_label}.{}", written.name.text),
                    span: written.name.span.clone(),
                });
                self.schema_index.insert(symbol, self.schemas.len());
                self.schemas.push(SchemaEntry {
                    stage,
                    written,
                    types,
                    counters,
                    decided,
                    total,
                    instances: HashMap::new(),
                });
            }
        }

        schemas
    }

    pub(super) fn ground_rules(&mut self) -> Vec<Rule> {
        let mut rules = Vec::new();
        for schema in 0..self.schemas.len() {
            let (stage, written, types) = (
                self.schemas[schema].stage,
                self.schemas[schema].written,
                self.schemas[schema].types.clone(),
            );
            // A parameter with an unknown type was reported.
            if types.len() != written.parameters.len() {
                continue;
            }

            self.at = written.name.span.clone();
            for arguments in self.combinations(&types) {
                let bindings = Bindings::constants(&written.parameters, &arguments);
                let mut condition = written.condition.map_or_else(
                    || Code::new(vec![Op::Constant(true)]),
                    |c| self.condition(c, &bindings),
                );
                let mut changes = self.statements(&written.statements, &bindings, false);
                let mut limit = None;
                if let Some(&counter) = self.schemas[schema].counters.get(&arguments) {
                    limit = Some((counter, self.variables[counter].max));
                    changes.push(Change::Update {
                        variable: counter,
                        arithmetic: Arithmetic::Add,
                        amount: Code::new(vec![Op::AddConstant(1)]),
                        span: written.name.span.clone(),
                    });
                }

                // The shared counter is read by every instance, so it is a condition of each, not a `limit` of its own.
                if let Some(total) = self.schemas[schema].total {
                    let most = self.variables[total].max;
                    put_first(
                        &mut condition,
                        [Op::TestVariable(total as u32, Operator::Less, most)],
                    );
                    changes.push(Change::Update {
                        variable: total,
                        arithmetic: Arithmetic::Add,
                        amount: Code::new(vec![Op::AddConstant(1)]),
                        span: written.name.span.clone(),
                    });
                }

                let name = self.instance_name(&written.name.text, &arguments, "[]");
                if let Some(&decided) = self.schemas[schema].decided.get(&arguments) {
                    let decide = Change::Set {
                        variable: decided,
                        value: Code::new(vec![Op::AddConstant(1)]),
                        span: written.name.span.clone(),
                    };
                    // The test comes first, so that a decided one never fails in its condition.
                    put_first(
                        &mut condition,
                        [Op::TestVariable(decided as u32, Operator::Equal, 0)],
                    );
                    changes.push(decide.clone());

                    // Declining has the same condition and only marks the rule as decided.
                    let declined = Rule {
                        name: format!("{name}, declined"),
                        schema,
                        stage,
                        condition: condition.clone(),
                        limit: None,
                        changes: vec![decide],
                        declines: true,
                    };
                    let list = if written.fallback {
                        &mut self.stages[stage].fallback
                    } else {
                        &mut self.stages[stage].rules
                    };
                    list.push(rules.len());
                    rules.push(declined);
                }

                let index = rules.len();
                if written.fallback {
                    self.stages[stage].fallback.push(index);
                } else {
                    self.stages[stage].rules.push(index);
                }

                self.schemas[schema].instances.insert(arguments, index);
                rules.push(Rule {
                    name,
                    schema,
                    stage,
                    condition,
                    limit,
                    changes,
                    declines: false,
                });
            }
        }

        rules
    }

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

    // The endings of every loaded file, and the place of each by its symbol.
    pub(super) fn endings(&mut self, loaded: &'a Loaded) -> Vec<Ending> {
        let items: Vec<(usize, &'a Item)> = loaded
            .items()
            .filter_map(|item| {
                if let ItemKind::Ending(name, ..) = &item.kind {
                    self.names.declared(name).map(|symbol| (symbol, item))
                } else {
                    None
                }
            })
            .collect();
        let fallbacks: Vec<&Name> = items
            .iter()
            .filter_map(|(_, item)| {
                if let ItemKind::Ending(name, .., true) = &item.kind {
                    Some(name)
                } else {
                    None
                }
            })
            .collect();
        for name in fallbacks.iter().skip(1) {
            let error = Diagnostic::error(
                "a story has one fallback ending",
                name.span.clone(),
                "another one",
            );
            self.errors.push(error.note(format!(
                "`{}` is the fallback ending already",
                fallbacks[0].text
            )));
        }

        let mut out = Vec::new();
        for (symbol, item) in items {
            if let Some(ending) = self.ending(symbol, item) {
                self.ending_index.insert(symbol, out.len());
                out.push(ending);
            }
        }

        out
    }

    pub(super) fn ending(&mut self, symbol: usize, item: &'a Item) -> Option<Ending> {
        let ItemKind::Ending(name, expression, block, fallback) = &item.kind else {
            return None;
        };

        self.at = name.span.clone();
        let (tree, nothing) = (self.tree, Bindings::default());
        let condition = expression.map_or_else(
            || Code::new(vec![Op::Constant(true)]),
            |e| self.condition(e, &nothing),
        );
        let parts = match expression.map(|e| &tree.expressions[e].kind) {
            Some(ExpressionKind::And(parts)) => parts
                .iter()
                .map(|&part| {
                    (
                        tree.expressions[part].span.clone(),
                        self.condition(part, &nothing),
                    )
                })
                .collect(),
            _ => Vec::new(),
        };
        let report = self.statements(block, &nothing, true);
        Some(Ending {
            name: self.names.label(symbol),
            span: name.span.clone(),
            condition,
            parts,
            fallback: *fallback,
            report,
        })
    }
}
