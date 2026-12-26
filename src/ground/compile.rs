use super::*;

impl<'a> Grounder<'a> {
    // A value that has to be known before the search, such as the bound of a range.
    pub(super) fn constant(&mut self, expression: usize, wanted: ValueKind) -> Option<i64> {
        let uses: Vec<usize> = self
            .index
            .within(self.span(expression))
            .iter()
            .map(|o| o.symbol)
            .filter(|symbol| self.definitions.contains_key(symbol))
            .collect();
        self.compile_definitions(uses);
        let before = self.errors.len();
        self.fixed = Some(self.span(expression).clone());
        let code = self.typed(expression, wanted, &Bindings::default());
        self.fixed = None;
        if self.errors.len() > before || self.too_large.is_some() {
            return None;
        }

        match code?.value(&[]) {
            Ok(value) if wanted != ValueKind::Int || INT.contains(&value) => return Some(value),
            Ok(value) => {
                let span = self.tree.expressions[expression].span.clone();
                self.errors.push(
                    Diagnostic::error(
                        "number does not fit in an `int`",
                        span,
                        format!("this is {value}"),
                    )
                    .note(INT_NOTE),
                );
            }
            Err(fault) => self.errors.push(fault.diagnostic(None)),
        }

        None
    }

    pub(super) fn span(&self, expression: usize) -> &'a Span {
        &self.tree.expressions[expression].span
    }

    // Grounds one expression, written there. After a mistake the steps mean nothing, but going on finds the mistakes in the rest too.
    pub(super) fn code(&mut self, whole: &Span, first: Vec<Task<'a>>) -> Code {
        self.code_from(whole, first, 0)
    }

    // The same with the kept values that are given taking the first places.
    // Every code works in its own kept values, so one compiled inside another gives the places it took back.
    pub(super) fn code_from(&mut self, whole: &Span, first: Vec<Task<'a>>, given: u32) -> Code {
        let opened = self.open_scope();
        let kept = std::mem::replace(&mut self.kept, given);
        let code = self.code_once(whole, first);
        self.kept = kept;
        if opened {
            self.close_scope();
        }

        code
    }

    pub(super) fn code_once(&mut self, whole: &Span, first: Vec<Task<'a>>) -> Code {
        // Only the variables added since are looked at; the steps that held it last are done with it, so it is not copied either.
        if self.binary.len() != self.variables.len() {
            let known = self.binary.len().min(self.variables.len());
            let binary = Rc::make_mut(&mut self.binary);
            binary.truncate(known);
            binary.extend(
                self.variables[known..]
                    .iter()
                    .map(|v| v.min >= 0 && v.max <= 1),
            );
        }

        let mut out = Steps {
            binary: self.binary.clone(),
            ..Steps::default()
        };
        // The skips that wait for each landing place.
        let mut skips: Vec<Vec<usize>> = Vec::new();
        // The steps and skips below the condition of each claim being compiled.
        let mut below: Vec<(Steps, Vec<Vec<usize>>)> = Vec::new();
        let mut inside = first;
        let mut left: Vec<Task> = Vec::new();
        loop {
            left.extend(inside.drain(..).rev());
            let Some(task) = left.pop() else {
                break;
            };

            if !self.grow(STEP) {
                break;
            }

            match task {
                Task::Condition(expression, bindings, operand) => {
                    self.condition_tasks(expression, bindings, operand, &mut skips, &mut inside)
                }
                Task::Number(expression, bindings, times) => {
                    self.number_tasks(expression, bindings, times, &mut inside)
                }
                Task::Value(expression, bindings, times) => match self.name_of(expression) {
                    Some(reference) => {
                        if let Some(found) = self.find(reference, &bindings) {
                            self.found_tasks(found, times, &mut inside);
                        }
                    }
                    None => self.number_tasks(expression, bindings, times, &mut inside),
                },
                Task::Emit(op) => out.emit(op),
                Task::Begin => out.begin(),
                Task::Join(times) => out.join(times),
                Task::Store(place, span) => out.store(place, span, &|steps, links| {
                    self.largest(steps, links).is_some()
                }),
                Task::Combine(arithmetic, span, certain) => {
                    let mistake = out.combine(arithmetic, span, &|steps, links| {
                        self.largest(steps, links).is_some()
                    });
                    self.certain(mistake, span, certain);
                }
                Task::Clamp(bounded, span, certain) => {
                    self.certain(out.clamp(bounded, span), span, certain)
                }
                Task::Open => out.starts.push(out.steps.len()),
                Task::Close(operator) => out.close(operator),
                Task::SkipIf(when, landing) => {
                    skips[landing].push(out.steps.len());
                    out.steps.push(Op::SkipIf(when, 0));
                }
                Task::Skip(landing) => {
                    for when in [true, false] {
                        skips[landing].push(out.steps.len());
                        out.steps.push(Op::SkipIf(when, 0));
                    }
                }
                Task::Land(landing) => {
                    for skip in std::mem::take(&mut skips[landing]) {
                        if let Op::SkipIf(when, _) = out.steps[skip] {
                            out.steps[skip] = Op::SkipIf(when, out.steps.len() as u32);
                        }
                    }
                }
                Task::Body(Definition::Const(declaration), bindings, kind) => {
                    self.expect(declaration.body, kind, &bindings);
                    inside.push(written(declaration.body, kind, bindings));
                }
                Task::Body(Definition::Function(declaration), bindings, kind) => {
                    let end = landing(&mut skips);
                    inside.extend([
                        Task::Block(&declaration.statements, bindings, kind, end, true),
                        Task::Land(end),
                    ]);
                }
                Task::Block(statements, bindings, kind, end, last) => self.block_tasks(
                    statements,
                    bindings,
                    (kind, end, last),
                    &mut skips,
                    &mut inside,
                ),
                Task::Attempt => out.attempt(),
                // A small function is written in: its steps are copied, with its values moved to the places of this call.
                // Its own small functions are written in it already, so what is copied stays small.
                Task::Call(code, first, _) if code.steps.len() <= INLINE_STEPS => {
                    let slots = code.steps.iter().map(|op| match *op {
                        Op::Load(_, place) | Op::Store(place) => place + 1,
                        Op::Call(_, from, count) => from + count,
                        _ => 0,
                    });
                    self.kept = self.kept.max(first + slots.max().unwrap_or(0));
                    // A function starts with the answer true, and gives it back if it decides none; what decides one right away leaves this out later.
                    out.steps.push(Op::Constant(true));

                    let offset = out.steps.len();
                    out.places.extend(
                        code.places
                            .iter()
                            .flat_map(|places| &places.steps)
                            .map(|(at, span)| (offset + at, span.clone())),
                    );
                    let returns = self
                        .function_bounds
                        .get(&(Arc::as_ptr(&code) as usize))
                        .copied()
                        .flatten()
                        .is_none()
                        .then(|| code.places.as_ref().map(|places| places.whole.clone()));
                    for &op in &code.steps {
                        let op = match op {
                            Op::Load(times, place) => Op::Load(times, place + first),
                            Op::Store(place) => Op::Store(place + first),
                            Op::SkipIf(when, to) => Op::SkipIf(when, to + offset as u32),
                            Op::Call(function, from, count) => Op::Call(
                                out.call(&code.calls[function as usize]),
                                from + first,
                                count,
                            ),
                            Op::Table(table) => Op::Table(out.table(&code.tables[table as usize])),
                            op => op,
                        };
                        out.steps.push(op);
                    }

                    // What it gives has to fit in 64 bits where it leaves it, as a call checks: kept for a moment and read back.
                    if let Some(whole) = returns {
                        let place = self.kept;
                        self.kept += 1;
                        out.places
                            .extend(whole.map(|whole| (out.steps.len(), whole)));
                        out.steps.extend([Op::Store(place), Op::Load(1, place)]);
                    }
                }
                Task::Release(first) => self.kept = first,
                Task::Call(code, first, count) => {
                    let function = out.call(&code);
                    out.steps.push(Op::Call(function, first, count));
                }
                Task::Table(table) => {
                    let place = out.table(&table);
                    out.steps.push(Op::Table(place));
                }
                Task::ClaimRead(place, span) => {
                    out.places.push((out.steps.len(), span.clone()));
                    out.steps.push(Op::Claim(place));
                }
                Task::ClaimOpen => {
                    let fresh = Steps {
                        binary: self.binary.clone(),
                        ..Steps::default()
                    };
                    below.push((
                        std::mem::replace(&mut out, fresh),
                        std::mem::take(&mut skips),
                    ));
                }
                Task::ClaimClose(shape, span) => {
                    let Some((outer, outer_skips)) = below.pop() else {
                        continue;
                    };

                    let code = self.finish(std::mem::replace(&mut out, outer), span);
                    skips = outer_skips;
                    let condition = self.nested.place(code);
                    let claim = match shape {
                        Shape::Invariably => Claim::Invariably(condition),
                        Shape::Possibly => Claim::Possibly(condition),
                        Shape::Inevitably => Claim::Inevitably(condition),
                        Shape::FiresThen(fired) => Claim::FiresThen(fired, condition),
                    };
                    // Reading it can fail where its condition failed, and that is reported where the claim is written.
                    let place = self.variables.len() + self.claims.place(claim);
                    out.places.push((out.steps.len(), span.clone()));
                    out.steps.push(Op::Claim(place as u32));
                }
                Task::Leave(symbol, is_bool, arguments) => {
                    let reads = |code: &Arc<Code>| {
                        self.function_reads
                            .get(&(Arc::as_ptr(code) as usize))
                            .copied()
                            .unwrap_or(true)
                    };
                    if let Some(value) = out.settle(is_bool, &reads)
                        && let Some(arguments) = arguments
                    {
                        self.constant_values.insert((symbol, arguments), value);
                    }
                }
            }
        }

        self.finish(out, whole)
    }

    // The code of finished steps, with where it is written if working it out can fail.
    pub(super) fn finish(&self, out: Steps, whole: &Span) -> Code {
        let Steps {
            steps,
            places,
            calls,
            tables,
            ..
        } = out;
        let reads = |code: &Arc<Code>| {
            self.function_reads
                .get(&(Arc::as_ptr(code) as usize))
                .copied()
                .unwrap_or(true)
        };
        let (mut more_calls, mut more_tables) = (calls.clone(), tables.clone());
        let written = Code {
            steps,
            places: Some(Box::new(Places {
                whole: whole.clone(),
                steps: places,
            })),
            calls,
            tables,
        };
        let cost = |code: &Arc<Code>| {
            self.function_costs
                .get(&(Arc::as_ptr(code) as usize))
                .copied()
                .unwrap_or(usize::MAX)
        };
        let fits = |code: &Arc<Code>| {
            self.function_bounds
                .get(&(Arc::as_ptr(code) as usize))
                .copied()
                .flatten()
                .is_some()
        };
        let (mut steps, places, mut calls, mut tables) = match propagate(
            &written,
            &mut more_calls,
            &mut more_tables,
            &Functions {
                reads: &reads,
                cost: &cost,
                fits: &fits,
            },
        ) {
            Some((steps, places)) => (steps, places, more_calls, more_tables),
            None => {
                let mut written = written;
                let places = written
                    .places
                    .take()
                    .map(|places| places.steps)
                    .unwrap_or_default();
                (
                    std::mem::take(&mut written.steps),
                    places,
                    std::mem::take(&mut written.calls),
                    std::mem::take(&mut written.tables),
                )
            }
        };
        steps.shrink_to_fit();
        prune(&mut steps, &mut calls, &mut tables);
        let fails = self
            .largest(
                &steps,
                Links {
                    calls: &calls,
                    tables: &tables,
                },
            )
            .is_none();
        Code {
            steps,
            places: fails.then(|| {
                Box::new(Places {
                    whole: whole.clone(),
                    steps: places,
                })
            }),
            calls,
            tables,
        }
    }

    // Reports a mistake with constants, unless it depends on an argument: then the play may never get there.
    pub(super) fn certain(&mut self, reason: Option<Reason>, span: &Span, certain: bool) {
        if let (Some(reason), true) = (reason, certain) {
            self.errors.push(
                crate::model::Fault {
                    reason,
                    span: span.clone(),
                }
                .diagnostic(None),
            );
        }
    }

    // The largest absolute value the steps can end with, or None if working them out can fail.
    pub(super) fn largest(&self, steps: &[Op], links: Links) -> Option<u128> {
        let bound = |variable: u32| match self.variables.get(variable as usize) {
            Some(Variable { min, max, .. }) => {
                u128::from(min.unsigned_abs().max(max.unsigned_abs()))
            }
            None => (variable as usize)
                .checked_sub(self.variables.len())
                .and_then(|place| self.locals.get(place))
                .copied()
                .unwrap_or(0),
        };
        let size = |n: i64| u128::from(n.unsigned_abs());
        let (mut number, mut saved): (u128, Vec<u128>) = (0, Vec::new());
        // What a skip can bring to the step it goes to.
        let mut landing: HashMap<usize, u128> = HashMap::new();
        // By place: the places of a part of the steps can be far apart, so no row up to the highest one is made.
        let mut kept: HashMap<u32, u128> = HashMap::new();
        for (at, op) in steps.iter().enumerate() {
            number = number.max(landing.remove(&at).unwrap_or(0));
            match op {
                Op::Store(place) => {
                    let largest = kept.entry(*place).or_default();
                    *largest = (*largest).max(std::mem::take(&mut number));
                }
                Op::Load(times, place) => {
                    let value = kept.get(place).copied().unwrap_or_else(|| {
                        self.parameter_bounds
                            .get(*place as usize)
                            .copied()
                            .unwrap_or(0)
                    });
                    number = number.saturating_add(size(*times).saturating_mul(value));
                }
                Op::Add(times, variable) => {
                    number = number.saturating_add(size(*times).saturating_mul(bound(*variable)))
                }
                Op::AddConstant(n) => number = number.saturating_add(size(*n)),
                Op::Test(..) => number = 0,
                Op::Save => saved.push(std::mem::take(&mut number)),
                Op::Count(times) => number = saved.pop()?.saturating_add(size(*times)),
                Op::Join(times) => {
                    number = saved
                        .pop()?
                        .saturating_add(size(*times).saturating_mul(number))
                }
                Op::Combine(arithmetic) => {
                    let first = saved.pop()?;
                    number = match arithmetic {
                        Arithmetic::Add | Arithmetic::Subtract => first.saturating_add(number),
                        Arithmetic::Multiply => first.saturating_mul(number),
                        Arithmetic::Divide
                        | Arithmetic::Remainder
                        | Arithmetic::DivideUp
                        | Arithmetic::DivideDown
                        | Arithmetic::DivideNearest => match steps[..at] {
                            [.., Op::Save, Op::AddConstant(n)] if n != 0 => first,
                            _ => return None,
                        },
                        Arithmetic::Min | Arithmetic::Max => first.max(number),
                        Arithmetic::Abs => first,
                    };
                }
                Op::Clamp(_) => match steps[..at] {
                    [
                        ..,
                        Op::Save,
                        Op::AddConstant(low),
                        Op::Save,
                        Op::AddConstant(high),
                    ] if low <= high => {
                        saved.truncate(saved.len().saturating_sub(2));
                        number = size(low).max(size(high));
                    }
                    _ => return None,
                },
                Op::SkipIf(when, to) => {
                    let brought = landing.entry(*to as usize).or_default();
                    *brought = number.max(*brought);
                    // The step after both skips is only reached by another skip.
                    if at > 0 && steps[at - 1] == Op::SkipIf(!when, *to) {
                        number = 0;
                    }
                }
                // Reading a claim fails where its condition failed.
                Op::Claim(_) => return None,
                // A function gives at most what it was found to give when it was compiled; one that can fail makes this fail.
                Op::Call(function, ..) => {
                    let callee = links.calls.get(*function as usize)?;
                    number = number.saturating_add(
                        self.function_bounds
                            .get(&(Arc::as_ptr(callee) as usize))
                            .copied()
                            .flatten()?,
                    );
                }
                // Every variable of a block has the range of its declaration.
                Op::Index(first, _) => number = bound(*first),
                Op::Table(table) => {
                    let largest = |table: &Arc<[i64]>| {
                        self.slice_bounds
                            .get(&(Arc::as_ptr(table).cast::<i64>() as usize))
                            .copied()
                    };
                    number = links.tables.get(*table as usize).map_or(0, |table| {
                        largest(table)
                            .unwrap_or_else(|| table.iter().map(|&n| size(n)).max().unwrap_or(0))
                    });
                }
                Op::TestVariable(..) | Op::Stage(..) | Op::Constant(_) | Op::Flip => {}
            }

            if number > i64::MAX as u128 {
                return None;
            }
        }

        Some(landing.into_values().fold(number, u128::max))
    }

    // What `find` found, as a condition when it is a bool, otherwise added to the running number.
    pub(super) fn found_tasks(&mut self, found: Found<'a>, times: i64, tasks: &mut Vec<Task<'a>>) {
        let unknown = |kind: ValueKind| {
            Task::Emit(if kind == ValueKind::Bool {
                Op::TestVariable(UNKNOWN, Operator::Equal, 1)
            } else {
                Op::Add(1, UNKNOWN)
            })
        };
        match found {
            Found::Bool(on) => tasks.push(Task::Emit(Op::Constant(on))),
            Found::Value(value, ValueKind::Bool) => {
                tasks.push(Task::Emit(Op::Constant(value == 1)))
            }
            Found::Value(value, _) => match times.checked_mul(value) {
                Some(value) => tasks.push(Task::Emit(Op::AddConstant(value))),
                None => tasks.extend([
                    Task::Begin,
                    Task::Emit(Op::AddConstant(value)),
                    Task::Join(times),
                ]),
            },
            Found::Constant(_, position) => {
                tasks.push(Task::Emit(Op::AddConstant(times * position as i64)))
            }
            Found::Variable(variable, ValueKind::Bool) => tasks.push(Task::Emit(Op::TestVariable(
                variable as u32,
                Operator::Equal,
                1,
            ))),
            Found::Variable(variable, _) => tasks.push(Task::Emit(Op::Add(times, variable as u32))),
            Found::Written(value, ValueKind::Bool, bindings) => {
                tasks.push(Task::Condition(value, bindings, false))
            }
            Found::Written(value, ValueKind::Int, bindings) => {
                tasks.push(Task::Number(value, bindings, times))
            }
            Found::Written(value, _, bindings) => tasks.push(Task::Value(value, bindings, times)),
            // A bool kept as 0 or 1 is read into the answer, and the running number is left as it was.
            Found::Kept(place, ValueKind::Bool) => tasks.extend(
                [
                    Op::Save,
                    Op::Load(1, place),
                    Op::Test(Operator::Equal, 1),
                    Op::Count(0),
                ]
                .map(Task::Emit),
            ),
            Found::Kept(place, _) => tasks.push(Task::Emit(Op::Load(times, place))),
            // A bool is read into the answer, and the running number is left as it was.
            Found::Indexed(base, count, kind, bindings, position) => {
                let read = Task::Emit(Op::Index(base as u32, count as u32));
                let position = self.position_tasks(&position, &bindings);
                read_tasks(kind, position, read, times, tasks);
            }
            Found::Tabled(symbol, kind, bindings, position) => {
                let Some((table, position)) = self.table_slice(symbol, &position) else {
                    return tasks.push(unknown(kind));
                };

                let position = self.position_tasks(&position, &bindings);
                read_tasks(kind, position, Task::Table(table), times, tasks);
            }
            Found::Call(symbol, arguments, bindings, kind) => {
                self.call_tasks(symbol, arguments, &bindings, kind, times, tasks)
            }
            // While consts are checked on their own, the ones they use are not written in.
            Found::Definition(.., kind) if self.checking => tasks.push(unknown(kind)),
            // A const is worked out once, the first time it is read, and its value is remembered.
            Found::Definition(symbol, definition, bindings, kind) => {
                let known = self.constant_values.get(&(symbol, Vec::new())).copied();
                let leave = Task::Leave(symbol, kind == ValueKind::Bool, Some(Vec::new()));
                match (kind == ValueKind::Bool, known) {
                    (true, Some(value)) => tasks.push(Task::Emit(Op::Constant(value == 1))),
                    (true, None) => {
                        tasks.extend([Task::Open, Task::Body(definition, bindings, kind), leave])
                    }
                    (false, Some(value)) => tasks.extend([
                        Task::Begin,
                        Task::Emit(Op::AddConstant(value)),
                        Task::Join(times),
                    ]),
                    (false, None) => tasks.extend([
                        Task::Begin,
                        Task::Body(definition, bindings, kind),
                        leave,
                        Task::Join(times),
                    ]),
                }
            }
        }
    }

    // A call: every argument is worked out once, at the call, as in C#, and kept in a place of its own; the function gets them in that order.
    // One whose arguments are all known and that reads nothing of the state is worked out now, and its value stands there.
    pub(super) fn call_tasks(
        &mut self,
        symbol: usize,
        arguments: &'a [usize],
        bindings: &Bindings<'a>,
        kind: ValueKind,
        times: i64,
        tasks: &mut Vec<Task<'a>>,
    ) {
        let unknown = Task::Emit(if kind == ValueKind::Bool {
            Op::TestVariable(UNKNOWN, Operator::Equal, 1)
        } else {
            Op::Add(1, UNKNOWN)
        });
        let reads = self.functions.get(&symbol).map(|compiled| compiled.reads);
        if let Some(fixed) = self.fixed.clone()
            && (reads == Some(true) || reads.is_none() && self.names_a_variable(symbol))
        {
            let wanted = if kind == ValueKind::Bool {
                "bool"
            } else {
                "number"
            };
            self.errors.push(Diagnostic::error(
                format!("expected a constant {wanted}"),
                fixed,
                "calls a function that reads the state",
            ));
            return tasks.push(unknown);
        }

        // One with a mistake of its own was reported.
        let Some(Compiled { code, types, .. }) = self.functions.get(&symbol).cloned() else {
            return tasks.push(unknown);
        };

        let tree = self.tree;
        let (first, count) = (self.kept, types.len() as u32);
        self.kept += count;
        let is_bool = kind == ValueKind::Bool;
        tasks.push(if is_bool { Task::Open } else { Task::Begin });
        for (place, (&argument, &kind)) in (first..).zip(arguments.iter().zip(&types)) {
            tasks.push(Task::Begin);
            tasks.extend(kept_tasks(argument, kind, bindings));
            tasks.extend([
                Task::Store(place, &tree.expressions[argument].span),
                Task::Join(0),
            ]);
        }

        // What a condition gives is its answer; the running number is put back as it was.
        if is_bool {
            tasks.extend([
                Task::Emit(Op::Save),
                Task::Call(code, first, count),
                Task::Emit(Op::Count(0)),
                Task::Leave(symbol, true, None),
            ]);
        } else {
            tasks.extend([
                Task::Call(code, first, count),
                Task::Leave(symbol, false, None),
                Task::Join(times),
            ]);
        }

        // Once the function has its values, their places are free for what comes after.
        tasks.push(Task::Release(first));
    }

    // Whether a function names a variable, itself or in a const or a function it uses.
    pub(super) fn names_a_variable(&self, symbol: usize) -> bool {
        let mut seen = HashSet::from([symbol]);
        let mut left = vec![symbol];
        while let Some(symbol) = left.pop() {
            let Some(definition) = self.definitions.get(&symbol) else {
                continue;
            };

            for occurrence in self.index.within(definition.body()) {
                if matches!(
                    self.names.symbols[occurrence.symbol].kind,
                    SymbolKind::Bool | SymbolKind::Variable
                ) {
                    return true;
                }

                if seen.insert(occurrence.symbol) {
                    left.push(occurrence.symbol);
                }
            }
        }

        false
    }

    // Compiles the functions these consts and functions use and then them, each after the ones it uses, from a list and not by calls.
    // Each is compiled once; while variables are declared, one that names a variable not declared yet waits.
    pub(super) fn compile_definitions(&mut self, roots: Vec<usize>) {
        let mut left: Vec<(usize, bool)> = roots
            .into_iter()
            .rev()
            .map(|symbol| (symbol, false))
            .collect();
        while let Some((symbol, used_first)) = left.pop() {
            let Some(definition) = self.definitions.get(&symbol).copied() else {
                continue;
            };

            if !used_first {
                if self.visited.insert(symbol) {
                    left.push((symbol, true));
                    let uses =
                        self.index.within(definition.body()).iter().filter(|o| {
                            o.symbol != symbol && self.definitions.contains_key(&o.symbol)
                        });
                    left.extend(uses.map(|o| (o.symbol, false)).collect::<Vec<_>>());
                }

                continue;
            }

            let Definition::Function(declaration) = definition else {
                if let Definition::Const(declaration) = definition
                    && !declaration.indices.is_empty()
                {
                    self.work_out_entries(symbol, declaration);
                }

                continue;
            };

            let waits = self.declaring
                && self.index.within(definition.body()).iter().any(|o| {
                    match self.names.symbols[o.symbol].kind {
                        SymbolKind::Bool | SymbolKind::Variable => {
                            !self.declarations.contains_key(&o.symbol)
                        }
                        SymbolKind::Function => !self.functions.contains_key(&o.symbol),
                        _ => false,
                    }
                });
            if waits {
                self.visited.remove(&symbol);
                continue;
            }

            self.compile_function(symbol, declaration);
        }
    }

    // Compiles a function on its own: its parameters are the first kept values, in order.
    pub(super) fn compile_function(&mut self, symbol: usize, declaration: &'a FunctionDeclaration) {
        let (Some(types), Some(kind)) = (
            self.parameter_types(&declaration.parameters),
            self.result_kind(&declaration.type_name),
        ) else {
            return;
        };

        let at = std::mem::replace(&mut self.at, declaration.name.span.clone());
        let bounds: Vec<Bound> = (0..)
            .zip(&types)
            .map(|(place, &kind)| Bound::Parameter(place, kind))
            .collect();
        let bindings = Bindings::new(&declaration.parameters, bounds);
        // A parameter can be any value of its type, so what the function works out is bounded by that.
        self.parameter_bounds = types
            .iter()
            .map(|&kind| match kind {
                ValueKind::Bool => 1,
                ValueKind::Enum(enumeration) => self.enumerations[enumeration]
                    .constants
                    .len()
                    .saturating_sub(1) as u128,
                ValueKind::Int | ValueKind::Stage => 1 << 63,
            })
            .collect();
        let code = self.code_from(
            &declaration.block,
            vec![Task::Body(
                Definition::Function(declaration),
                bindings,
                kind,
            )],
            types.len() as u32,
        );
        let bound = self.largest(&code.steps, code.links());
        self.parameter_bounds.clear();
        self.at = at;
        let reads = code.steps.iter().any(|op| {
            matches!(
                op,
                Op::Add(..) | Op::TestVariable(..) | Op::Claim(_) | Op::Stage(..) | Op::Index(..)
            )
        }) || code.calls.iter().any(|callee| {
            self.function_reads
                .get(&(Arc::as_ptr(callee) as usize))
                .copied()
                .unwrap_or(true)
        });
        let code = Arc::new(code);
        self.function_reads
            .insert(Arc::as_ptr(&code) as usize, reads);
        self.function_bounds
            .insert(Arc::as_ptr(&code) as usize, bound);
        // Each function it calls is worked out once in a run, so it counts once.
        let mut callees: Vec<usize> = code
            .calls
            .iter()
            .map(|callee| Arc::as_ptr(callee) as usize)
            .collect();
        callees.sort_unstable();
        callees.dedup();
        let cost = callees.iter().fold(code.steps.len(), |cost, callee| {
            cost.saturating_add(
                self.function_costs
                    .get(callee)
                    .copied()
                    .unwrap_or(usize::MAX),
            )
        });
        self.function_costs
            .insert(Arc::as_ptr(&code) as usize, cost);
        self.functions
            .insert(symbol, Compiled { code, types, reads });
    }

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
