use super::*;

impl<'a> Grounder<'a> {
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
}
