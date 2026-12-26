use super::*;

impl<'a> Grounder<'a> {
    // Asks for room before it is used; false when the story is too large.
    pub(super) fn grow(&mut self, bytes: usize) -> bool {
        self.bytes = self.bytes.saturating_add(bytes);
        if self.stop.load(Ordering::Relaxed) {
            self.room = 0;
        }

        if self.bytes > self.room && self.too_large.is_none() {
            let label = format!("would take more than {} MB", self.room >> 20);
            let error = Diagnostic::error("the story is too large", self.at.clone(), label);
            self.too_large = Some(error.note("every parameter, index and fold multiplies the instances; use fewer, or smaller enums"));
        }

        self.too_large.is_none()
    }

    // What a lookup found; a mistake in it is reported.
    pub(super) fn known<T>(&mut self, found: Result<T, Diagnostic>) -> Option<T> {
        found.map_err(|error| self.errors.push(error)).ok()
    }

    pub(super) fn declare_enum(&mut self, name: &Name, constants: &[Name]) {
        let Some(symbol) = self.names.declared(name) else {
            return;
        };

        let enumeration = self.enumerations.len();
        let mut members = Vec::new();
        for constant in constants {
            if let Some(symbol) = self.names.declared(constant) {
                self.constant_index.insert(symbol, self.constants.len());
            }

            // A duplicate still belongs to its enum, so that no enum is ever empty.
            members.push(self.constants.len());
            self.constants.push(Constant {
                name: constant.text.clone(),
                enumeration,
                position: members.len() - 1,
            });
        }

        self.enumeration_index.insert(symbol, enumeration);
        self.enumerations.push(Enumeration {
            name: name.text.clone(),
            constants: members,
        });
    }

    // Reports each const or function that needs its own value, and forgets it, so that nothing goes around in a circle.
    pub(super) fn drop_circles(&mut self, loaded: &'a Loaded, index: &Index) {
        let uses = |definition: Definition<'a>| {
            index
                .within(definition.body())
                .iter()
                .filter(|o| self.definitions.contains_key(&o.symbol))
        };
        // Whether each one met so far is still on the way from the first one.
        let mut open: HashMap<usize, bool> = HashMap::new();
        let mut circles = Vec::new();
        for item in loaded.items() {
            let Some(definition) = Definition::of(&item.kind) else {
                continue;
            };

            let Some(first) = self
                .names
                .declared(definition.name())
                .filter(|first| !open.contains_key(first))
            else {
                continue;
            };

            open.insert(first, true);
            let mut way = vec![(first, uses(definition))];
            while let Some((symbol, left)) = way.last_mut() {
                let Some(next) = left.next() else {
                    open.insert(*symbol, false);
                    way.pop();
                    continue;
                };

                match open.get(&next.symbol) {
                    Some(true) => circles.push((next.symbol, next.span.clone())),
                    Some(false) => {}
                    None => {
                        open.insert(next.symbol, true);
                        way.push((next.symbol, uses(self.definitions[&next.symbol])));
                    }
                }
            }
        }

        for (symbol, span) in circles {
            if let Some(definition) = self.definitions.remove(&symbol) {
                let what = if let Definition::Const(_) = definition {
                    "const"
                } else {
                    "function"
                };
                self.errors.push(Diagnostic::error(
                    format!("{what} `{}` refers to itself", definition.name().text),
                    span,
                    "recursive use",
                ));
            }
        }
    }

    pub(super) fn declare_variable(&mut self, declaration: &'a VariableDeclaration) {
        let name = &declaration.name;
        self.at = name.span.clone();
        let Some(symbol) = self.names.declared(name) else {
            return;
        };

        let indices: Vec<usize> = declaration
            .indices
            .iter()
            .filter_map(|t| self.enumeration_of(t))
            .collect();
        // A wrong range or start value is reported, but the variable is still declared so its uses are not reported as unknown.
        let (kind, min, max, clamp) = match &declaration.kind {
            VariableKind::Bool => (ValueKind::Bool, 0, 1, false),
            VariableKind::Int { min, max, clamp } => {
                let bounds = [min, max].map(|&bound| self.constant(bound, ValueKind::Int));
                if let [Some(min), Some(max)] = bounds
                    && min > max
                {
                    self.errors.push(Diagnostic::error(
                        format!("range of `{}` is empty", name.text),
                        name.span.clone(),
                        "min is above max",
                    ));
                }

                (
                    ValueKind::Int,
                    bounds[0].unwrap_or(INT.start().to_owned()),
                    bounds[1].unwrap_or(INT.end().to_owned()),
                    *clamp,
                )
            }
            VariableKind::Enum(type_name) => {
                let Some(enumeration) = self.enumeration_of(type_name) else {
                    return;
                };

                (
                    ValueKind::Enum(enumeration),
                    0,
                    self.enumerations[enumeration].constants.len() as i64 - 1,
                    false,
                )
            }
        };

        let start = |g: &mut Self, value: usize| {
            let initial = g.constant(value, kind).unwrap_or(min);
            if (initial < min || initial > max) && min <= max {
                let span = g.tree.expressions[value].span.clone();
                g.errors.push(Diagnostic::error(
                    format!("start value of `{}` is outside [{min}, {max}]", name.text),
                    span,
                    "out of range",
                ));
            }

            initial
        };
        let initial = if declaration.entries.is_empty() {
            start(self, declaration.initial)
        } else {
            min
        };
        // An index of an unknown enum was reported, and its entries mean nothing.
        let written = if indices.len() == declaration.indices.len() {
            self.entries(&declaration.entries, &indices, name)
        } else {
            HashMap::new()
        };
        let own: HashMap<Vec<usize>, i64> = written
            .into_iter()
            .map(|(constants, value)| (constants, start(self, value)))
            .collect();
        self.declarations.insert(
            symbol,
            Declaration {
                base: self.variables.len(),
                indices: indices.clone(),
                kind,
            },
        );
        let label = self.names.label(symbol);
        for arguments in self.combinations(&indices) {
            let instance = self.instance_name(&label, &arguments, "[]");
            let initial = own.get(&arguments).copied().unwrap_or(initial);
            self.variables.push(Variable {
                name: instance,
                kind,
                hidden: false,
                min,
                max,
                initial,
                clamp,
                declaration: name.span.clone(),
            });
        }
    }

    // The entries of a const with an index, by the constants they name.
    pub(super) fn declare_table(&mut self, declaration: &'a ConstDeclaration) {
        let name = &declaration.name;
        self.at = name.span.clone();
        let Some(symbol) = self.names.declared(name) else {
            return;
        };

        let indices: Vec<usize> = declaration
            .indices
            .iter()
            .filter_map(|path| self.enumeration_of(path))
            .collect();
        if indices.len() == declaration.indices.len() {
            let entries = self.entries(&declaration.entries, &indices, name);
            self.tables.insert(symbol, Table { indices, entries });
        }
    }

    // The constants each entry names, with its value; a mistake in an entry is reported and the entry left out.
    // Entries have to name every instance.
    pub(super) fn entries(
        &mut self,
        written: &[Entry],
        indices: &[usize],
        name: &Name,
    ) -> HashMap<Vec<usize>, usize> {
        let (mistakes, declared) = (self.errors.len(), name);
        let name = &declared.text;
        let mut entries = HashMap::new();
        for entry in written {
            if entry.indices.len() != indices.len() {
                let message = format!(
                    "an entry of `{name}` takes {} constant(s), got {}",
                    indices.len(),
                    entry.indices.len()
                );
                self.errors.push(Diagnostic::error(
                    message,
                    entry.span.clone(),
                    "wrong number of constants",
                ));
                continue;
            }

            let constants: Option<Vec<usize>> = entry
                .indices
                .iter()
                .zip(indices)
                .map(|(path, &enumeration)| self.constant_of(path, enumeration))
                .collect();
            if let Some(constants) = constants
                && entries.insert(constants, entry.value).is_some()
            {
                self.errors.push(Diagnostic::error(
                    format!("an entry of `{name}` is given twice"),
                    entry.span.clone(),
                    "second entry",
                ));
            }
        }

        let all = indices.iter().fold(1usize, |all, &e| {
            all.saturating_mul(self.enumerations[e].constants.len())
        });
        if !written.is_empty() && self.errors.len() == mistakes && entries.len() < all {
            let missing: Vec<Vec<usize>> = self
                .combinations(indices)
                .into_iter()
                .filter(|constants| !entries.contains_key(constants))
                .collect();
            let mut shown: Vec<String> = missing
                .iter()
                .take(MISSING_SHOWN)
                .map(|constants| format!("`{}`", self.instance_name("", constants, "[]")))
                .collect();
            if missing.len() > MISSING_SHOWN {
                shown.push(format!("{} more", missing.len() - MISSING_SHOWN));
            }

            let message = format!("`{name}` has no value for {}", shown.join(", "));
            self.errors.push(Diagnostic::error(message, declared.span.clone(), "not every constant has a value").note("`{ }` gives each constant a value; one value for all of them is written without it, as in `= 0`"));
        }

        entries
    }

    // The constant of this enum that a path names.
    pub(super) fn constant_of(&mut self, path: &Path, enumeration: usize) -> Option<usize> {
        let symbol = self.known(self.names.find(path, &[Space::Constant], "constant"))?;
        let constant = *self.constant_index.get(&symbol)?;
        if self.constants[constant].enumeration != enumeration {
            self.errors
                .push(self.not_a(&path.name.text, &path.name.span, enumeration));
            return None;
        }

        Some(constant)
    }

    pub(super) fn enumeration_of(&mut self, path: &Path) -> Option<usize> {
        let symbol = self.known(self.names.find(path, &[Space::Type], "enum"))?;
        self.enumeration_index.get(&symbol).copied()
    }

    // The type of each parameter; None in all if one of them names no enum.
    pub(super) fn parameter_types(&mut self, parameters: &[Parameter]) -> Option<Vec<ValueKind>> {
        for (i, parameter) in parameters.iter().enumerate() {
            if parameters[..i]
                .iter()
                .any(|p| p.name.text == parameter.name.text)
            {
                self.errors.push(duplicate("parameter", &parameter.name));
            }
        }

        let types: Vec<Option<ValueKind>> = parameters
            .iter()
            .map(|parameter| self.result_kind(&parameter.type_name))
            .collect();
        types.into_iter().collect()
    }

    // The same where each value makes an instance of its own, so only an enum can stand there.
    pub(super) fn enum_types(&mut self, parameters: &[Parameter]) -> Option<Vec<usize>> {
        let types = self.parameter_types(parameters)?;
        let enumerations: Vec<Option<usize>> = types
            .iter()
            .map(|kind| {
                if let ValueKind::Enum(enumeration) = kind {
                    Some(*enumeration)
                } else {
                    None
                }
            })
            .collect();
        for (parameter, _) in parameters
            .iter()
            .zip(&enumerations)
            .filter(|(_, enumeration)| enumeration.is_none())
        {
            self.errors.push(
                Diagnostic::error(
                    "only a function takes a `bool` or an `int` parameter",
                    parameter.name.span.clone(),
                    "here",
                )
                .note("name an enum: there is one instance for each of its constants"),
            );
        }

        enumerations.into_iter().collect()
    }

    pub(super) fn stage(&mut self, path: &Path) -> Option<usize> {
        let symbol = self.known(self.names.find(path, &[Space::Stage], "stage"))?;
        self.stage_index.get(&symbol).copied()
    }

    // Every combination of constants for the given enums, first enum slowest; none when that is too many.
    // Each one costs an instance and its own arguments, and they are counted out one by one, like the digits of a number.
    pub(super) fn combinations(&mut self, enumerations: &[usize]) -> Vec<Vec<usize>> {
        let sizes: Vec<usize> = enumerations
            .iter()
            .map(|&e| self.enumerations[e].constants.len())
            .collect();
        let count = sizes.iter().fold(1usize, |n, &size| n.saturating_mul(size));
        let each = INSTANCE.saturating_add(
            enumerations
                .len()
                .saturating_mul(std::mem::size_of::<usize>()),
        );
        if !self.grow(count.saturating_mul(each)) {
            return Vec::new();
        }

        let mut out = Vec::with_capacity(count);
        let mut digits = vec![0; enumerations.len()];
        for _ in 0..count {
            out.push(
                digits
                    .iter()
                    .zip(enumerations)
                    .map(|(&digit, &e)| self.enumerations[e].constants[digit])
                    .collect(),
            );
            for (digit, &size) in digits.iter_mut().zip(&sizes).rev() {
                *digit += 1;
                if *digit < size {
                    break;
                }

                *digit = 0;
            }
        }

        out
    }

    // `호감[도그미트]` for a variable, `다툼(도그미트)` for a rule, as each is written.
    pub(super) fn instance_name(&self, name: &str, arguments: &[usize], brackets: &str) -> String {
        if arguments.is_empty() {
            return name.to_string();
        }

        let arguments: Vec<&str> = arguments
            .iter()
            .map(|&c| self.constants[c].name.as_str())
            .collect();
        let (open, close) = brackets.split_at(1);
        format!("{name}{open}{}{close}", arguments.join(", "))
    }

    // "a bool", "an int" or "a `동료`".
    pub(super) fn describe(&self, kind: ValueKind) -> String {
        match kind {
            ValueKind::Bool => "a bool".to_string(),
            ValueKind::Int => "an int".to_string(),
            ValueKind::Enum(enumeration) => format!("a `{}`", self.enumerations[enumeration].name),
            ValueKind::Stage => "a stage".to_string(),
        }
    }

    pub(super) fn not_a(&self, name: &str, span: &Span, enumeration: usize) -> Diagnostic {
        Diagnostic::error(
            format!(
                "`{name}` is not a `{}`",
                self.enumerations[enumeration].name
            ),
            span.clone(),
            "wrong type",
        )
    }

    // The name an expression is made of, if it is nothing else.
    pub(super) fn name_of(&self, expression: usize) -> Option<&'a Reference> {
        let tree = self.tree;
        if let ExpressionKind::Name(reference) = &tree.expressions[expression].kind {
            Some(reference)
        } else {
            None
        }
    }

    pub(super) fn count_arguments(&mut self, reference: &Reference, wanted: usize) -> bool {
        let got = reference.arguments.len();
        if got != wanted {
            self.errors.push(Diagnostic::error(
                format!(
                    "`{}` takes {wanted} argument(s), got {got}",
                    reference.path.name.text
                ),
                reference.span.clone(),
                "wrong number of arguments",
            ));
        }

        got == wanted
    }

    // What the arguments stand for, checked against the expected enums.
    pub(super) fn arguments(
        &mut self,
        reference: &Reference,
        enumerations: &[usize],
        bindings: &Bindings<'a>,
    ) -> Option<Vec<Chosen>> {
        if !self.count_arguments(reference, enumerations.len()) {
            return None;
        }

        reference
            .arguments
            .iter()
            .zip(enumerations)
            .map(|(&argument, &enumeration)| self.argument(argument, enumeration, bindings))
            .collect()
    }

    // One argument for an index or a parameter of an enum.
    pub(super) fn argument(
        &mut self,
        argument: usize,
        enumeration: usize,
        bindings: &Bindings<'a>,
    ) -> Option<Chosen> {
        // Most are a constant by its name, or a parameter that stands for one.
        let named = self
            .name_of(argument)
            .filter(|name| name.brackets == Brackets::None && !name.is_stage());
        let constant = match named.map(|name| {
            (
                &name.path,
                name.path.alone().and_then(|alone| bindings.get(alone)),
            )
        }) {
            Some((_, Some(Bound::Constant(constant)))) => Some(*constant),
            Some((path, None)) => match self.names.look(path, &[Space::Value, Space::Constant]) {
                Ok(Some(symbol)) if self.names.symbols[symbol].kind == SymbolKind::Constant => {
                    self.constant_index.get(&symbol).copied()
                }
                _ => None,
            },
            _ => None,
        };

        if let (Some(constant), Some(name)) = (constant, named) {
            if self.constants[constant].enumeration != enumeration {
                self.errors
                    .push(self.not_a(&name.path.name.text, &name.span, enumeration));
                return None;
            }

            return Some(Chosen::Constant(constant));
        }

        // Anything else by its type: a variable, or what a const or a function gives.
        let wanted = ValueKind::Enum(enumeration);
        let found = self.kind(argument, bindings)?;
        if found != wanted {
            self.mismatch(found, wanted, argument);
            return None;
        }

        Some(Chosen::Follows(argument))
    }

    // The position in a block of these enums, one index after another, the last one moving one place.
    // None when the block has more places than a number holds.
    pub(super) fn position(&self, chosen: &[Chosen], enumerations: &[usize]) -> Option<Position> {
        let mut times: i64 = 1;
        let mut position: Position = Vec::with_capacity(chosen.len());
        for (&chosen, &enumeration) in chosen.iter().zip(enumerations).rev() {
            let size = self.enumerations[enumeration].constants.len() as i64;
            position.push((chosen, times, size));
            times = times.checked_mul(size)?;
        }

        position.reverse();
        Some(position)
    }

    // The steps that add a position to the running number.
    pub(super) fn position_tasks(
        &mut self,
        position: &Position,
        bindings: &Bindings<'a>,
    ) -> Vec<Task<'a>> {
        position
            .iter()
            .map(|&(chosen, times, _)| match chosen {
                Chosen::Constant(constant) => Task::Emit(Op::AddConstant(
                    times * self.constants[constant].position as i64,
                )),
                Chosen::Follows(expression) => Task::Value(expression, bindings.clone(), times),
            })
            .collect()
    }

    // Every position a block can be at, the ones of the indices that follow the state counted out like the digits of a number.
    pub(super) fn positions(&self, position: &Position) -> Vec<i64> {
        let mut positions = vec![0];
        for &(chosen, times, size) in position {
            positions = match chosen {
                Chosen::Constant(constant) => positions
                    .into_iter()
                    .map(|at| at + times * self.constants[constant].position as i64)
                    .collect(),
                Chosen::Follows(_) => positions
                    .into_iter()
                    .flat_map(|at| (0..size).map(move |digit| at + times * digit))
                    .collect(),
            };
        }

        positions
    }

    // The values written in a const table, worked out once, after every const and function they use; a table that uses another one finds it worked out already.
    pub(super) fn work_out_entries(&mut self, symbol: usize, declaration: &'a ConstDeclaration) {
        let (Some(kind), Some(table)) = (
            self.result_kind(&declaration.type_name),
            self.tables.get(&symbol),
        ) else {
            return;
        };

        let written: Vec<(Vec<usize>, usize)> = table
            .entries
            .iter()
            .map(|(constants, &value)| (constants.clone(), value))
            .collect();
        let count = table
            .indices
            .iter()
            .try_fold(1usize, |count, &enumeration| {
                count.checked_mul(self.enumerations[enumeration].constants.len())
            });
        let checking = std::mem::replace(&mut self.checking, false);
        let mut values = HashMap::new();
        let mut fine = true;
        for (constants, value) in written {
            match self.constant(value, kind) {
                Some(value) => {
                    values.insert(constants, value);
                }
                None => fine = false,
            }
        }

        let otherwise = if count.is_some_and(|count| count <= values.len()) {
            None
        } else {
            self.constant(declaration.body, kind)
        };
        fine &= count.is_some_and(|count| count <= values.len()) || otherwise.is_some();
        self.checking = checking;
        self.entries.insert(
            symbol,
            fine.then_some(Entries {
                written: values,
                otherwise,
            }),
        );
    }

    // The part of a table that the indices that follow the state read, with the position in it; the other indices are constants, and pick the part.
    // It has an entry for each way the indices that follow the state can be, as many as the alternatives of reading it would be.
    pub(super) fn table_slice(
        &mut self,
        symbol: usize,
        position: &Position,
    ) -> Option<(Arc<[i64]>, Position)> {
        let pattern: Vec<Option<usize>> = position
            .iter()
            .map(|&(chosen, ..)| {
                if let Chosen::Constant(constant) = chosen {
                    Some(constant)
                } else {
                    None
                }
            })
            .collect();
        let indices = self.tables.get(&symbol)?.indices.clone();
        let varying: Vec<(usize, usize, i64)> = position
            .iter()
            .zip(&indices)
            .enumerate()
            .filter_map(|(i, (&(chosen, _, size), &enumeration))| {
                if let Chosen::Follows(_) = chosen {
                    Some((i, enumeration, size))
                } else {
                    None
                }
            })
            .collect();
        let mut times: i64 = 1;
        let mut inner: Position = Vec::new();
        for &(chosen, _, size) in position
            .iter()
            .rev()
            .filter(|(chosen, ..)| matches!(chosen, Chosen::Follows(_)))
        {
            inner.push((chosen, times, size));
            times = times.checked_mul(size)?;
        }

        inner.reverse();
        if let Some(slice) = self.slices.get(&(symbol, pattern.clone())) {
            return slice.clone().map(|slice| (slice, inner));
        }

        let count = usize::try_from(times).ok()?;
        let slice = if self.grow(count.saturating_mul(std::mem::size_of::<i64>())) {
            self.slice_of(symbol, &pattern, &varying, count)
        } else {
            None
        };
        if let Some(slice) = &slice {
            let largest = slice
                .iter()
                .map(|n| u128::from(n.unsigned_abs()))
                .max()
                .unwrap_or(0);
            self.slice_bounds
                .insert(Arc::as_ptr(slice).cast::<i64>() as usize, largest);
        }

        self.slices.insert((symbol, pattern), slice.clone());
        slice.map(|slice| (slice, inner))
    }

    // The entries of a part of a table, counted out like the digits of a number over the indices that vary.
    pub(super) fn slice_of(
        &self,
        symbol: usize,
        pattern: &[Option<usize>],
        varying: &[(usize, usize, i64)],
        count: usize,
    ) -> Option<Arc<[i64]>> {
        let entries = self.entries.get(&symbol)?.as_ref()?;
        let mut constants: Vec<usize> = pattern
            .iter()
            .map(|constant| constant.unwrap_or(0))
            .collect();
        let mut values = Vec::with_capacity(count);
        for at in 0..count {
            let mut rest = at;
            for &(i, enumeration, size) in varying.iter().rev() {
                constants[i] = self.enumerations[enumeration].constants[rest % size as usize];
                rest /= size as usize;
            }

            values.push(
                entries
                    .written
                    .get(&constants)
                    .copied()
                    .or(entries.otherwise)?,
            );
        }

        Some(values.into())
    }
}
