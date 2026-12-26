use super::*;

impl<'a> Grounder<'a> {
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
