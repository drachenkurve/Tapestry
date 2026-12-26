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
}
