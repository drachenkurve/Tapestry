use super::*;

impl Names {
    pub fn module_at(&self, offset: usize) -> usize {
        self.modules
            .partition_point(|module| module.base <= offset)
            .saturating_sub(1)
    }

    pub(super) fn own(&self, module: usize, text: &str, spaces: &[Space]) -> Option<usize> {
        let declared = self.modules[module].declared.get(text)?;
        spaces.iter().find_map(|space| {
            declared
                .iter()
                .find(|(known, _)| known == space)
                .map(|(_, symbol)| *symbol)
        })
    }

    // The module that `around` names in a module: a used one by the end of its path, or the module itself.
    pub(super) fn module(&self, around: &[Name], from: usize) -> Result<usize, Diagnostic> {
        let ends = |path: &[String]| {
            path.len() >= around.len()
                && path
                    .iter()
                    .rev()
                    .zip(around.iter().rev())
                    .all(|(a, b)| *a == b.text)
        };
        let uses = &self.modules[from].uses;
        let ending = around
            .last()
            .map(|name| name.text.as_str())
            .unwrap_or_default();
        let hits: Vec<usize> = self.modules[from]
            .by_end
            .get(ending)
            .into_iter()
            .flatten()
            .map(|&at| &uses[at])
            .filter(|(path, _)| ends(path))
            .map(|(_, used)| *used)
            .collect();
        let written = || {
            around
                .iter()
                .map(|name| name.text.as_str())
                .collect::<Vec<_>>()
                .join(".")
        };
        let span = || around[0].span.start..around[around.len() - 1].span.end;
        match hits.as_slice() {
            [module] => Ok(*module),
            [] if around.len() == 1 && around[0].text == self.modules[from].name => Ok(from),
            [] => Err(Diagnostic::error(
                format!("unknown module `{}`", written()),
                span(),
                "not used here",
            )
            .note(format!(
                "write `import {};` at the top of the file",
                written()
            ))),
            _ => Err(Diagnostic::error(
                format!("two used modules are called `{}`", written()),
                span(),
                "ambiguous",
            )
            .note("write more of the path, as in its `import`")),
        }
    }

    // What a name means where it is written, or None if nothing has that name.
    // An own name comes before those of used modules, and each kind before the next.
    pub fn look(&self, path: &Path, spaces: &[Space]) -> Result<Option<usize>, Diagnostic> {
        let text = path.name.text.as_str();
        let from = self.module_at(path.name.span.start);
        if !path.around.is_empty() {
            let module = self.module(&path.around, from)?;
            return match self.own(module, text, spaces) {
                Some(symbol) if module != from && !self.symbols[symbol].exported => {
                    Err(self.not_exported(symbol, &path.name))
                }
                found => Ok(found),
            };
        }

        if let Some(symbol) = self.own(from, text, spaces) {
            return Ok(Some(symbol));
        }

        // Two used modules that both have the name, in any of these kinds, make it ambiguous: a constant of one and a variable of the other too.
        let mut hits = self
            .used_with(from, self.declared_in.get(text))
            .into_iter()
            .filter_map(|used| self.own(used, text, spaces))
            .filter(|&symbol| self.symbols[symbol].exported);
        match (hits.next(), hits.next()) {
            (None, _) => Ok(None),
            (Some(first), None) => Ok(Some(first)),
            (Some(first), Some(second)) => {
                // Each module by as little of its path as names it alone among the used ones.
                let [first, second] = [first, second]
                    .map(|symbol| self.shortest_path(from, self.symbols[symbol].module));
                Err(Diagnostic::error(
                    format!("`{text}` is exported by both `{first}` and `{second}`"),
                    path.name.span.clone(),
                    "ambiguous",
                )
                .note(format!("write `{first}.{text}` or `{second}.{text}`")))
            }
        }
    }

    // Those of some modules that a module uses, in the order it uses them.
    pub(super) fn used_with(&self, from: usize, modules: Option<&Vec<usize>>) -> Vec<usize> {
        let used_at = &self.modules[from].used_at;
        let mut used: Vec<(usize, usize)> = modules
            .into_iter()
            .flatten()
            .filter_map(|&module| used_at.get(&module).map(|&at| (at, module)))
            .collect();
        used.sort_unstable();
        used.into_iter().map(|(_, module)| module).collect()
    }

    // The shortest end of the path a module is used by that no other used module's path ends with.
    pub(super) fn shortest_path(&self, from: usize, module: usize) -> String {
        let uses = &self.modules[from].uses;
        let Some((path, _)) = uses.iter().find(|(_, used)| *used == module) else {
            return self.modules[module].path.clone();
        };

        let ends = |other: &[String], end: &[String]| {
            other.len() >= end.len() && other[other.len() - end.len()..] == *end
        };
        let length = (1..=path.len())
            .find(|&length| {
                uses.iter()
                    .filter(|(other, _)| ends(other, &path[path.len() - length..]))
                    .count()
                    == 1
            })
            .unwrap_or(path.len());
        path[path.len() - length..].join(".")
    }

    pub(super) fn not_exported(&self, symbol: usize, name: &Name) -> Diagnostic {
        let symbol = &self.symbols[symbol];
        Diagnostic::error(
            format!(
                "`{}` is not exported by `{}`",
                name.text, self.modules[symbol.module].name
            ),
            name.span.clone(),
            "not exported",
        )
        .note("write `export` in front of its declaration")
    }

    pub fn find(&self, path: &Path, spaces: &[Space], what: &str) -> Result<usize, Diagnostic> {
        self.look(path, spaces)?
            .ok_or_else(|| self.unknown(path, spaces, what))
    }

    // The rule a path names, by its name alone or with its stage in front.
    pub fn find_rule(&self, path: &Path) -> Result<usize, Diagnostic> {
        let (n, from) = (&path.name.text, self.module_at(path.name.span.start));
        let unknown = || {
            let error = Diagnostic::error(
                format!("unknown rule `{n}`"),
                path.name.span.clone(),
                "not declared",
            );
            let other = self.nearest(n, from, None, || {
                let seen = std::iter::once(from)
                    .chain(self.modules[from].uses.iter().map(|(_, used)| *used));
                // In the order they are declared, so the same one is suggested every time.
                let mut rules: Vec<(usize, &str)> = seen
                    .flat_map(|module| self.modules[module].rules.iter())
                    .map(|(name, rules)| {
                        (
                            rules.iter().min().copied().unwrap_or(usize::MAX),
                            name.as_str(),
                        )
                    })
                    .collect();
                rules.sort_unstable();
                closest(n, rules.into_iter().map(|(_, name)| name))
                    .map(|(distance, other)| (distance, other.to_string()))
            });
            suggestion(error, other.as_ref().map(|(_, other)| other.as_str()))
        };
        let mut modules = vec![from];
        if let Some((stage, around)) = path.around.split_last() {
            let stage = Path {
                around: around.to_vec(),
                name: stage.clone(),
            };
            let in_module = |module: usize| {
                self.modules[module]
                    .rules
                    .get(n)
                    .is_some_and(|rules| !rules.is_empty())
            };
            match (
                self.find(&stage, &[Space::Stage], "stage"),
                self.module(&path.around, from),
            ) {
                // Where the stage has no such rule, the module of that name is meant.
                (Ok(symbol), Ok(module)) if in_module(module) => {
                    if !self.rules.contains_key(&(symbol, n.clone())) {
                        modules = vec![module];
                    } else {
                        let error = Diagnostic::error(
                            format!(
                                "`{}` is both a stage and a module with the rule `{n}`",
                                stage.name.text
                            ),
                            path.span(),
                            "ambiguous",
                        );
                        return Err(error.note(format!(
                            "name the stage of the module, as in `{}.<stage>.{n}`",
                            stage.name.text
                        )));
                    }
                }
                (Ok(stage), _) => {
                    return self
                        .rules
                        .get(&(stage, n.clone()))
                        .copied()
                        .ok_or_else(unknown);
                }
                (Err(_), Ok(module)) => modules = vec![module],
                (Err(error), Err(_)) => return Err(error),
            }
        } else if !self.modules[from].rules.contains_key(n) {
            modules = self.used_with(from, self.rules_in.get(n));
        }

        let hits: Vec<usize> = modules
            .iter()
            .filter_map(|&module| self.modules[module].rules.get(n))
            .flatten()
            .copied()
            .filter(|&rule| self.symbols[rule].module == from || self.symbols[rule].exported)
            .collect();
        match hits.as_slice() {
            [rule] => Ok(*rule),
            [] => Err(unknown()),
            _ => Err(Diagnostic::error(
                format!("rule name `{n}` is used in several stages"),
                path.span(),
                "ambiguous",
            )
            .note(format!("write `fires(<stage>.{n})`"))),
        }
    }

    // Whether a rule is the one of that name in a stage.
    pub fn in_stage(&self, stage: usize, rule: usize) -> bool {
        self.rules.get(&(stage, self.symbols[rule].name.clone())) == Some(&rule)
    }

    // How a report calls a symbol: with its module in front if another module has the same name.
    pub fn label(&self, symbol: usize) -> String {
        let Symbol {
            name, kind, module, ..
        } = &self.symbols[symbol];
        let space = kind.space().unwrap_or(Space::Value);

        if let Some((count, by_module)) = self.shared.get(&(space, name.clone()))
            && *count > 1
        {
            // With the name of its module; where another module of that name has one too, with the whole path of the module.
            let short = &self.modules[*module].name;
            let clash = by_module.get(short).is_some_and(|&count| count > 1);
            let prefix = if clash {
                &self.modules[*module].path
            } else {
                short
            };
            return format!("{prefix}.{name}");
        }

        name.clone()
    }

    // The symbol of the module that `around` names, where it is written.
    pub fn module_symbol(&self, around: &[Name]) -> Option<usize> {
        let from = self.module_at(around.first()?.span.start);
        self.module(around, from)
            .ok()
            .map(|module| self.modules[module].symbol)
    }

    // Everything a module can name without a path.
    pub fn visible(&self, from: usize) -> impl Iterator<Item = &Symbol> {
        let used_at = &self.modules[from].used_at;
        self.symbols.iter().filter(move |symbol| {
            symbol.module == from || (symbol.exported && used_at.contains_key(&symbol.module))
        })
    }
}
