use std::collections::HashMap;
use std::sync::Mutex;

use crate::diagnostic::Diagnostic;
use crate::load::Loaded;
use crate::syntax::{ItemKind, Name, Path, Span, VariableKind};

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum SymbolKind {
    Module,
    Enum,
    Constant,
    Bool,
    // An `int` or enum-typed variable.
    Variable,
    Const,
    Function,
    Stage,
    Rule,
    Ending,
    Assertion,
    Checkpoint,
    Parameter,
    // A const inside a block.
    Local,
}

impl SymbolKind {
    pub fn word(self) -> &'static str {
        match self {
            SymbolKind::Module => "module",
            SymbolKind::Enum => "enum",
            SymbolKind::Constant => "constant",
            SymbolKind::Bool => "bool",
            SymbolKind::Variable => "variable",
            SymbolKind::Const => "const",
            SymbolKind::Function => "function",
            SymbolKind::Stage => "stage",
            SymbolKind::Rule => "rule",
            SymbolKind::Ending => "ending",
            SymbolKind::Assertion => "assert",
            SymbolKind::Checkpoint => "checkpoint",
            SymbolKind::Parameter => "parameter",
            SymbolKind::Local => "const",
        }
    }
}

// Names of different spaces never clash; a rule name belongs to its stage.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Space {
    Type,
    Constant,
    // Variables, consts and functions.
    Value,
    Stage,
    Ending,
    Assertion,
    Checkpoint,
}

impl SymbolKind {
    // Where a name of this kind is looked up, if it is by its name alone.
    fn space(self) -> Option<Space> {
        match self {
            SymbolKind::Enum => Some(Space::Type),
            SymbolKind::Constant => Some(Space::Constant),
            SymbolKind::Bool | SymbolKind::Variable | SymbolKind::Const | SymbolKind::Function => {
                Some(Space::Value)
            }
            SymbolKind::Stage => Some(Space::Stage),
            SymbolKind::Ending => Some(Space::Ending),
            SymbolKind::Assertion => Some(Space::Assertion),
            SymbolKind::Checkpoint => Some(Space::Checkpoint),
            SymbolKind::Module | SymbolKind::Rule | SymbolKind::Parameter | SymbolKind::Local => {
                None
            }
        }
    }
}

// The known name that a misspelled one most likely stands for: one wrong character in three is still the same word.
// The first of the nearest ones is taken; each one after is only worked out as far as it could still be nearer.
fn closest<'a>(name: &str, known: impl Iterator<Item = &'a str>) -> Option<(usize, &'a str)> {
    let written: Vec<char> = name.chars().collect();
    let most = (written.len() / 3)
        .max(1)
        .min(written.len().saturating_sub(1));
    let mut best: Option<(usize, &str)> = None;
    for other in known.filter(|other| *other != name) {
        let Some(bound) = best.map_or(Some(most), |(distance, _)| distance.checked_sub(1)) else {
            break;
        };

        if let Some(distance) = distance_within(&written, other, bound) {
            best = Some((distance, other));
        }
    }

    best
}

// How many characters have to be added, dropped or changed to make one name of the other, if that is at most `bound`.
// Only the band of `bound` on each side of the diagonal is worked out: farther from it the distance is past the bound anyway.
fn distance_within(written: &[char], other: &str, bound: usize) -> Option<usize> {
    let other: Vec<char> = other.chars().collect();
    let length = other.len();
    if written.len().abs_diff(length) > bound {
        return None;
    }

    let past = bound + 1;
    let mut row: Vec<usize> = (0..=length).map(|j| j.min(past)).collect();
    for (i, a) in written.iter().enumerate().map(|(i, a)| (i + 1, a)) {
        let (low, high) = (i.saturating_sub(bound).max(1), (i + bound).min(length));
        let mut before =
            std::mem::replace(&mut row[low - 1], if low == 1 { i.min(past) } else { past });
        let mut least = row[low - 1];
        for j in low..=high {
            let changed = before + usize::from(*a != other[j - 1]);
            before = row[j];
            row[j] = changed.min(row[j - 1] + 1).min(before + 1).min(past);
            least = least.min(row[j]);
        }

        // A row never gets smaller further down, so one past the bound everywhere stays past it.
        if least > bound {
            return None;
        }
    }

    Some(row[length]).filter(|&distance| distance <= bound)
}

fn suggestion(error: Diagnostic, other: Option<&str>) -> Diagnostic {
    match other {
        Some(other) => error.note(format!("did you mean `{other}`?")),
        None => error,
    }
}

// What a misspelled name was found nearest to among the names a module sees, by the name, the module, and the kinds asked for or None for rules.
type Suggested = HashMap<(String, usize, Option<Vec<Space>>), Option<(usize, String)>>;

impl Space {
    fn word(self) -> &'static str {
        match self {
            Space::Type => "enum",
            Space::Constant => "constant",
            Space::Value => "name",
            Space::Stage => "stage",
            Space::Ending => "ending",
            Space::Assertion => "assert",
            Space::Checkpoint => "checkpoint",
        }
    }
}

#[derive(Debug)]
pub struct Symbol {
    pub name: String,
    pub kind: SymbolKind,
    pub span: Span,
    pub module: usize,
    // Other modules can name it.
    pub exported: bool,
}

struct Module {
    name: String,
    // As `common.state`, for telling apart modules of the same name in other folders.
    path: String,
    base: usize,
    // Its own symbol, for the places that name the module.
    symbol: usize,
    // Each used module by the path it was named by.
    uses: Vec<(Vec<String>, usize)>,
    // Where each used module is among `uses`, and the places in `uses` by the last name of their path.
    used_at: HashMap<usize, usize>,
    by_end: HashMap<String, Vec<usize>>,
    // Everything it declares by name, the first of a kind first.
    declared: HashMap<String, Vec<(Space, usize)>>,
    rules: HashMap<String, Vec<usize>>,
}

// Every declared name of a story, and what a name means where it is written.
// A module sees its own names and the exported names of the modules it uses, not those that these use.
pub struct Names {
    pub symbols: Vec<Symbol>,
    // Names that were declared twice in one module.
    pub errors: Vec<Diagnostic>,
    modules: Vec<Module>,
    // The symbol of each declaration by where its name starts.
    at: HashMap<usize, usize>,
    // The rules of each stage by name.
    rules: HashMap<(usize, String), usize>,
    // How many modules declare each name, in all and by the name of the module.
    shared: HashMap<(Space, String), (usize, HashMap<String, usize>)>,
    // The modules that declare each name, and that have a rule of each name.
    declared_in: HashMap<String, Vec<usize>>,
    rules_in: HashMap<String, Vec<usize>>,
    // A name misspelled in many places is looked up among all the others once.
    suggested: Mutex<Suggested>,
}

pub fn duplicate(what: &str, name: &Name) -> Diagnostic {
    Diagnostic::error(
        format!("{what} `{}` is declared twice", name.text),
        name.span.clone(),
        "second declaration",
    )
}

impl Names {
    pub fn new(loaded: &Loaded) -> Names {
        let mut names = Names {
            symbols: Vec::new(),
            errors: Vec::new(),
            modules: Vec::new(),
            at: HashMap::new(),
            rules: HashMap::new(),
            shared: HashMap::new(),
            declared_in: HashMap::new(),
            rules_in: HashMap::new(),
            suggested: Mutex::default(),
        };
        for (i, module) in loaded.modules.iter().enumerate() {
            let text = |path: &Path| {
                path.around
                    .iter()
                    .chain([&path.name])
                    .map(|name| name.text.clone())
                    .collect()
            };
            let uses: Vec<(Vec<String>, usize)> = module
                .uses
                .iter()
                .map(|(path, used)| (text(path), *used))
                .collect();
            let (mut used_at, mut by_end) = (HashMap::new(), HashMap::<String, Vec<usize>>::new());
            for (at, (path, used)) in uses.iter().enumerate() {
                used_at.entry(*used).or_insert(at);
                by_end
                    .entry(path.last().cloned().unwrap_or_default())
                    .or_default()
                    .push(at);
            }

            let symbol = names.add(Symbol {
                name: module.name.clone(),
                kind: SymbolKind::Module,
                span: module.base..module.base,
                module: i,
                exported: true,
            });
            names.modules.push(Module {
                name: module.name.clone(),
                path: module.path.clone(),
                base: module.base,
                symbol,
                uses,
                used_at,
                by_end,
                declared: HashMap::new(),
                rules: HashMap::new(),
            });
        }

        for item in loaded.items() {
            let exported = item.exported;
            match &item.kind {
                ItemKind::Enum(name, constants) => {
                    names.declare(name, SymbolKind::Enum, Space::Type, exported);
                    for constant in constants {
                        names.declare(constant, SymbolKind::Constant, Space::Constant, exported);
                    }
                }
                ItemKind::Variable(declaration) => {
                    let kind = if matches!(declaration.kind, VariableKind::Bool) {
                        SymbolKind::Bool
                    } else {
                        SymbolKind::Variable
                    };
                    names.declare(&declaration.name, kind, Space::Value, exported);
                }
                ItemKind::Const(declaration) => {
                    names.declare(&declaration.name, SymbolKind::Const, Space::Value, exported);
                }
                ItemKind::Function(declaration) => {
                    names.declare(
                        &declaration.name,
                        SymbolKind::Function,
                        Space::Value,
                        exported,
                    );
                }
                ItemKind::Stage(name, rules) => {
                    let stage = names.declare(name, SymbolKind::Stage, Space::Stage, exported);
                    for rule in rules {
                        names.declare_rule(stage, &rule.name, exported);
                    }
                }
                ItemKind::Ending(name, ..) => {
                    names.declare(name, SymbolKind::Ending, Space::Ending, exported);
                }
                ItemKind::Assert(name, _) => {
                    names.declare(name, SymbolKind::Assertion, Space::Assertion, false);
                }
                ItemKind::Checkpoint(name, _) => {
                    names.declare(name, SymbolKind::Checkpoint, Space::Checkpoint, false);
                }
                ItemKind::Start(_) | ItemKind::Import(_) => {}
            }
        }

        names
    }

    // A symbol that no other place can look up by name.
    pub fn add(&mut self, symbol: Symbol) -> usize {
        self.symbols.push(symbol);
        self.symbols.len() - 1
    }

    fn declare(&mut self, name: &Name, kind: SymbolKind, space: Space, exported: bool) -> usize {
        let module = self.module_at(name.span.start);
        let symbol = self.add(Symbol {
            name: name.text.clone(),
            kind,
            span: name.span.clone(),
            module,
            exported,
        });
        self.at.insert(name.span.start, symbol);
        let modules = self.declared_in.entry(name.text.clone()).or_default();
        if !modules.contains(&module) {
            modules.push(module);
        }

        let module_name = self.modules[module].name.clone();
        let declared = self.modules[module]
            .declared
            .entry(name.text.clone())
            .or_default();
        // Where a value stands, a name is looked up among the values and the constants alike.
        let other = match space {
            Space::Value => Some((Space::Constant, "a constant of an enum")),
            Space::Constant => Some((Space::Value, "a variable, a const or a function")),
            _ => None,
        };
        if declared.iter().any(|(known, _)| *known == space) {
            self.errors.push(duplicate(space.word(), name));
        } else if let Some((_, what)) =
            other.filter(|(other, _)| declared.iter().any(|(known, _)| known == other))
        {
            self.errors.push(
                Diagnostic::error(
                    format!("`{}` is already {what}", name.text),
                    name.span.clone(),
                    "second declaration",
                )
                .note("where a value stands, one name means one thing"),
            );
        } else {
            let (count, by_module) = self.shared.entry((space, name.text.clone())).or_default();
            *count += 1;
            *by_module.entry(module_name).or_default() += 1;
        }

        declared.push((space, symbol));
        symbol
    }

    fn declare_rule(&mut self, stage: usize, name: &Name, exported: bool) {
        let module = self.symbols[stage].module;
        let symbol = self.add(Symbol {
            name: name.text.clone(),
            kind: SymbolKind::Rule,
            span: name.span.clone(),
            module,
            exported,
        });
        self.at.insert(name.span.start, symbol);
        if self.rules.contains_key(&(stage, name.text.clone())) {
            return self.errors.push(duplicate("rule", name));
        }

        self.rules.insert((stage, name.text.clone()), symbol);
        self.modules[module]
            .rules
            .entry(name.text.clone())
            .or_default()
            .push(symbol);
        let modules = self.rules_in.entry(name.text.clone()).or_default();
        if !modules.contains(&module) {
            modules.push(module);
        }
    }

    // The symbol of a declaration, unless another one of its module took the name first.
    pub fn declared(&self, name: &Name) -> Option<usize> {
        let symbol = *self.at.get(&name.span.start)?;
        let first = |space: Space| {
            self.own(self.symbols[symbol].module, &name.text, &[space]) == Some(symbol)
        };
        let taken = match self.symbols[symbol].kind {
            SymbolKind::Enum => first(Space::Type),
            SymbolKind::Constant => first(Space::Constant),
            SymbolKind::Bool | SymbolKind::Variable | SymbolKind::Const | SymbolKind::Function => {
                first(Space::Value)
            }
            SymbolKind::Stage => first(Space::Stage),
            SymbolKind::Ending => first(Space::Ending),
            SymbolKind::Assertion => first(Space::Assertion),
            SymbolKind::Checkpoint => first(Space::Checkpoint),
            SymbolKind::Rule => self.modules[self.symbols[symbol].module]
                .rules
                .get(&name.text)
                .is_some_and(|rules| rules.contains(&symbol)),
            SymbolKind::Module | SymbolKind::Parameter | SymbolKind::Local => true,
        };
        taken.then_some(symbol)
    }

    pub fn module_at(&self, offset: usize) -> usize {
        self.modules
            .partition_point(|module| module.base <= offset)
            .saturating_sub(1)
    }

    fn own(&self, module: usize, text: &str, spaces: &[Space]) -> Option<usize> {
        let declared = self.modules[module].declared.get(text)?;
        spaces.iter().find_map(|space| {
            declared
                .iter()
                .find(|(known, _)| known == space)
                .map(|(_, symbol)| *symbol)
        })
    }

    // The module that `around` names in a module: a used one by the end of its path, or the module itself.
    fn module(&self, around: &[Name], from: usize) -> Result<usize, Diagnostic> {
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
    fn used_with(&self, from: usize, modules: Option<&Vec<usize>>) -> Vec<usize> {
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
    fn shortest_path(&self, from: usize, module: usize) -> String {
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

    fn not_exported(&self, symbol: usize, name: &Name) -> Diagnostic {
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

    // The nearest name to a misspelled one, worked out once for each name, module and kinds.
    fn nearest(
        &self,
        name: &str,
        from: usize,
        spaces: Option<&[Space]>,
        work_out: impl FnOnce() -> Option<(usize, String)>,
    ) -> Option<(usize, String)> {
        let key = (name.to_string(), from, spaces.map(<[Space]>::to_vec));
        if let Some(found) = self
            .suggested
            .lock()
            .ok()
            .and_then(|suggested| suggested.get(&key).cloned())
        {
            return found;
        }

        let found = work_out();
        if let Ok(mut suggested) = self.suggested.lock() {
            suggested.insert(key, found.clone());
        }

        found
    }

    // Why a name means nothing here, with a hint if another module has it.
    pub fn unknown(&self, path: &Path, spaces: &[Space], what: &str) -> Diagnostic {
        self.unknown_beside(path, spaces, what, &[])
    }

    // The same where more names are in scope than the declared ones: parameters and the consts of a block.
    pub fn unknown_beside(
        &self,
        path: &Path,
        spaces: &[Space],
        what: &str,
        beside: &[&str],
    ) -> Diagnostic {
        let name = &path.name;
        let from = self.module_at(name.span.start);
        let error = Diagnostic::error(
            format!("unknown {what} `{}`", name.text),
            name.span.clone(),
            "not declared",
        );
        let elsewhere = (0..self.modules.len())
            .filter(|&module| module != from && path.around.is_empty())
            .find_map(|module| self.own(module, &name.text, spaces));
        let Some(symbol) = elsewhere else {
            // A name with a module in front is not guessed at.
            if !path.around.is_empty() {
                return error;
            }

            let declared = self.nearest(&name.text, from, Some(spaces), || {
                let declared = self
                    .visible(from)
                    .filter(|symbol| {
                        symbol
                            .kind
                            .space()
                            .is_some_and(|space| spaces.contains(&space))
                    })
                    .map(|symbol| symbol.name.as_str());
                closest(&name.text, declared).map(|(distance, other)| (distance, other.to_string()))
            });
            // Those in scope beside the declared ones come first when they are as near.
            let other = match (closest(&name.text, beside.iter().copied()), &declared) {
                (Some((near, other)), Some((far, _))) if near <= *far => Some(other),
                (Some((_, other)), None) => Some(other),
                (_, Some((_, other))) => Some(other.as_str()),
                (None, None) => None,
            };
            return suggestion(error, other);
        };

        let module = self.symbols[symbol].module;
        if self.symbols[symbol].exported {
            return error.note(format!(
                "`{}` has an exported one; write `import {};` at the top of this file",
                self.modules[module].name, self.modules[module].path
            ));
        }

        if self.modules[from]
            .uses
            .iter()
            .any(|(_, used)| *used == module)
        {
            return self.not_exported(symbol, name);
        }

        error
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

#[cfg(test)]
mod tests {
    // The band gives what the whole table gives, wherever that is within the bound.
    #[test]
    fn distance_within_matches_the_whole_table() {
        let whole = |a: &[char], b: &[char]| {
            let mut row: Vec<usize> = (0..=b.len()).collect();
            for (i, x) in a.iter().enumerate() {
                let mut before = std::mem::replace(&mut row[0], i + 1);
                for (j, y) in b.iter().enumerate() {
                    let changed = before + usize::from(x != y);
                    before = row[j + 1];
                    row[j + 1] = changed.min(row[j] + 1).min(before + 1);
                }
            }

            row[b.len()]
        };
        let words = [
            "",
            "가",
            "가나",
            "나가",
            "가나다",
            "가다",
            "abc",
            "abd",
            "acb",
            "bca",
            "aaaaab",
            "aaaaac",
            "baaaaa",
            "aabbaa",
            "ab",
            "a",
        ];
        for a in words {
            for b in words {
                let written: Vec<char> = a.chars().collect();
                let other: Vec<char> = b.chars().collect();
                for bound in 0..4 {
                    let expected =
                        Some(whole(&written, &other)).filter(|&distance| distance <= bound);
                    assert_eq!(
                        super::distance_within(&written, b, bound),
                        expected,
                        "{a} {b} {bound}"
                    );
                }
            }
        }
    }
}
