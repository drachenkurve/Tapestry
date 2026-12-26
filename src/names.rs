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
            SymbolKind::Bool | SymbolKind::Variable | SymbolKind::Const | SymbolKind::Function => Some(Space::Value),
            SymbolKind::Stage => Some(Space::Stage),
            SymbolKind::Ending => Some(Space::Ending),
            SymbolKind::Assertion => Some(Space::Assertion),
            SymbolKind::Checkpoint => Some(Space::Checkpoint),
            SymbolKind::Module | SymbolKind::Rule | SymbolKind::Parameter | SymbolKind::Local => None,
        }
    }
}

// The known name that a misspelled one most likely stands for: one wrong character in three is still the same word.
// The first of the nearest ones is taken; each one after is only worked out as far as it could still be nearer.
fn closest<'a>(name: &str, known: impl Iterator<Item = &'a str>) -> Option<(usize, &'a str)> {
    let written: Vec<char> = name.chars().collect();
    let most = (written.len() / 3).max(1).min(written.len().saturating_sub(1));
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
fn distance_within(written: &[char], other: &str, bound: usize) -> Option<usize> {
    let length = other.chars().count();
    if written.len().abs_diff(length) > bound {
        return None;
    }

    let mut row: Vec<usize> = (0..=length).collect();
    for (i, a) in written.iter().enumerate() {
        let mut before = std::mem::replace(&mut row[0], i + 1);
        for (j, b) in other.chars().enumerate() {
            let changed = before + usize::from(*a != b);
            before = row[j + 1];
            row[j + 1] = changed.min(row[j] + 1).min(before + 1);
        }

        // A row never gets smaller further down, so one past the bound everywhere stays past it.
        if row.iter().all(|&distance| distance > bound) {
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
    // A name misspelled in many places is looked up among all the others once.
    suggested: Mutex<Suggested>,
}

pub fn duplicate(what: &str, name: &Name) -> Diagnostic {
    Diagnostic::error(format!("{what} `{}` is declared twice", name.text), name.span.clone(), "second declaration")
}

impl Names {
    pub fn new(loaded: &Loaded) -> Names {
        let mut names = Names { symbols: Vec::new(), errors: Vec::new(), modules: Vec::new(), at: HashMap::new(), rules: HashMap::new(), shared: HashMap::new(), suggested: Mutex::default() };
        for (i, module) in loaded.modules.iter().enumerate() {
            let text = |path: &Path| path.around.iter().chain([&path.name]).map(|name| name.text.clone()).collect();
            let uses = module.uses.iter().map(|(path, used)| (text(path), *used)).collect();
            let symbol = names.add(Symbol { name: module.name.clone(), kind: SymbolKind::Module, span: module.base..module.base, module: i, exported: true });
            names.modules.push(Module { name: module.name.clone(), path: module.path.clone(), base: module.base, symbol, uses, declared: HashMap::new(), rules: HashMap::new() });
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
                    let kind = if matches!(declaration.kind, VariableKind::Bool) { SymbolKind::Bool } else { SymbolKind::Variable };
                    names.declare(&declaration.name, kind, Space::Value, exported);
                }
                ItemKind::Const(declaration) => {
                    names.declare(&declaration.name, SymbolKind::Const, Space::Value, exported);
                }
                ItemKind::Function(declaration) => {
                    names.declare(&declaration.name, SymbolKind::Function, Space::Value, exported);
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
        let symbol = self.add(Symbol { name: name.text.clone(), kind, span: name.span.clone(), module, exported });
        self.at.insert(name.span.start, symbol);
        let module_name = self.modules[module].name.clone();
        let declared = self.modules[module].declared.entry(name.text.clone()).or_default();
        // Where a value stands, a name is looked up among the values and the constants alike.
        let other = match space {
            Space::Value => Some((Space::Constant, "a constant of an enum")),
            Space::Constant => Some((Space::Value, "a variable, a const or a function")),
            _ => None,
        };
        if declared.iter().any(|(known, _)| *known == space) {
            self.errors.push(duplicate(space.word(), name));
        } else if let Some((_, what)) = other.filter(|(other, _)| declared.iter().any(|(known, _)| known == other)) {
            self.errors.push(Diagnostic::error(format!("`{}` is already {what}", name.text), name.span.clone(), "second declaration").note("where a value stands, one name means one thing"));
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
        let symbol = self.add(Symbol { name: name.text.clone(), kind: SymbolKind::Rule, span: name.span.clone(), module, exported });
        self.at.insert(name.span.start, symbol);
        if self.rules.contains_key(&(stage, name.text.clone())) {
            return self.errors.push(duplicate("rule", name));
        }

        self.rules.insert((stage, name.text.clone()), symbol);
        self.modules[module].rules.entry(name.text.clone()).or_default().push(symbol);
    }

    // The symbol of a declaration, unless another one of its module took the name first.
    pub fn declared(&self, name: &Name) -> Option<usize> {
        let symbol = *self.at.get(&name.span.start)?;
        let first = |space: Space| self.own(self.symbols[symbol].module, &name.text, &[space]) == Some(symbol);
        let taken = match self.symbols[symbol].kind {
            SymbolKind::Enum => first(Space::Type),
            SymbolKind::Constant => first(Space::Constant),
            SymbolKind::Bool | SymbolKind::Variable | SymbolKind::Const | SymbolKind::Function => first(Space::Value),
            SymbolKind::Stage => first(Space::Stage),
            SymbolKind::Ending => first(Space::Ending),
            SymbolKind::Assertion => first(Space::Assertion),
            SymbolKind::Checkpoint => first(Space::Checkpoint),
            SymbolKind::Rule => self.modules[self.symbols[symbol].module].rules.get(&name.text).is_some_and(|rules| rules.contains(&symbol)),
            SymbolKind::Module | SymbolKind::Parameter | SymbolKind::Local => true,
        };
        taken.then_some(symbol)
    }

    pub fn module_at(&self, offset: usize) -> usize {
        self.modules.partition_point(|module| module.base <= offset).saturating_sub(1)
    }

    fn own(&self, module: usize, text: &str, spaces: &[Space]) -> Option<usize> {
        let declared = self.modules[module].declared.get(text)?;
        spaces.iter().find_map(|space| declared.iter().find(|(known, _)| known == space).map(|(_, symbol)| *symbol))
    }

    // The module that `around` names in a module: a used one by the end of its path, or the module itself.
    fn module(&self, around: &[Name], from: usize) -> Result<usize, Diagnostic> {
        let ends = |path: &[String]| path.len() >= around.len() && path.iter().rev().zip(around.iter().rev()).all(|(a, b)| *a == b.text);
        let hits: Vec<usize> = self.modules[from].uses.iter().filter(|(path, _)| ends(path)).map(|(_, used)| *used).collect();
        let written = || around.iter().map(|name| name.text.as_str()).collect::<Vec<_>>().join(".");
        let span = || around[0].span.start..around[around.len() - 1].span.end;
        match hits.as_slice() {
            [module] => Ok(*module),
            [] if around.len() == 1 && around[0].text == self.modules[from].name => Ok(from),
            [] => Err(Diagnostic::error(format!("unknown module `{}`", written()), span(), "not used here").note(format!("write `import {};` at the top of the file", written()))),
            _ => Err(Diagnostic::error(format!("two used modules are called `{}`", written()), span(), "ambiguous").note("write more of the path, as in its `import`")),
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
                Some(symbol) if module != from && !self.symbols[symbol].exported => Err(self.not_exported(symbol, &path.name)),
                found => Ok(found),
            };
        }

        if let Some(symbol) = self.own(from, text, spaces) {
            return Ok(Some(symbol));
        }

        // Two used modules that both have the name, in any of these kinds, make it ambiguous: a constant of one and a variable of the other too.
        let mut hits = self.modules[from].uses.iter().filter_map(|(_, used)| self.own(*used, text, spaces)).filter(|&symbol| self.symbols[symbol].exported);
        match (hits.next(), hits.next()) {
            (None, _) => Ok(None),
            (Some(first), None) => Ok(Some(first)),
            (Some(first), Some(second)) => {
                // Two modules of one name in other folders are told apart by their paths.
                let modules = [first, second].map(|symbol| &self.modules[self.symbols[symbol].module]);
                let same = modules[0].name == modules[1].name;
                let [first, second] = modules.map(|module| if same { module.path.as_str() } else { module.name.as_str() });
                Err(Diagnostic::error(format!("`{text}` is exported by both `{first}` and `{second}`"), path.name.span.clone(), "ambiguous").note(format!("write `{first}.{text}` or `{second}.{text}`")))
            }
        }
    }

    fn not_exported(&self, symbol: usize, name: &Name) -> Diagnostic {
        let symbol = &self.symbols[symbol];
        Diagnostic::error(format!("`{}` is not exported by `{}`", name.text, self.modules[symbol.module].name), name.span.clone(), "not exported").note("write `export` in front of its declaration")
    }

    pub fn find(&self, path: &Path, spaces: &[Space], what: &str) -> Result<usize, Diagnostic> {
        self.look(path, spaces)?.ok_or_else(|| self.unknown(path, spaces, what))
    }

    // The nearest name to a misspelled one, worked out once for each name, module and kinds.
    fn nearest(&self, name: &str, from: usize, spaces: Option<&[Space]>, work_out: impl FnOnce() -> Option<(usize, String)>) -> Option<(usize, String)> {
        let key = (name.to_string(), from, spaces.map(<[Space]>::to_vec));
        if let Some(found) = self.suggested.lock().ok().and_then(|suggested| suggested.get(&key).cloned()) {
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
    pub fn unknown_beside(&self, path: &Path, spaces: &[Space], what: &str, beside: &[&str]) -> Diagnostic {
        let name = &path.name;
        let from = self.module_at(name.span.start);
        let error = Diagnostic::error(format!("unknown {what} `{}`", name.text), name.span.clone(), "not declared");
        let elsewhere = (0..self.modules.len()).filter(|&module| module != from && path.around.is_empty()).find_map(|module| self.own(module, &name.text, spaces));
        let Some(symbol) = elsewhere else {
            // A name with a module in front is not guessed at.
            if !path.around.is_empty() {
                return error;
            }

            let declared = self.nearest(&name.text, from, Some(spaces), || {
                let declared = self.visible(from).filter(|symbol| symbol.kind.space().is_some_and(|space| spaces.contains(&space))).map(|symbol| symbol.name.as_str());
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
            return error.note(format!("`{}` has an exported one; write `import {};` at the top of this file", self.modules[module].name, self.modules[module].name));
        }

        if self.modules[from].uses.iter().any(|(_, used)| *used == module) {
            return self.not_exported(symbol, name);
        }

        error
    }

    // The rule a path names, by its name alone or with its stage in front.
    pub fn find_rule(&self, path: &Path) -> Result<usize, Diagnostic> {
        let (n, from) = (&path.name.text, self.module_at(path.name.span.start));
        let unknown = || {
            let error = Diagnostic::error(format!("unknown rule `{n}`"), path.name.span.clone(), "not declared");
            let other = self.nearest(n, from, None, || {
                let seen = std::iter::once(from).chain(self.modules[from].uses.iter().map(|(_, used)| *used));
                closest(n, seen.flat_map(|module| self.modules[module].rules.keys()).map(String::as_str)).map(|(distance, other)| (distance, other.to_string()))
            });
            suggestion(error, other.as_ref().map(|(_, other)| other.as_str()))
        };
        let mut modules = vec![from];
        if let Some((stage, around)) = path.around.split_last() {
            let stage = Path { around: around.to_vec(), name: stage.clone() };
            let in_module = |module: usize| self.modules[module].rules.get(n).is_some_and(|rules| !rules.is_empty());
            match (self.find(&stage, &[Space::Stage], "stage"), self.module(&path.around, from)) {
                // Where the stage has no such rule, the module of that name is meant.
                (Ok(symbol), Ok(module)) if in_module(module) => {
                    if !self.rules.contains_key(&(symbol, n.clone())) {
                        modules = vec![module];
                    } else {
                        let error = Diagnostic::error(format!("`{}` is both a stage and a module with the rule `{n}`", stage.name.text), path.span(), "ambiguous");
                        return Err(error.note(format!("name the stage of the module, as in `{}.<stage>.{n}`", stage.name.text)));
                    }
                }
                (Ok(stage), _) => return self.rules.get(&(stage, n.clone())).copied().ok_or_else(unknown),
                (Err(_), Ok(module)) => modules = vec![module],
                (Err(error), Err(_)) => return Err(error),
            }
        } else if !self.modules[from].rules.contains_key(n) {
            modules = self.modules[from].uses.iter().map(|(_, used)| *used).collect();
        }

        let hits: Vec<usize> = modules.iter().filter_map(|&module| self.modules[module].rules.get(n)).flatten().copied().filter(|&rule| self.symbols[rule].module == from || self.symbols[rule].exported).collect();
        match hits.as_slice() {
            [rule] => Ok(*rule),
            [] => Err(unknown()),
            _ => Err(Diagnostic::error(format!("rule name `{n}` is used in several stages"), path.span(), "ambiguous").note(format!("write `fires(<stage>.{n})`"))),
        }
    }

    // How a report calls a symbol: with its module in front if another module has the same name.
    pub fn label(&self, symbol: usize) -> String {
        let Symbol { name, kind, module, .. } = &self.symbols[symbol];
        let space = kind.space().unwrap_or(Space::Value);

        if let Some((count, by_module)) = self.shared.get(&(space, name.clone()))
            && *count > 1
        {
            // With the name of its module; where another module of that name has one too, with the whole path of the module.
            let short = &self.modules[*module].name;
            let clash = by_module.get(short).is_some_and(|&count| count > 1);
            let prefix = if clash { &self.modules[*module].path } else { short };
            return format!("{prefix}.{name}");
        }

        name.clone()
    }

    // The symbol of the module that `around` names, where it is written.
    pub fn module_symbol(&self, around: &[Name]) -> Option<usize> {
        let from = self.module_at(around.first()?.span.start);
        self.module(around, from).ok().map(|module| self.modules[module].symbol)
    }

    // Everything a module can name without a path.
    pub fn visible(&self, from: usize) -> impl Iterator<Item = &Symbol> {
        let uses = &self.modules[from].uses;
        self.symbols.iter().filter(move |symbol| symbol.module == from || (symbol.exported && uses.iter().any(|(_, used)| *used == symbol.module)))
    }
}
