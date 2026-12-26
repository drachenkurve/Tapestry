use std::collections::HashMap;
use std::sync::Mutex;

use crate::diagnostic::Diagnostic;
use crate::load::Loaded;
use crate::syntax::{ItemKind, Name, Path, Span, VariableKind};

mod find;
mod suggest;

use suggest::*;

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
}
