use std::collections::HashMap;

use crate::parse::{Effect, Expression, Item, Name, Parameter, Reference, Span};

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum SymbolKind {
    Type,
    Constant,
    Flag,
    Value,
    Definition,
    Stage,
    Rule,
    Ending,
    Invariant,
    Scenario,
    Parameter,
}

impl SymbolKind {
    pub fn word(self) -> &'static str {
        match self {
            SymbolKind::Type => "type",
            SymbolKind::Constant => "constant",
            SymbolKind::Flag => "flag",
            SymbolKind::Value => "value",
            SymbolKind::Definition => "define",
            SymbolKind::Stage => "stage",
            SymbolKind::Rule => "rule",
            SymbolKind::Ending => "ending",
            SymbolKind::Invariant => "invariant",
            SymbolKind::Scenario => "scenario",
            SymbolKind::Parameter => "parameter",
        }
    }
}

#[derive(Debug)]
pub struct Symbol {
    pub name: String,
    pub kind: SymbolKind,
    pub span: Span,
    // The stage that holds a rule.
    pub container: Option<usize>,
}

#[derive(Debug)]
pub struct Occurrence {
    pub span: Span,
    pub symbol: usize,
    pub declaration: bool,
}

// Every declared name and every place it is used, over one loaded root.
#[derive(Debug, Default)]
pub struct Index {
    pub symbols: Vec<Symbol>,
    pub occurrences: Vec<Occurrence>,
    pub keywords: Vec<Span>,
    globals: HashMap<String, Vec<usize>>,
    scope: Vec<usize>,
}

const NAMES: [SymbolKind; 3] = [SymbolKind::Flag, SymbolKind::Value, SymbolKind::Definition];
const ARGUMENTS: [SymbolKind; 2] = [SymbolKind::Parameter, SymbolKind::Constant];

impl Index {
    pub fn build(items: &[Item], keywords: Vec<Span>) -> Index {
        let mut index = Index { keywords, ..Index::default() };
        for item in items {
            index.declare_item(item);
        }

        for item in items {
            index.use_item(item);
        }

        index.occurrences.sort_by_key(|o| o.span.start);
        index
    }

    // The occurrence under an offset; the end of a name still counts, so a cursor right after it works.
    pub fn at(&self, offset: usize) -> Option<&Occurrence> {
        self.occurrences.iter().find(|o| o.span.start <= offset && offset <= o.span.end)
    }

    pub fn uses_of(&self, symbol: usize) -> impl Iterator<Item = &Occurrence> {
        self.occurrences.iter().filter(move |o| o.symbol == symbol)
    }

    fn declare(&mut self, name: &Name, kind: SymbolKind, container: Option<usize>) -> usize {
        let symbol = self.symbols.len();
        self.symbols.push(Symbol { name: name.text.clone(), kind, span: name.span.clone(), container });
        self.occurrences.push(Occurrence { span: name.span.clone(), symbol, declaration: true });
        if kind != SymbolKind::Parameter {
            self.globals.entry(name.text.clone()).or_default().push(symbol);
        }

        symbol
    }

    fn declare_item(&mut self, item: &Item) {
        match item {
            Item::Type(name, constants) => {
                self.declare(name, SymbolKind::Type, None);
                for constant in constants {
                    self.declare(constant, SymbolKind::Constant, None);
                }
            }
            Item::Flag(name, _) => {
                self.declare(name, SymbolKind::Flag, None);
            }
            Item::Value(name, ..) => {
                self.declare(name, SymbolKind::Value, None);
            }
            Item::Define(name, ..) => {
                self.declare(name, SymbolKind::Definition, None);
            }
            Item::Stage(name, rules) => {
                let stage = self.declare(name, SymbolKind::Stage, None);
                for rule in rules {
                    self.declare(&rule.name, SymbolKind::Rule, Some(stage));
                }
            }
            Item::Ending(name, _) => {
                self.declare(name, SymbolKind::Ending, None);
            }
            Item::Invariant(name, _) => {
                self.declare(name, SymbolKind::Invariant, None);
            }
            Item::Scenario(name, _) => {
                self.declare(name, SymbolKind::Scenario, None);
            }
            Item::Start(_) | Item::Include(..) => {}
        }
    }

    // Parameters in scope win over global names, innermost first.
    fn resolve(&self, text: &str, kinds: &[SymbolKind]) -> Option<usize> {
        if kinds.contains(&SymbolKind::Parameter)
            && let Some(&symbol) = self.scope.iter().rev().find(|&&s| self.symbols[s].name == text)
        {
            return Some(symbol);
        }

        self.globals.get(text)?.iter().copied().find(|&s| kinds.contains(&self.symbols[s].kind))
    }

    fn mention(&mut self, name: &Name, kinds: &[SymbolKind]) {
        if let Some(symbol) = self.resolve(&name.text, kinds) {
            self.occurrences.push(Occurrence { span: name.span.clone(), symbol, declaration: false });
        }
    }

    fn enter(&mut self, parameter: &Parameter) {
        let symbol = self.declare(&parameter.name, SymbolKind::Parameter, None);
        self.scope.push(symbol);
        self.mention(&parameter.type_name, &[SymbolKind::Type]);
    }

    fn reference(&mut self, reference: &Reference, kinds: &[SymbolKind]) {
        if let Some(stage) = &reference.stage {
            self.mention(stage, &[SymbolKind::Stage]);
        }

        self.mention(&reference.name, kinds);
        for argument in &reference.arguments {
            self.mention(argument, &ARGUMENTS);
        }
    }

    fn use_item(&mut self, item: &Item) {
        match item {
            Item::Flag(_, types) | Item::Value(_, types, ..) => {
                for t in types {
                    self.mention(t, &[SymbolKind::Type]);
                }
            }
            Item::Start(name) => self.mention(name, &[SymbolKind::Stage]),
            Item::Stage(_, rules) => {
                for rule in rules {
                    let depth = self.scope.len();
                    for parameter in &rule.parameters {
                        self.enter(parameter);
                    }

                    if let Some(condition) = &rule.condition {
                        self.expression(condition);
                    }

                    for effect in &rule.effects {
                        self.effect(effect);
                    }

                    self.scope.truncate(depth);
                }
            }
            Item::Define(_, parameters, body) => {
                let depth = self.scope.len();
                for parameter in parameters {
                    self.enter(parameter);
                }

                self.expression(body);
                self.scope.truncate(depth);
            }
            Item::Ending(_, Some(condition)) | Item::Invariant(_, condition) => self.expression(condition),
            Item::Scenario(_, effects) => {
                for effect in effects {
                    self.effect(effect);
                }
            }
            Item::Type(..) | Item::Ending(_, None) | Item::Include(..) => {}
        }
    }

    fn expression(&mut self, expression: &Expression) {
        match expression {
            Expression::Atom(reference) | Expression::Compare(reference, ..) => self.reference(reference, &NAMES),
            Expression::Fired(reference, ..) => {
                let rule = reference.stage.as_ref().and_then(|stage| self.resolve(&stage.text, &[SymbolKind::Stage])).and_then(|stage| {
                    self.symbols.iter().position(|s| s.kind == SymbolKind::Rule && s.container == Some(stage) && s.name == reference.name.text)
                });

                if let Some(stage) = &reference.stage {
                    self.mention(stage, &[SymbolKind::Stage]);
                }

                match rule {
                    Some(symbol) => self.occurrences.push(Occurrence { span: reference.name.span.clone(), symbol, declaration: false }),
                    None => self.mention(&reference.name, &[SymbolKind::Rule, SymbolKind::Value, SymbolKind::Flag]),
                }

                for argument in &reference.arguments {
                    self.mention(argument, &ARGUMENTS);
                }
            }
            Expression::Same(a, _, b) => {
                self.mention(a, &ARGUMENTS);
                self.mention(b, &ARGUMENTS);
            }
            Expression::Not(inner) => self.expression(inner),
            Expression::And(parts) | Expression::Or(parts) => {
                for part in parts {
                    self.expression(part);
                }
            }
            Expression::Quantified(_, parameter, body) => {
                let depth = self.scope.len();
                self.enter(parameter);
                self.expression(body);
                self.scope.truncate(depth);
            }
        }
    }

    fn effect(&mut self, effect: &Effect) {
        match effect {
            Effect::Goto(name) => self.mention(name, &[SymbolKind::Stage]),
            Effect::Variable(reference, ..) => self.reference(reference, &NAMES),
            Effect::All(parameter, inner) => {
                let depth = self.scope.len();
                self.enter(parameter);
                self.effect(inner);
                self.scope.truncate(depth);
            }
        }
    }
}
