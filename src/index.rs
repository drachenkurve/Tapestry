use std::collections::HashMap;

use crate::parse::{Effect, EffectKind, Expression, Item, Name, Numeric, Parameter, Reference, Span, Term};

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum SymbolKind {
    Type,
    Constant,
    Flag,
    Value,
    Number,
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
            SymbolKind::Number => "number",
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

const CONDITIONS: [SymbolKind; 3] = [SymbolKind::Flag, SymbolKind::Value, SymbolKind::Definition];
const NUMBERS: [SymbolKind; 5] = [SymbolKind::Value, SymbolKind::Flag, SymbolKind::Number, SymbolKind::Parameter, SymbolKind::Constant];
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
            Item::Flag(name, ..) => {
                self.declare(name, SymbolKind::Flag, None);
            }
            Item::Value(declaration) => {
                self.declare(&declaration.name, SymbolKind::Value, None);
            }
            Item::Number(name, _) => {
                self.declare(name, SymbolKind::Number, None);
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
            Item::Ending(name, ..) => {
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

    // Declares a parameter for the duration of `body`.
    fn scoped(&mut self, parameters: &[Parameter], body: impl FnOnce(&mut Self)) {
        let depth = self.scope.len();
        for parameter in parameters {
            let symbol = self.declare(&parameter.name, SymbolKind::Parameter, None);
            self.scope.push(symbol);
            self.mention(&parameter.type_name, &[SymbolKind::Type]);
        }

        body(self);
        self.scope.truncate(depth);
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
            Item::Flag(_, types, _) => {
                for t in types {
                    self.mention(t, &[SymbolKind::Type]);
                }
            }
            Item::Value(declaration) => {
                for t in &declaration.types {
                    self.mention(t, &[SymbolKind::Type]);
                }

                for numeric in [&declaration.min, &declaration.max, &declaration.initial] {
                    self.numeric(numeric);
                }
            }
            Item::Number(_, numeric) => self.numeric(numeric),
            Item::Start(name) => self.mention(name, &[SymbolKind::Stage]),
            Item::Stage(_, rules) => {
                for rule in rules {
                    self.scoped(&rule.parameters, |index| {
                        if let Some(condition) = &rule.condition {
                            index.expression(condition);
                        }

                        for effect in &rule.effects {
                            index.effect(effect);
                        }
                    });
                }
            }
            Item::Define(_, parameters, body) => self.scoped(parameters, |index| index.expression(body)),
            Item::Ending(_, Some(condition), _) | Item::Invariant(_, condition) => self.expression(condition),
            Item::Scenario(_, effects) => {
                for effect in effects {
                    self.effect(effect);
                }
            }
            Item::Type(..) | Item::Ending(_, None, _) | Item::Include(..) => {}
        }
    }

    fn numeric(&mut self, numeric: &Numeric) {
        for (_, term) in &numeric.terms {
            match term {
                Term::Integer(_) => {}
                Term::Name(reference) => self.reference(reference, &NUMBERS),
                Term::Fired(reference) => self.fired(reference),
                Term::Count(parameter, body) => self.scoped(std::slice::from_ref(parameter), |index| index.expression(body)),
                Term::Sum(parameter, reference) => self.scoped(std::slice::from_ref(parameter), |index| index.reference(reference, &NUMBERS)),
            }
        }
    }

    fn fired(&mut self, reference: &Reference) {
        let rule = reference
            .stage
            .as_ref()
            .and_then(|stage| self.resolve(&stage.text, &[SymbolKind::Stage]))
            .and_then(|stage| self.symbols.iter().position(|s| s.kind == SymbolKind::Rule && s.container == Some(stage) && s.name == reference.name.text));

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

    fn expression(&mut self, expression: &Expression) {
        match expression {
            Expression::Atom(reference) => self.reference(reference, &CONDITIONS),
            Expression::Compare(left, _, right) => {
                self.numeric(left);
                self.numeric(right);
            }
            Expression::Stage(_, name) => self.mention(name, &[SymbolKind::Stage]),
            Expression::Not(inner) => self.expression(inner),
            Expression::And(parts) | Expression::Or(parts) => {
                for part in parts {
                    self.expression(part);
                }
            }
            Expression::Quantified(_, parameter, body) => self.scoped(std::slice::from_ref(parameter), |index| index.expression(body)),
        }
    }

    fn effect(&mut self, effect: &Effect) {
        match effect {
            Effect::Goto(name) => self.mention(name, &[SymbolKind::Stage]),
            Effect::Variable(reference, kind, _) => {
                self.reference(reference, &CONDITIONS);
                if let EffectKind::Add(numeric) | EffectKind::Subtract(numeric) | EffectKind::Set(numeric) = kind {
                    self.numeric(numeric);
                }
            }
            Effect::All(parameter, inner) => self.scoped(std::slice::from_ref(parameter), |index| index.effect(inner)),
            Effect::If(condition, then, otherwise) => {
                self.expression(condition);
                for effect in then.iter().chain(otherwise) {
                    self.effect(effect);
                }
            }
        }
    }
}
