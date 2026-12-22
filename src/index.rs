use std::collections::HashMap;

use crate::parse::{Assertion, Assignment, ConstBody, Expression, Item, Name, Numeric, Parameter, Reference, Span, Statement, Term, VariableKind};

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum SymbolKind {
    Enum,
    Constant,
    Bool,
    // An `int` or enum-typed variable.
    Variable,
    ConstInt,
    ConstBool,
    Stage,
    Rule,
    Ending,
    Assertion,
    Checkpoint,
    Parameter,
}

impl SymbolKind {
    pub fn word(self) -> &'static str {
        match self {
            SymbolKind::Enum => "enum",
            SymbolKind::Constant => "constant",
            SymbolKind::Bool => "bool",
            SymbolKind::Variable => "variable",
            SymbolKind::ConstInt => "const int",
            SymbolKind::ConstBool => "const bool",
            SymbolKind::Stage => "stage",
            SymbolKind::Rule => "rule",
            SymbolKind::Ending => "ending",
            SymbolKind::Assertion => "assert",
            SymbolKind::Checkpoint => "checkpoint",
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

// Everything a name can mean where a value is expected; the grounder checks the type.
const VALUES: [SymbolKind; 6] = [SymbolKind::Bool, SymbolKind::Variable, SymbolKind::ConstBool, SymbolKind::ConstInt, SymbolKind::Parameter, SymbolKind::Constant];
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
            Item::Enum(name, constants) => {
                self.declare(name, SymbolKind::Enum, None);
                for constant in constants {
                    self.declare(constant, SymbolKind::Constant, None);
                }
            }
            Item::Variable(declaration) => {
                let kind = if matches!(declaration.kind, VariableKind::Bool(_)) { SymbolKind::Bool } else { SymbolKind::Variable };
                self.declare(&declaration.name, kind, None);
            }
            Item::Const(declaration) => {
                let kind = if matches!(declaration.body, ConstBody::Condition(_)) { SymbolKind::ConstBool } else { SymbolKind::ConstInt };
                self.declare(&declaration.name, kind, None);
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
            Item::Assert(name, _) => {
                self.declare(name, SymbolKind::Assertion, None);
            }
            Item::Checkpoint(name, _) => {
                self.declare(name, SymbolKind::Checkpoint, None);
            }
            Item::Start(_) | Item::Import(..) => {}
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
            self.mention(&parameter.type_name, &[SymbolKind::Enum]);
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
            Item::Variable(declaration) => {
                if let VariableKind::Enum { type_name, .. } = &declaration.kind {
                    self.mention(type_name, &[SymbolKind::Enum]);
                }

                for t in &declaration.indices {
                    self.mention(t, &[SymbolKind::Enum]);
                }

                match &declaration.kind {
                    VariableKind::Int { min, max, initial, .. } => {
                        for numeric in [min, max, initial] {
                            self.numeric(numeric);
                        }
                    }
                    VariableKind::Enum { initial, .. } => self.mention(initial, &[SymbolKind::Constant]),
                    VariableKind::Bool(initial) => self.expression(initial),
                }
            }
            Item::Const(declaration) => self.scoped(&declaration.parameters, |index| match &declaration.body {
                ConstBody::Condition(body) => index.expression(body),
                ConstBody::Number(body) => index.numeric(body),
            }),
            Item::Start(name) => self.mention(name, &[SymbolKind::Stage]),
            Item::Stage(_, rules) => {
                for rule in rules {
                    for numeric in rule.limit.iter().chain(&rule.weight) {
                        self.numeric(numeric);
                    }

                    self.scoped(&rule.parameters, |index| {
                        if let Some(condition) = &rule.condition {
                            index.expression(condition);
                        }

                        index.statements(&rule.statements);
                    });
                }
            }
            Item::Ending(_, Some(condition), _) => self.expression(condition),
            Item::Assert(_, assertion) => self.assertion(assertion),
            Item::Checkpoint(_, statements) => self.statements(statements),
            Item::Enum(..) | Item::Ending(_, None, _) | Item::Import(..) => {}
        }
    }

    fn assertion(&mut self, assertion: &Assertion) {
        match assertion {
            Assertion::Always(condition) | Assertion::Sometimes(condition) => self.expression(condition),
            Assertion::Reachable(reference) => self.mention(&reference.name, &[SymbolKind::Ending]),
            Assertion::Fires(reference) => self.times(reference),
            Assertion::Not(inner) => self.assertion(inner),
            Assertion::And(parts) | Assertion::Or(parts) => {
                for part in parts {
                    self.assertion(part);
                }
            }
        }
    }

    fn numeric(&mut self, numeric: &Numeric) {
        for (_, term) in &numeric.terms {
            match term {
                Term::Integer(_) => {}
                Term::Name(reference) => self.reference(reference, &VALUES),
                Term::Times(reference) => self.times(reference),
                Term::Count(parameter, body) => self.scoped(std::slice::from_ref(parameter), |index| index.expression(body)),
                Term::Sum(parameter, body) => self.scoped(std::slice::from_ref(parameter), |index| index.numeric(body)),
            }
        }
    }

    fn times(&mut self, reference: &Reference) {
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
            None => self.mention(&reference.name, &[SymbolKind::Rule, SymbolKind::Variable, SymbolKind::Bool]),
        }

        for argument in &reference.arguments {
            self.mention(argument, &ARGUMENTS);
        }
    }

    fn expression(&mut self, expression: &Expression) {
        match expression {
            Expression::Atom(reference) => self.reference(reference, &VALUES),
            Expression::Value(numeric) => self.numeric(numeric),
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

    fn statements(&mut self, statements: &[Statement]) {
        for statement in statements {
            match statement {
                Statement::Move(name) => self.mention(name, &[SymbolKind::Stage]),
                Statement::Assign(reference, assignment, _) => {
                    self.reference(reference, &VALUES);
                    match assignment {
                        Assignment::Set(value) => self.expression(value),
                        Assignment::Add(amount) => self.numeric(amount),
                    }
                }
                Statement::For(parameter, body) => self.scoped(std::slice::from_ref(parameter), |index| index.statements(body)),
                Statement::If(condition, then, otherwise) => {
                    self.expression(condition);
                    self.statements(then);
                    self.statements(otherwise);
                }
            }
        }
    }}
