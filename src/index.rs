use std::collections::HashMap;

use crate::parse::{Assertion, Assignment, ConstBody, Expression, Item, Name, Numeric, Parameter, Reference, Span, Statement, Term, Tree, VariableKind};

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

// A part of the story still to look through.
enum Visit<'a> {
    Expression(usize),
    Numeric(&'a Numeric),
    Statement(usize),
    Assertion(usize),
    // The parameters from here on are in scope until `Leave` drops them again.
    Enter(&'a [Parameter]),
    Leave(usize),
}

impl Index {
    pub fn build(items: &[Item], tree: &Tree, keywords: Vec<Span>) -> Index {
        let mut index = Index { keywords, ..Index::default() };
        for item in items {
            index.declare_item(item);
        }

        for item in items {
            index.use_item(item, tree);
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

    fn reference(&mut self, reference: &Reference, kinds: &[SymbolKind]) {
        if let Some(stage) = &reference.stage {
            self.mention(stage, &[SymbolKind::Stage]);
        }

        self.mention(&reference.name, kinds);
        for argument in &reference.arguments {
            self.mention(argument, &ARGUMENTS);
        }
    }

    fn use_item<'a>(&mut self, item: &'a Item, tree: &'a Tree) {
        match item {
            Item::Variable(declaration) => {
                if let VariableKind::Enum { type_name, .. } = &declaration.kind {
                    self.mention(type_name, &[SymbolKind::Enum]);
                }

                for t in &declaration.indices {
                    self.mention(t, &[SymbolKind::Enum]);
                }

                match &declaration.kind {
                    VariableKind::Int { min, max, initial, .. } => self.visit(tree, [min, max, initial].map(Visit::Numeric)),
                    VariableKind::Enum { initial, .. } => self.mention(initial, &[SymbolKind::Constant]),
                    VariableKind::Bool(initial) => self.visit(tree, [Visit::Expression(*initial)]),
                }
            }
            Item::Const(declaration) => {
                let body = match &declaration.body {
                    ConstBody::Condition(body) => Visit::Expression(*body),
                    ConstBody::Number(body) => Visit::Numeric(body),
                };
                self.visit(tree, [Visit::Enter(&declaration.parameters), body, Visit::Leave(0)]);
            }
            Item::Start(name) => self.mention(name, &[SymbolKind::Stage]),
            Item::Stage(_, rules) => {
                for rule in rules {
                    self.visit(tree, rule.limit.iter().chain(&rule.weight).map(Visit::Numeric));
                    let body = rule.condition.iter().map(|&c| Visit::Expression(c)).chain(rule.statements.iter().map(|&s| Visit::Statement(s)));
                    self.visit(tree, std::iter::once(Visit::Enter(&rule.parameters)).chain(body).chain([Visit::Leave(0)]));
                }
            }
            Item::Ending(_, condition, _) => self.visit(tree, condition.iter().map(|&c| Visit::Expression(c))),
            Item::Assert(_, assertion) => self.visit(tree, [Visit::Assertion(*assertion)]),
            Item::Checkpoint(_, statements) => self.visit(tree, statements.iter().map(|&s| Visit::Statement(s))),
            Item::Enum(..) | Item::Import(..) => {}
        }
    }

    // Looks through parts in order, each followed by what it holds.
    fn visit<'a>(&mut self, tree: &'a Tree, first: impl IntoIterator<Item = Visit<'a>>) {
        let mut inside: Vec<Visit> = first.into_iter().collect();
        let mut left: Vec<Visit> = Vec::new();
        loop {
            left.extend(inside.drain(..).rev());
            let Some(visit) = left.pop() else {
                break;
            };

            // A body with a parameter of its own.
            let depth = self.scope.len();
            let mut scoped = |parameter: &'a Parameter, body: &mut dyn Iterator<Item = Visit<'a>>| {
                inside.push(Visit::Enter(std::slice::from_ref(parameter)));
                inside.extend(body);
                inside.push(Visit::Leave(depth));
            };

            match visit {
                Visit::Enter(parameters) => {
                    for parameter in parameters {
                        let symbol = self.declare(&parameter.name, SymbolKind::Parameter, None);
                        self.scope.push(symbol);
                        self.mention(&parameter.type_name, &[SymbolKind::Enum]);
                    }
                }
                Visit::Leave(depth) => self.scope.truncate(depth),
                Visit::Numeric(numeric) => {
                    for (_, term) in &numeric.terms {
                        match term {
                            Term::Integer(_) => {}
                            Term::Name(reference) => self.reference(reference, &VALUES),
                            Term::Times(reference) => self.times(reference),
                            Term::Count(parameter, body) => scoped(parameter, &mut [Visit::Expression(*body)].into_iter()),
                            Term::Sum(parameter, body) => scoped(parameter, &mut [Visit::Numeric(&tree.numerics[*body])].into_iter()),
                        }
                    }
                }
                Visit::Expression(expression) => match &tree.expressions[expression] {
                    Expression::Atom(reference) => self.reference(reference, &VALUES),
                    Expression::Value(numeric) => inside.push(Visit::Numeric(numeric)),
                    Expression::Compare(left, _, right) => inside.extend([left, right].map(Visit::Numeric)),
                    Expression::Stage(_, name) => self.mention(name, &[SymbolKind::Stage]),
                    Expression::Not(inner) => inside.push(Visit::Expression(*inner)),
                    Expression::And(parts) | Expression::Or(parts) => inside.extend(parts.iter().map(|&part| Visit::Expression(part))),
                    Expression::Quantified(_, parameter, body) => scoped(parameter, &mut [Visit::Expression(*body)].into_iter()),
                },
                Visit::Assertion(assertion) => match &tree.assertions[assertion] {
                    Assertion::Always(condition) | Assertion::Sometimes(condition) => inside.push(Visit::Expression(*condition)),
                    Assertion::Reachable(reference) => self.mention(&reference.name, &[SymbolKind::Ending]),
                    Assertion::Fires(reference) => self.times(reference),
                    Assertion::Not(inner) => inside.push(Visit::Assertion(*inner)),
                    Assertion::And(parts) | Assertion::Or(parts) => inside.extend(parts.iter().map(|&part| Visit::Assertion(part))),
                },
                Visit::Statement(statement) => match &tree.statements[statement] {
                    Statement::Move(name) => self.mention(name, &[SymbolKind::Stage]),
                    Statement::Assign(reference, assignment, _) => {
                        self.reference(reference, &VALUES);
                        inside.push(match assignment {
                            Assignment::Set(value) => Visit::Expression(*value),
                            Assignment::Add(amount) => Visit::Numeric(amount),
                        });
                    }
                    Statement::For(parameter, body) => scoped(parameter, &mut body.iter().map(|&s| Visit::Statement(s))),
                    Statement::If(condition, then, otherwise) => {
                        inside.push(Visit::Expression(*condition));
                        inside.extend(then.iter().chain(otherwise).map(|&s| Visit::Statement(s)));
                    }
                },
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
}
