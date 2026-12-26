use std::collections::HashMap;

use crate::load::Loaded;
use crate::names::{Names, Space, Symbol, SymbolKind};
use crate::syntax::{
    Entry, ExpressionKind, ItemKind, Name, Parameter, Path, Piece, Reference, Span, Statement,
    Tree, TypeName, VariableKind, values_of,
};

#[derive(Debug)]
pub struct Occurrence {
    pub span: Span,
    pub symbol: usize,
    pub declaration: bool,
}

// Every declared name and every place it is used, over one loaded root.
pub struct Index {
    pub names: Names,
    // By where they start.
    pub occurrences: Vec<Occurrence>,
    pub keywords: Vec<Span>,
    // The places in `occurrences` of each symbol.
    by_symbol: HashMap<usize, Vec<usize>>,
    // Parameters and local consts around the part being looked through, and the ones in scope by name, innermost last.
    scope: Vec<usize>,
    in_scope: HashMap<String, Vec<usize>>,
}

// A part of the story still to look through.
enum Visit<'a> {
    Expression(usize),
    Statement(usize),
    Type(&'a Path),
    // The name is in scope from here on until `Leave` drops it again.
    Enter(&'a Name, SymbolKind),
    Leave(usize),
}

impl Index {
    pub fn new(loaded: &Loaded) -> Index {
        let mut index = Index {
            names: Names::new(loaded),
            occurrences: Vec::new(),
            keywords: loaded.keywords.clone(),
            by_symbol: HashMap::new(),
            scope: Vec::new(),
            in_scope: HashMap::new(),
        };
        let declarations = index
            .names
            .symbols
            .iter()
            .enumerate()
            .filter(|(_, symbol)| symbol.kind != SymbolKind::Module);
        index.occurrences = declarations
            .map(|(i, symbol)| Occurrence {
                span: symbol.span.clone(),
                symbol: i,
                declaration: true,
            })
            .collect();
        for item in loaded.items() {
            index.item(&item.kind, &loaded.tree);
        }

        index.occurrences.sort_by_key(|o| o.span.start);
        index.keywords.sort_by_key(|span| span.start);
        for (i, occurrence) in index.occurrences.iter().enumerate() {
            index
                .by_symbol
                .entry(occurrence.symbol)
                .or_default()
                .push(i);
        }

        index
    }

    // The occurrence under an offset; the end of a name still counts, so a cursor right after it works.
    // Names do not overlap, so the ones that can hold it are just before where the later ones start.
    pub fn at(&self, offset: usize) -> Option<&Occurrence> {
        let after = self.occurrences.partition_point(|o| o.span.start <= offset);
        self.occurrences[..after]
            .iter()
            .rev()
            .take_while(|o| o.span.end >= offset)
            .filter(|o| o.span.start <= offset)
            .last()
    }

    pub fn uses_of(&self, symbol: usize) -> impl Iterator<Item = &Occurrence> {
        self.by_symbol
            .get(&symbol)
            .into_iter()
            .flatten()
            .map(|&i| &self.occurrences[i])
    }

    // The symbols declared at a place.
    pub fn declared_at(&self, start: usize) -> impl Iterator<Item = usize> + '_ {
        let first = self.occurrences.partition_point(|o| o.span.start < start);
        self.occurrences[first..]
            .iter()
            .take_while(move |o| o.span.start == start)
            .filter(|o| o.declaration)
            .map(|o| o.symbol)
    }

    pub fn within(&self, span: &Span) -> &[Occurrence] {
        let start = self
            .occurrences
            .partition_point(|o| o.span.start < span.start);
        let end = self
            .occurrences
            .partition_point(|o| o.span.start < span.end);
        &self.occurrences[start..end]
    }

    fn found(&mut self, name: &Name, symbol: Option<usize>) {
        self.occurrences.extend(symbol.map(|symbol| Occurrence {
            span: name.span.clone(),
            symbol,
            declaration: false,
        }));
    }

    fn mention(&mut self, path: &Path, spaces: &[Space]) {
        self.found_module(&path.around);
        let symbol = self.names.look(path, spaces).ok().flatten();
        self.found(&path.name, symbol);
    }

    // The constants that the entries of an indexed declaration name.
    fn entries(&mut self, entries: &[Entry]) {
        for constant in entries.iter().flat_map(|entry| &entry.indices) {
            self.mention(constant, &[Space::Constant]);
        }
    }

    fn found_module(&mut self, around: &[Name]) {
        if let Some(last) = around.last() {
            let symbol = self.names.module_symbol(around);
            self.found(last, symbol);
        }
    }

    // A parameter or local const in scope wins over global names, innermost first.
    fn value(&mut self, path: &Path) {
        let local = path
            .alone()
            .and_then(|text| self.in_scope.get(text))
            .and_then(|symbols| symbols.last().copied());
        match local {
            Some(symbol) => self.found(&path.name, Some(symbol)),
            None => self.mention(path, &[Space::Value, Space::Constant]),
        }
    }

    fn rule(&mut self, reference: &Reference, inside: &mut Vec<Visit>) {
        let path = &reference.path;
        let symbol = self.names.find_rule(path).ok();
        if let Some((name, around)) = path.around.split_last() {
            let stage = Path {
                around: around.to_vec(),
                name: name.clone(),
            };
            // The name in front is the stage only where the rule is that stage's; elsewhere it is the module.
            match self.names.look(&stage, &[Space::Stage]) {
                Ok(Some(found)) if symbol.is_none_or(|rule| self.names.in_stage(found, rule)) => {
                    self.mention(&stage, &[Space::Stage])
                }
                _ => self.found_module(&path.around),
            }
        }

        self.found(&path.name, symbol);
        inside.extend(
            reference
                .arguments
                .iter()
                .map(|&argument| Visit::Expression(argument)),
        );
    }

    fn item(&mut self, item: &ItemKind, tree: &Tree) {
        match item {
            ItemKind::Import(path) => {
                let whole: Vec<Name> = path.around.iter().chain([&path.name]).cloned().collect();
                self.found_module(&whole);
            }
            ItemKind::Variable(declaration) => {
                for index in &declaration.indices {
                    self.mention(index, &[Space::Type]);
                }

                match &declaration.kind {
                    VariableKind::Int { min, max, .. } => {
                        self.visit(tree, [*min, *max].map(Visit::Expression))
                    }
                    VariableKind::Enum(type_name) => self.mention(type_name, &[Space::Type]),
                    VariableKind::Bool => {}
                }

                self.entries(&declaration.entries);
                self.visit(
                    tree,
                    values_of(declaration.initial, &declaration.entries).map(Visit::Expression),
                );
            }
            ItemKind::Const(declaration) => {
                for index in &declaration.indices {
                    self.mention(index, &[Space::Type]);
                }

                self.entries(&declaration.entries);
                let values =
                    values_of(declaration.body, &declaration.entries).map(Visit::Expression);
                self.visit(tree, type_of(&declaration.type_name).chain(values));
            }
            ItemKind::Function(declaration) => self.visit(
                tree,
                type_of(&declaration.type_name)
                    .chain(parameters(&declaration.parameters))
                    .chain(statements(&declaration.statements)),
            ),
            ItemKind::Start(path) => self.mention(path, &[Space::Stage]),
            ItemKind::Stage(_, rules) => {
                for rule in rules {
                    self.visit(tree, expressions(rule.limit.iter().chain(&rule.total)));
                    self.visit(
                        tree,
                        parameters(&rule.parameters)
                            .chain(expressions(&rule.condition))
                            .chain(statements(&rule.statements)),
                    );
                }
            }
            ItemKind::Ending(_, condition, block, _) => {
                self.visit(tree, expressions(condition).chain(statements(block)))
            }
            ItemKind::Assert(_, claim) => self.visit(tree, [Visit::Expression(*claim)]),
            ItemKind::Checkpoint(_, block) => self.visit(tree, statements(block)),
            ItemKind::Enum(..) => {}
        }
    }

    // Looks through parts in order, each followed by what it holds.
    fn visit<'a>(&mut self, tree: &'a Tree, first: impl IntoIterator<Item = Visit<'a>>) {
        let mut inside: Vec<Visit> = first.into_iter().collect();
        let mut left: Vec<Visit> = Vec::new();
        self.scope.clear();
        self.in_scope.clear();
        loop {
            left.extend(inside.drain(..).rev());
            let Some(visit) = left.pop() else {
                break;
            };

            let depth = self.scope.len();
            match visit {
                Visit::Type(path) => self.mention(path, &[Space::Type]),
                Visit::Enter(name, kind) => {
                    let module = self.names.module_at(name.span.start);
                    let symbol = self.names.add(Symbol {
                        name: name.text.clone(),
                        kind,
                        span: name.span.clone(),
                        module,
                        exported: false,
                    });
                    self.occurrences.push(Occurrence {
                        span: name.span.clone(),
                        symbol,
                        declaration: true,
                    });
                    self.scope.push(symbol);
                    self.in_scope
                        .entry(name.text.clone())
                        .or_default()
                        .push(symbol);
                }
                Visit::Leave(depth) => {
                    for symbol in self.scope.drain(depth..) {
                        if let Some(symbols) =
                            self.in_scope.get_mut(&self.names.symbols[symbol].name)
                        {
                            symbols.pop();
                        }
                    }
                }
                Visit::Expression(expression) => match &tree.expressions[expression].kind {
                    ExpressionKind::Integer(_) => {}
                    ExpressionKind::Name(reference) => {
                        if !reference.is_stage() {
                            self.value(&reference.path);
                        }

                        inside.extend(expressions(&reference.arguments));
                    }
                    ExpressionKind::Compare(operator, left, right) => {
                        match tree.stage_test(*operator, *left, *right) {
                            Some(Ok(stage)) => self.mention(stage, &[Space::Stage]),
                            _ => inside.extend([*left, *right].map(Visit::Expression)),
                        }
                    }
                    ExpressionKind::Arithmetic(_, left, right) => {
                        inside.extend([*left, *right].map(Visit::Expression))
                    }
                    ExpressionKind::Clamp(_, parts) => inside.extend(expressions(parts)),
                    ExpressionKind::And(parts) | ExpressionKind::Or(parts) => {
                        inside.extend(expressions(parts))
                    }
                    ExpressionKind::Negate(inner)
                    | ExpressionKind::Not(inner)
                    | ExpressionKind::Invariably(inner)
                    | ExpressionKind::Possibly(inner)
                    | ExpressionKind::Inevitably(inner) => {
                        inside.push(Visit::Expression(*inner));
                    }
                    ExpressionKind::Fold(_, parameter, body) => {
                        inside.extend(
                            parameters(std::slice::from_ref(parameter))
                                .chain([Visit::Expression(*body), Visit::Leave(depth)]),
                        );
                    }
                    ExpressionKind::Ends(reference) => {
                        if let Some(reference) = reference {
                            self.mention(&reference.path, &[Space::Ending]);
                        }
                    }
                    ExpressionKind::Fires(reference, then) => {
                        self.rule(reference, &mut inside);
                        inside.extend(then.map(Visit::Expression));
                    }
                },
                Visit::Statement(statement) => match &tree.statements[statement] {
                    Statement::Move(path) => self.mention(path, &[Space::Stage]),
                    Statement::Assign(target, _, value, _) => {
                        self.value(&target.path);
                        inside.extend(expressions(target.arguments.iter().chain([value])));
                    }
                    Statement::Foreach(parameter, body) => {
                        inside.extend(
                            parameters(std::slice::from_ref(parameter))
                                .chain(statements(body))
                                .chain([Visit::Leave(depth)]),
                        );
                    }
                    Statement::If(condition, then, otherwise) => {
                        inside.push(Visit::Expression(*condition));
                        for block in [then, otherwise] {
                            inside.extend(statements(block).chain([Visit::Leave(depth)]));
                        }
                    }
                    Statement::Print(pieces) => {
                        inside.extend(pieces.iter().filter_map(|piece| {
                            if let Piece::Value(value) = piece {
                                Some(Visit::Expression(*value))
                            } else {
                                None
                            }
                        }));
                    }
                    // Its own value cannot read it yet.
                    Statement::Local(declaration) => {
                        inside.extend(type_of(&declaration.type_name).chain([
                            Visit::Expression(declaration.body),
                            Visit::Enter(&declaration.name, SymbolKind::Local),
                        ]));
                    }
                    Statement::Return(value, _) => inside.push(Visit::Expression(*value)),
                },
            }
        }
    }
}

// The enum that a const or a function is declared with, if it is one.
fn type_of(type_name: &TypeName) -> impl Iterator<Item = Visit<'_>> {
    let path = if let TypeName::Enum(path) = type_name {
        Some(path)
    } else {
        None
    };
    path.into_iter().map(Visit::Type)
}

fn expressions<'a>(list: impl IntoIterator<Item = &'a usize>) -> impl Iterator<Item = Visit<'a>> {
    list.into_iter()
        .map(|&expression| Visit::Expression(expression))
}

fn statements(list: &[usize]) -> impl Iterator<Item = Visit<'_>> {
    list.iter().map(|&statement| Visit::Statement(statement))
}

fn parameters(list: &[Parameter]) -> impl Iterator<Item = Visit<'_>> {
    list.iter().flat_map(|parameter| {
        type_of(&parameter.type_name).chain([Visit::Enter(&parameter.name, SymbolKind::Parameter)])
    })
}
