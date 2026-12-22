use std::ops::Range;

use crate::diagnostic::Diagnostic;
use crate::lexer::{Token, TokenKind, describe};

pub type Span = Range<usize>;

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Operator {
    Equal,
    NotEqual,
    GreaterOrEqual,
    LessOrEqual,
    Greater,
    Less,
}

impl Operator {
    pub fn evaluate(self, a: i64, b: i64) -> bool {
        match self {
            Operator::Equal => a == b,
            Operator::NotEqual => a != b,
            Operator::GreaterOrEqual => a >= b,
            Operator::LessOrEqual => a <= b,
            Operator::Greater => a > b,
            Operator::Less => a < b,
        }
    }

    // The operator that says the same with the two sides swapped.
    pub fn mirrored(self) -> Self {
        match self {
            Operator::Equal | Operator::NotEqual => self,
            Operator::GreaterOrEqual => Operator::LessOrEqual,
            Operator::LessOrEqual => Operator::GreaterOrEqual,
            Operator::Greater => Operator::Less,
            Operator::Less => Operator::Greater,
        }
    }
}

#[derive(Debug, Clone)]
pub struct Name {
    pub text: String,
    pub span: Span,
}

// `name`, `name[a, b]` for an indexed variable, `name(a, b)` for a const or a rule, and `stage::rule` inside `times` and `fires`.
#[derive(Debug, Clone)]
pub struct Reference {
    pub stage: Option<Name>,
    pub name: Name,
    pub arguments: Vec<Name>,
    // The arguments were written in `[ ]`.
    pub indexed: bool,
    pub span: Span,
}

impl Reference {
    // The built-in `stage`: the stage the play is in, available everywhere like `this` in C++.
    pub fn is_stage(&self) -> bool {
        self.stage.is_none() && self.name.text == STAGE
    }
}

// `동료 x`: a parameter of a rule or const, or the variable of `all`, `any`, `count`, `sum` and `for`.
#[derive(Debug, Clone)]
pub struct Parameter {
    pub type_name: Name,
    pub name: Name,
}

// One addend of a numeric expression.
#[derive(Debug, Clone)]
pub enum Term {
    Integer(i64),
    // A variable, a const, or an enum constant or parameter; grounding checks the types.
    Name(Reference),
    Times(Reference),
    // The body is an expression of the tree.
    Count(Parameter, usize),
    // The body is a numeric of the tree.
    Sum(Parameter, usize),
}

// Terms added or subtracted left to right: `돈 + 2 - 월세`.
#[derive(Debug, Clone)]
pub struct Numeric {
    pub terms: Vec<(i64, Term)>,
    pub span: Span,
}

impl Numeric {
    // The single name this numeric is made of, if it is nothing else.
    pub fn as_name(&self) -> Option<&Reference> {
        match self.terms.as_slice() {
            [(1, Term::Name(reference))] => Some(reference),
            _ => None,
        }
    }
}

// Everything that can hold more of itself, each part named by its place here.
// Parts in place of boxes: nothing that walks, copies or drops a story has to recurse, however deep it nests.
#[derive(Debug, Default)]
pub struct Tree {
    pub expressions: Vec<Expression>,
    pub numerics: Vec<Numeric>,
    pub statements: Vec<Statement>,
    pub assertions: Vec<Assertion>,
}

#[derive(Debug, Clone)]
pub enum Expression {
    // A single name, which grounding reads as whatever it was declared as.
    Atom(Reference),
    // A numeric expression that is more than a single name, such as `캡 + 3`.
    Value(Numeric),
    Compare(Numeric, Operator, Numeric),
    Stage(bool, Name),
    Not(usize),
    And(Vec<usize>),
    Or(Vec<usize>),
    Quantified(bool, Parameter, usize),
}

#[derive(Debug, Clone)]
pub enum Assignment {
    // `x = value`: a bool, an int or an enum constant.
    Set(usize),
    // `x += n`, or `x -= n`, which the parser turns into adding `-n`.
    Add(Numeric),
}

#[derive(Debug, Clone)]
pub enum Statement {
    // `stage = name;`: the play goes on in that stage; the statements after it still run.
    Move(Name),
    Assign(Reference, Assignment, Span),
    If(usize, Vec<usize>, Vec<usize>),
    // `for (T x) { ... }`: the block once per constant.
    For(Parameter, Vec<usize>),
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum RuleKind {
    Normal,
    // Fires only when no ordinary rule of the stage applies.
    Default,
    // A choice the player can also decline; either way it is decided once.
    Offer,
}

#[derive(Debug, Clone)]
pub struct Rule {
    pub name: Name,
    pub parameters: Vec<Parameter>,
    // Fires at most this many times.
    pub limit: Option<Numeric>,
    pub weight: Option<Numeric>,
    pub kind: RuleKind,
    pub condition: Option<usize>,
    pub statements: Vec<usize>,
}

// A variable's type together with its start value.
#[derive(Debug, Clone)]
pub enum VariableKind {
    Bool(usize),
    Int { min: Numeric, max: Numeric, initial: Numeric, clamp: bool },
    // `동료 동행 = 도그미트;`: the enum's name and one of its constants.
    Enum { type_name: Name, initial: Name },
}

// `bool 떠남[동료] = false;`, `clamp int(0..30) 캡 = 5;` or `동료 동행 = 도그미트;`.
#[derive(Debug, Clone)]
pub struct VariableDeclaration {
    pub name: Name,
    pub indices: Vec<Name>,
    pub kind: VariableKind,
    pub initial_span: Span,
}

// The body decides the type: `const bool` has a condition, `const int` a number.
#[derive(Debug, Clone)]
pub enum ConstBody {
    Condition(usize),
    Number(Numeric),
}

// `const int 월세 = 3;` or `const bool 친함(동료 x) = 호감[x] >= 2;`.
#[derive(Debug, Clone)]
pub struct ConstDeclaration {
    pub name: Name,
    pub parameters: Vec<Parameter>,
    pub body: ConstBody,
}

#[derive(Debug, Clone)]
pub enum Item {
    Enum(Name, Vec<Name>),
    Variable(VariableDeclaration),
    Const(ConstDeclaration),
    Start(Name),
    Stage(Name, Vec<Rule>),
    // The parts are the top-level `&&` pieces with their spans, used to explain an unreachable ending.
    Ending(Name, Option<usize>, Vec<(Span, usize)>),
    Assert(Name, usize),
    Checkpoint(Name, Vec<usize>),
    Import(String, Span),
}

// A claim about the whole search, checked after it ends.
#[derive(Debug, Clone)]
pub enum Assertion {
    // The condition holds in every reachable state.
    Always(usize),
    // Some state reached from `start` satisfies the condition.
    Sometimes(usize),
    // Some play from `start` ends in this ending.
    Reachable(Reference),
    // Some play from `start` fires this rule.
    Fires(Reference),
    Not(usize),
    And(Vec<usize>),
    Or(Vec<usize>),
}

// Which type a variable declaration starts with.
enum Declared {
    Bool,
    Int { min: Numeric, max: Numeric, clamp: bool },
    Enum(Name),
}

// Items, whose parts go in `tree`, plus the spans of every word that was read as a keyword, for highlighting.
pub fn parse(tokens: Vec<Token>, tree: &mut Tree) -> Result<(Vec<Item>, Vec<Span>), Diagnostic> {
    let mut parser = Parser { tokens, position: 0, keywords: Vec::new(), tree };
    let items = parser.file()?;
    Ok((items, parser.keywords))
}

const DECLARATION_WORDS: [&str; 11] = ["import", "enum", "bool", "int", "clamp", "const", "start", "stage", "ending", "assert", "checkpoint"];

const DECLARATIONS: &str = "`import`, `enum`, `bool`, `int`, `clamp int`, an enum name, `const`, `start`, `stage`, `ending`, `assert` or `checkpoint`";

// The one reserved word.
pub const STAGE: &str = "stage";

struct Parser<'t> {
    tokens: Vec<Token>,
    position: usize,
    keywords: Vec<Span>,
    tree: &'t mut Tree,
}

// A part of an expression to read.
enum Goal {
    // `a && b || c`.
    Expression,
    // An operand with an optional comparison.
    Comparison,
    // What `!`, `all`, `any` and `count` apply to: one name, number or `( )`, with more of them in front if need be.
    // It ends before any `+` or comparison.
    Operand,
    // `a + b - 3`.
    Numeric,
    // One term as a numeric of its own.
    Single,
    // This many times one term, which may have a `-` in front.
    Term(i64),
}

// A part that was read.
enum Part {
    // With its top-level `&&` parts and their spans, when there is no `||`.
    Expression(usize, Vec<(Span, usize)>),
    Numeric(Numeric),
    // A parenthesized numeric gives all of its terms.
    Terms(Vec<(i64, Term)>),
}

// A part that was started and waits for one inside it.
enum Open {
    Expression { alternatives: Vec<usize>, parts: Vec<(Span, usize)>, start: usize },
    // The operand a comparison may start with.
    First { start: usize },
    Comparison { start: usize, left: Option<(Numeric, Operator)> },
    Not,
    Quantified(bool, Parameter),
    Parentheses,
    // A numeric that is an operand.
    Plain,
    Numeric { start: usize, terms: Vec<(i64, Term)>, sign: i64 },
    Single { start: usize },
    NumericParentheses(i64),
    Count(i64, Parameter),
    Sum(i64, Parameter),
}

enum Next {
    Read(Goal),
    Done(Part),
}

// A block that was started, for the statement it belongs to.
enum Block {
    Whole,
    For(Parameter),
    Then(usize),
    Else(usize, Vec<usize>),
    // `else if`: the statement that follows is all there is in the block.
    ElseIf(usize, Vec<usize>),
}

impl Parser<'_> {
    fn peek(&self) -> &TokenKind {
        &self.tokens[self.position].kind
    }

    fn peek_ahead(&self, n: usize) -> &TokenKind {
        &self.tokens[(self.position + n).min(self.tokens.len() - 1)].kind
    }

    fn span(&self) -> Span {
        self.tokens[self.position].span.clone()
    }

    fn previous_end(&self) -> usize {
        self.tokens[self.position.saturating_sub(1)].span.end
    }

    fn advance(&mut self) -> Token {
        let token = self.tokens[self.position].clone();
        if self.position + 1 < self.tokens.len() {
            self.position += 1;
        }

        token
    }

    fn is_symbol_at(&self, n: usize, symbol: &str) -> bool {
        matches!(self.peek_ahead(n), TokenKind::Symbol(s) if *s == symbol)
    }

    fn is_symbol(&self, symbol: &str) -> bool {
        self.is_symbol_at(0, symbol)
    }

    fn is_word_at(&self, n: usize, word: &str) -> bool {
        matches!(self.peek_ahead(n), TokenKind::Word(w) if w == word)
    }

    fn is_name_at(&self, n: usize) -> bool {
        matches!(self.peek_ahead(n), TokenKind::Word(_))
    }

    fn eat_symbol(&mut self, symbol: &str) -> bool {
        let hit = self.is_symbol(symbol);
        if hit {
            self.advance();
        }

        hit
    }

    // Every keyword but `stage` is contextual: the word here is that keyword only where what follows fits its grammar.
    // Otherwise it is a name, so such a keyword can also name a variable, a stage or a rule.
    fn is_keyword(&self, word: &str) -> bool {
        if !self.is_word_at(0, word) {
            return false;
        }

        match word {
            "all" | "any" | "count" | "sum" | "for" => self.is_symbol_at(1, "(") && self.is_name_at(2) && self.is_name_at(3) && self.is_symbol_at(4, ")"),
            "if" | "times" => self.is_symbol_at(1, "("),
            "default" | "offer" => self.is_word_at(1, "rule"),
            // The rest only appear where no name could: `rule`, `limit`, `weight`, `requires`, `else` and the assert words.
            _ => true,
        }
    }

    // Records a hit for highlighting.
    fn eat_keyword(&mut self, word: &str) -> bool {
        let hit = self.is_keyword(word);
        if hit {
            self.keyword();
        }

        hit
    }

    fn keyword(&mut self) {
        let span = self.advance().span;
        self.keywords.push(span);
    }

    fn unexpected(&self, wanted: &str) -> Diagnostic {
        Diagnostic::error(format!("expected {wanted}, found {}", describe(self.peek())), self.span(), "here")
    }

    fn expect_symbol(&mut self, symbol: &str) -> Result<(), Diagnostic> {
        if self.eat_symbol(symbol) {
            return Ok(());
        }

        Err(self.unexpected(&format!("`{symbol}`")))
    }

    fn name(&mut self) -> Result<Name, Diagnostic> {
        if self.is_word_at(0, STAGE) {
            return Err(Diagnostic::error("`stage` is the current stage and cannot be a name here", self.span(), "reserved")
                .note("read it with `stage == <name>` and change it with `stage = <name>;`"));
        }

        self.word()
    }

    // A name, or `stage` for the current stage.
    fn word(&mut self) -> Result<Name, Diagnostic> {
        if let TokenKind::Word(text) = self.peek() {
            let text = text.clone();
            let span = self.span();
            self.advance();
            return Ok(Name { text, span });
        }

        Err(self.unexpected("a name"))
    }

    // Comma list up to the closing symbol, after the opening one was eaten.
    fn list<T>(&mut self, close: &str, mut item: impl FnMut(&mut Self) -> Result<T, Diagnostic>) -> Result<Vec<T>, Diagnostic> {
        let mut out = vec![item(self)?];
        while self.eat_symbol(",") {
            out.push(item(self)?);
        }

        self.expect_symbol(close)?;
        Ok(out)
    }

    // `동료 x`.
    fn parameter(&mut self) -> Result<Parameter, Diagnostic> {
        let type_name = self.name()?;
        let name = self.name()?;
        Ok(Parameter { type_name, name })
    }

    // `word(T x)` after `is_keyword(word)` was checked.
    fn binder(&mut self) -> Result<Parameter, Diagnostic> {
        self.keyword();
        self.advance();
        let parameter = self.parameter()?;
        self.expect_symbol(")")?;
        Ok(parameter)
    }

    fn optional_parameters(&mut self) -> Result<Vec<Parameter>, Diagnostic> {
        if self.eat_symbol("(") {
            return self.list(")", Self::parameter);
        }

        Ok(Vec::new())
    }

    fn reference(&mut self) -> Result<Reference, Diagnostic> {
        let start = self.span().start;
        if self.is_word_at(0, STAGE) {
            self.keywords.push(self.span());
            let name = self.word()?;
            return Ok(Reference { stage: None, span: name.span.clone(), name, arguments: Vec::new(), indexed: false });
        }

        let first = self.name()?;
        let (stage, name) = if self.is_symbol("::") && self.is_name_at(1) {
            self.advance();
            (Some(first), self.name()?)
        } else {
            (None, first)
        };

        let (arguments, indexed) = if self.eat_symbol("[") {
            (self.list("]", Self::name)?, true)
        } else if self.eat_symbol("(") {
            (self.list(")", Self::name)?, false)
        } else {
            (Vec::new(), false)
        };

        Ok(Reference { stage, name, arguments, indexed, span: start..self.previous_end() })
    }

    fn semicolon(&mut self) -> Result<(), Diagnostic> {
        self.expect_symbol(";")
    }

    // `= value`, required on every variable and const.
    fn initializer(&mut self, name: &Name, example: &str) -> Result<(), Diagnostic> {
        if self.eat_symbol("=") {
            return Ok(());
        }

        Err(Diagnostic::error(format!("start value of `{}` is required", name.text), self.span(), "expected `=` here").note(format!("for example `{example}`")))
    }

    fn file(&mut self) -> Result<Vec<Item>, Diagnostic> {
        let mut items = Vec::new();
        loop {
            let token = self.advance();
            let word = match &token.kind {
                TokenKind::End => break,
                TokenKind::Word(word) => word.as_str(),
                _ => "",
            };

            if DECLARATION_WORDS.contains(&word) {
                self.keywords.push(token.span.clone());
            }

            let item = match word {
                "import" => {
                    let TokenKind::Quoted(path) = self.peek().clone() else {
                        return Err(self.unexpected("a quoted file path"));
                    };

                    let span = self.advance().span;
                    self.semicolon()?;
                    Item::Import(path, span)
                }
                "enum" => {
                    let name = self.name()?;
                    self.expect_symbol("{")?;
                    let mut constants = vec![self.name()?];
                    while self.eat_symbol(",") && !self.is_symbol("}") {
                        constants.push(self.name()?);
                    }

                    self.expect_symbol("}")?;
                    Item::Enum(name, constants)
                }
                "bool" => Item::Variable(self.variable(Declared::Bool)?),
                "int" | "clamp" => {
                    let clamp = word == "clamp";
                    if clamp && !self.eat_keyword("int") {
                        return Err(self.unexpected("`int` after `clamp`"));
                    }

                    self.expect_symbol("(")?;
                    let min = self.numeric()?;
                    self.expect_symbol("..")?;
                    let max = self.numeric()?;
                    self.expect_symbol(")")?;
                    Item::Variable(self.variable(Declared::Int { min, max, clamp })?)
                }
                "const" => Item::Const(self.constant()?),
                "start" => {
                    let name = self.name()?;
                    self.semicolon()?;
                    Item::Start(name)
                }
                "stage" => {
                    let name = self.name()?;
                    self.expect_symbol("{")?;
                    let mut rules = Vec::new();
                    while !self.eat_symbol("}") {
                        let mut kind = RuleKind::Normal;
                        for (word, k) in [("default", RuleKind::Default), ("offer", RuleKind::Offer)] {
                            if self.eat_keyword(word) {
                                kind = k;
                            }
                        }

                        if !self.eat_keyword("rule") {
                            return Err(self.unexpected("`rule`, `default rule`, `offer rule` or `}`"));
                        }

                        rules.push(self.rule(kind)?);
                    }

                    Item::Stage(name, rules)
                }
                "ending" => {
                    let name = self.name()?;
                    let item = if self.eat_keyword("requires") {
                        let (condition, parts) = self.expression_with_parts()?;
                        Item::Ending(name, Some(condition), parts)
                    } else {
                        Item::Ending(name, None, Vec::new())
                    };

                    self.semicolon()?;
                    item
                }
                "assert" => {
                    let name = self.name()?;
                    self.expect_symbol(":")?;
                    let assertion = self.assertion()?;
                    self.semicolon()?;
                    Item::Assert(name, assertion)
                }
                "checkpoint" => {
                    let name = self.name()?;
                    Item::Checkpoint(name, self.block()?)
                }
                // `동료 동행 = 도그미트;`: a declaration that starts with an enum name.
                _ if matches!(token.kind, TokenKind::Word(_)) && self.is_name_at(0) => {
                    let type_name = Name { text: word.to_string(), span: token.span.clone() };
                    Item::Variable(self.variable(Declared::Enum(type_name))?)
                }
                _ => {
                    return Err(Diagnostic::error(format!("expected a declaration, found {}", describe(&token.kind)), token.span, "here")
                        .note(format!("declarations start with {DECLARATIONS}")));
                }
            };

            items.push(item);
        }

        Ok(items)
    }

    // The rest of a variable declaration, after its type.
    fn variable(&mut self, declared: Declared) -> Result<VariableDeclaration, Diagnostic> {
        let name = self.name()?;
        let indices = if self.eat_symbol("[") { self.list("]", Self::name)? } else { Vec::new() };
        let example = match &declared {
            Declared::Bool => format!("bool {} = false;", name.text),
            Declared::Int { .. } => format!("int(0..10) {} = 0;", name.text),
            Declared::Enum(type_name) => format!("{} {} = <constant>;", type_name.text, name.text),
        };

        self.initializer(&name, &example)?;
        let start = self.span().start;
        let (kind, initial_span) = match declared {
            Declared::Bool => {
                if self.is_word_at(0, "true") || self.is_word_at(0, "false") {
                    self.keywords.push(self.span());
                }

                (VariableKind::Bool(self.expression()?), start..self.previous_end())
            }
            Declared::Int { min, max, clamp } => (VariableKind::Int { min, max, initial: self.numeric()?, clamp }, start..self.previous_end()),
            Declared::Enum(type_name) => (VariableKind::Enum { type_name, initial: self.name()? }, start..self.previous_end()),
        };

        self.semicolon()?;
        Ok(VariableDeclaration { name, indices, kind, initial_span })
    }

    // `const bool name(T x) = condition;` or `const int name = numeric;`.
    fn constant(&mut self) -> Result<ConstDeclaration, Diagnostic> {
        let is_bool = self.eat_keyword("bool");
        if !is_bool && !self.eat_keyword("int") {
            return Err(self.unexpected("`bool` or `int` after `const`"));
        }

        let name = self.name()?;
        let parameters = self.optional_parameters()?;
        let example = if is_bool { format!("const bool {} = x && y;", name.text) } else { format!("const int {} = 3;", name.text) };
        self.initializer(&name, &example)?;
        let body = if is_bool { ConstBody::Condition(self.expression()?) } else { ConstBody::Number(self.numeric()?) };
        self.semicolon()?;
        Ok(ConstDeclaration { name, parameters, body })
    }

    // `rule name(T x) limit N weight N requires condition { statements }`.
    fn rule(&mut self, kind: RuleKind) -> Result<Rule, Diagnostic> {
        let name = self.name()?;
        let parameters = self.optional_parameters()?;
        let (mut limit, mut weight) = (None, None);
        loop {
            if self.is_keyword("limit") && limit.is_none() {
                self.keyword();
                limit = Some(self.numeric()?);
            } else if self.is_keyword("weight") && weight.is_none() {
                self.keyword();
                weight = Some(self.numeric()?);
            } else {
                break;
            }
        }

        let condition = if self.eat_keyword("requires") { Some(self.expression()?) } else { None };
        let statements = self.block()?;
        Ok(Rule { name, parameters, limit, weight, kind, condition, statements })
    }

    // `{ statement; ... }`, possibly empty.
    fn block(&mut self) -> Result<Vec<usize>, Diagnostic> {
        self.expect_symbol("{")?;
        let mut open = vec![(Block::Whole, Vec::new())];
        while let Some((block, statements)) = open.last_mut() {
            if matches!(self.peek(), TokenKind::End) {
                return Err(self.unexpected("`}`"));
            }

            if !self.eat_symbol("}") {
                if self.is_keyword("if") {
                    let condition = self.if_condition()?;
                    open.push((Block::Then(condition), Vec::new()));
                } else if self.is_keyword("for") {
                    let parameter = self.binder()?;
                    self.expect_symbol("{")?;
                    open.push((Block::For(parameter), Vec::new()));
                } else {
                    let statement = self.simple_statement()?;
                    statements.push(self.add_statement(statement));
                }

                continue;
            }

            let (block, inside) = (std::mem::replace(block, Block::Whole), std::mem::take(statements));
            open.pop();
            let statement = match block {
                Block::Whole => return Ok(inside),
                Block::For(parameter) => Statement::For(parameter, inside),
                Block::Then(condition) if self.eat_keyword("else") => {
                    if self.is_keyword("if") {
                        open.push((Block::ElseIf(condition, inside), Vec::new()));
                        let condition = self.if_condition()?;
                        open.push((Block::Then(condition), Vec::new()));
                    } else {
                        self.expect_symbol("{")?;
                        open.push((Block::Else(condition, inside), Vec::new()));
                    }

                    continue;
                }
                Block::Then(condition) => Statement::If(condition, inside, Vec::new()),
                Block::Else(condition, then) => Statement::If(condition, then, inside),
                Block::ElseIf(..) => unreachable!("an `else if` ends with the statement after it"),
            };

            let mut statement = self.add_statement(statement);
            while let Some((Block::ElseIf(condition, then), _)) = open.last_mut() {
                let whole = Statement::If(*condition, std::mem::take(then), vec![statement]);
                statement = self.add_statement(whole);
                open.pop();
            }

            if let Some((_, statements)) = open.last_mut() {
                statements.push(statement);
            }
        }

        unreachable!("the whole block is returned when it closes")
    }

    // `if (condition) {`.
    fn if_condition(&mut self) -> Result<usize, Diagnostic> {
        self.keyword();
        self.expect_symbol("(")?;
        let condition = self.expression()?;
        self.expect_symbol(")")?;
        self.expect_symbol("{")?;
        Ok(condition)
    }

    fn add_statement(&mut self, statement: Statement) -> usize {
        self.tree.statements.push(statement);
        self.tree.statements.len() - 1
    }

    // A statement without a block.
    fn simple_statement(&mut self) -> Result<Statement, Diagnostic> {
        let start = self.span().start;
        let target = self.reference()?;
        if target.is_stage() {
            self.expect_symbol("=")?;
            let stage = self.name()?;
            self.semicolon()?;
            return Ok(Statement::Move(stage));
        }

        let assignment = if self.eat_symbol("=") {
            Assignment::Set(self.expression()?)
        } else if self.eat_symbol("+=") {
            Assignment::Add(self.numeric()?)
        } else if self.eat_symbol("-=") {
            let mut amount = self.numeric()?;
            for (sign, _) in &mut amount.terms {
                *sign = -*sign;
            }

            Assignment::Add(amount)
        } else {
            let n = &target.name.text;
            let hint = match self.peek() {
                TokenKind::Symbol("+" | "-" | "++" | "--") => format!("write `{n} += ...` or `{n} -= ...`"),
                _ => format!("write `{n} = true;` or `{n} = ...;`"),
            };

            return Err(self.unexpected("`=`, `+=` or `-=`").note(hint));
        };

        let span = start..self.previous_end();
        self.semicolon()?;
        Ok(Statement::Assign(target, assignment, span))
    }

    fn starts_term(&self, mut n: usize) -> bool {
        while self.is_symbol_at(n, "-") {
            n += 1;
        }

        matches!(self.peek_ahead(n), TokenKind::Word(_) | TokenKind::Integer(_) | TokenKind::Symbol("("))
    }

    // `a + b - 3`.
    fn numeric(&mut self) -> Result<Numeric, Diagnostic> {
        match self.read(Goal::Numeric)? {
            Part::Numeric(numeric) => Ok(numeric),
            _ => unreachable!("a numeric was asked for"),
        }
    }

    // From loosest to tightest: `||`, `&&`, a comparison, `+` and `-`, and whatever stands in front of an operand.
    fn expression(&mut self) -> Result<usize, Diagnostic> {
        Ok(self.expression_with_parts()?.0)
    }

    // The condition, plus its top-level `&&` parts with their spans when there is no `||`.
    fn expression_with_parts(&mut self) -> Result<(usize, Vec<(Span, usize)>), Diagnostic> {
        match self.read(Goal::Expression)? {
            Part::Expression(expression, parts) => Ok((expression, parts)),
            _ => unreachable!("an expression was asked for"),
        }
    }

    // Reads one part. The parts around the one being read wait in a list, not in calls, so any depth fits.
    fn read(&mut self, goal: Goal) -> Result<Part, Diagnostic> {
        let mut open = Vec::new();
        let mut next = Next::Read(goal);
        loop {
            next = match next {
                Next::Read(goal) => self.start(goal, &mut open)?,
                Next::Done(part) => match open.pop() {
                    Some(around) => self.go_on(around, part, &mut open)?,
                    None => return Ok(part),
                },
            };
        }
    }

    fn add(&mut self, expression: Expression) -> Next {
        self.tree.expressions.push(expression);
        Next::Done(Part::Expression(self.tree.expressions.len() - 1, Vec::new()))
    }

    fn start(&mut self, goal: Goal, open: &mut Vec<Open>) -> Result<Next, Diagnostic> {
        let start = self.span().start;
        Ok(match goal {
            Goal::Expression => {
                open.push(Open::Expression { alternatives: Vec::new(), parts: Vec::new(), start });
                Next::Read(Goal::Comparison)
            }
            Goal::Comparison => {
                if self.is_symbol("!") || self.is_symbol("(") || self.is_keyword("all") || self.is_keyword("any") {
                    open.push(Open::First { start });
                    return Ok(Next::Read(Goal::Operand));
                }

                if !self.starts_term(0) {
                    return Err(self.unexpected("a condition"));
                }

                open.push(Open::Comparison { start, left: None });
                Next::Read(Goal::Numeric)
            }
            Goal::Operand => {
                if self.eat_symbol("!") {
                    open.push(Open::Not);
                    return Ok(Next::Read(Goal::Operand));
                }

                for (word, all) in [("all", true), ("any", false)] {
                    if self.is_keyword(word) {
                        let parameter = self.binder()?;
                        open.push(Open::Quantified(all, parameter));
                        return Ok(Next::Read(Goal::Operand));
                    }
                }

                if self.eat_symbol("(") {
                    open.push(Open::Parentheses);
                    return Ok(Next::Read(Goal::Expression));
                }

                if !self.starts_term(0) {
                    return Err(self.unexpected("a condition"));
                }

                open.push(Open::Plain);
                Next::Read(Goal::Single)
            }
            Goal::Numeric => {
                open.push(Open::Numeric { start, terms: Vec::new(), sign: 1 });
                Next::Read(Goal::Term(1))
            }
            Goal::Single => {
                open.push(Open::Single { start });
                Next::Read(Goal::Term(1))
            }
            Goal::Term(sign) => self.term(sign, open)?,
        })
    }

    fn term(&mut self, mut sign: i64, open: &mut Vec<Open>) -> Result<Next, Diagnostic> {
        while self.eat_symbol("-") {
            sign = -sign;
        }

        if self.eat_symbol("(") {
            open.push(Open::NumericParentheses(sign));
            return Ok(Next::Read(Goal::Numeric));
        }

        // The body ends before any comparison, so `count(동료 x) 떠남[x] >= 2` compares the count.
        if self.is_keyword("count") {
            let parameter = self.binder()?;
            open.push(Open::Count(sign, parameter));
            return Ok(Next::Read(Goal::Operand));
        }

        if self.is_keyword("sum") {
            let parameter = self.binder()?;
            open.push(Open::Sum(sign, parameter));
            return Ok(Next::Read(Goal::Single));
        }

        let term = if let TokenKind::Integer(n) = *self.peek() {
            self.advance();
            Term::Integer(n)
        } else if self.eat_keyword("times") {
            // `times(rule)` reads a rule counter, unless a variable called `times` exists; grounding decides.
            self.advance();
            let target = self.reference()?;
            self.expect_symbol(")")?;
            Term::Times(target)
        } else if self.is_name_at(0) {
            Term::Name(self.reference()?)
        } else {
            return Err(self.unexpected("a number or a name"));
        };

        Ok(Next::Done(Part::Terms(vec![(sign, term)])))
    }

    // Goes on with a part now that the one inside it was read.
    fn go_on(&mut self, around: Open, inside: Part, open: &mut Vec<Open>) -> Result<Next, Diagnostic> {
        Ok(match (around, inside) {
            (Open::Expression { mut alternatives, mut parts, start }, Part::Expression(part, _)) => {
                parts.push((start..self.previous_end(), part));
                if self.eat_symbol("&&") {
                    open.push(Open::Expression { alternatives, parts, start: self.span().start });
                    return Ok(Next::Read(Goal::Comparison));
                }

                let last = if let [(_, only)] = parts.as_slice() {
                    *only
                } else {
                    self.tree.expressions.push(Expression::And(parts.iter().map(|(_, part)| *part).collect()));
                    self.tree.expressions.len() - 1
                };

                if alternatives.is_empty() && !self.is_symbol("||") {
                    return Ok(Next::Done(Part::Expression(last, parts)));
                }

                alternatives.push(last);
                if self.eat_symbol("||") {
                    open.push(Open::Expression { alternatives, parts: Vec::new(), start: self.span().start });
                    return Ok(Next::Read(Goal::Comparison));
                }

                self.add(Expression::Or(alternatives))
            }
            (Open::First { start }, Part::Expression(operand, _)) => {
                if !self.continues() {
                    return Ok(Next::Done(Part::Expression(operand, Vec::new())));
                }

                let terms = match &self.tree.expressions[operand] {
                    Expression::Atom(reference) => vec![(1, Term::Name(reference.clone()))],
                    Expression::Value(numeric) => numeric.terms.clone(),
                    _ => return Err(self.not_a_number(start)),
                };

                open.push(Open::Comparison { start, left: None });
                self.addends(start, terms, open)
            }
            (Open::Comparison { start, left: None }, Part::Numeric(left)) => match self.operator() {
                Some(operator) => {
                    open.push(Open::Comparison { start, left: Some((left, operator)) });
                    Next::Read(Goal::Numeric)
                }
                None => self.add(Self::plain(left)),
            },
            (Open::Comparison { start, left: Some((left, operator)) }, Part::Numeric(right)) => {
                let comparison = self.comparison(start, left, operator, right)?;
                self.add(comparison)
            }
            (Open::Not, Part::Expression(inner, _)) => self.add(Expression::Not(inner)),
            (Open::Quantified(all, parameter), Part::Expression(body, _)) => self.add(Expression::Quantified(all, parameter, body)),
            (Open::Parentheses, Part::Expression(inner, _)) => {
                self.expect_symbol(")")?;
                Next::Done(Part::Expression(inner, Vec::new()))
            }
            (Open::Plain, Part::Numeric(numeric)) => self.add(Self::plain(numeric)),
            (Open::Numeric { start, mut terms, sign }, Part::Terms(more)) => {
                terms.extend(more.into_iter().map(|(s, term)| (sign * s, term)));
                self.addends(start, terms, open)
            }
            (Open::Single { start }, Part::Terms(terms)) => Next::Done(Part::Numeric(Numeric { terms, span: start..self.previous_end() })),
            (Open::NumericParentheses(sign), Part::Numeric(mut inner)) => {
                self.expect_symbol(")")?;
                inner.terms.iter_mut().for_each(|(s, _)| *s *= sign);
                Next::Done(Part::Terms(inner.terms))
            }
            (Open::Count(sign, parameter), Part::Expression(body, _)) => Next::Done(Part::Terms(vec![(sign, Term::Count(parameter, body))])),
            (Open::Sum(sign, parameter), Part::Numeric(body)) => {
                self.tree.numerics.push(body);
                Next::Done(Part::Terms(vec![(sign, Term::Sum(parameter, self.tree.numerics.len() - 1))]))
            }
            _ => unreachable!("each part gets the kind it asked for"),
        })
    }

    // The rest of a numeric that started with `terms`.
    fn addends(&mut self, start: usize, terms: Vec<(i64, Term)>, open: &mut Vec<Open>) -> Next {
        let sign = if self.is_symbol("+") {
            1
        } else if self.is_symbol("-") {
            -1
        } else {
            0
        };

        if sign == 0 || !self.starts_term(1) {
            return Next::Done(Part::Numeric(Numeric { terms, span: start..self.previous_end() }));
        }

        self.advance();
        open.push(Open::Numeric { start, terms, sign });
        Next::Read(Goal::Term(1))
    }

    fn comparison(&self, start: usize, left: Numeric, operator: Operator, right: Numeric) -> Result<Expression, Diagnostic> {
        // As in C++, `a < b == c` compares the result of `a < b`, and here a condition is never compared.
        if self.continues() {
            return Err(self.not_a_number(start));
        }

        // The current stage compares with the name of a stage, on either side.
        let is_stage = |side: &Numeric| side.as_name().is_some_and(Reference::is_stage);
        let other = match (is_stage(&left), is_stage(&right)) {
            (false, false) => return Ok(Expression::Compare(left, operator, right)),
            (true, _) => right,
            (false, true) => left,
        };

        match (other.as_name(), operator) {
            (Some(name), Operator::Equal | Operator::NotEqual) if name.stage.is_none() && name.arguments.is_empty() && !name.is_stage() => {
                Ok(Expression::Stage(operator == Operator::Equal, name.name.clone()))
            }
            _ => Err(Diagnostic::error("`stage` compares only with the name of a stage, by `==` or `!=`", start..self.previous_end(), "here")),
        }
    }

    // Whether what was just read is the left side of a `+`, `-` or comparison.
    fn continues(&self) -> bool {
        matches!(self.peek(), TokenKind::Symbol("+" | "-" | "==" | "!=" | ">=" | "<=" | ">" | "<"))
    }

    fn not_a_number(&self, start: usize) -> Diagnostic {
        Diagnostic::error("a condition cannot be compared or added to", start..self.previous_end(), "this is a condition")
            .note("`!`, `all` and `any` apply before a comparison; write `( )` around a comparison inside them, and join comparisons with `&&`")
    }

    // A numeric that is one name is that name, whatever its type.
    fn plain(numeric: Numeric) -> Expression {
        match numeric.as_name() {
            Some(reference) => Expression::Atom(reference.clone()),
            None => Expression::Value(numeric),
        }
    }

    fn add_assertion(&mut self, assertion: Assertion) -> usize {
        self.tree.assertions.push(assertion);
        self.tree.assertions.len() - 1
    }

    // Several assertions as one.
    fn joined(&mut self, mut parts: Vec<usize>, join: fn(Vec<usize>) -> Assertion) -> usize {
        match parts.pop() {
            Some(only) if parts.is_empty() => only,
            Some(last) => {
                parts.push(last);
                self.add_assertion(join(parts))
            }
            None => unreachable!("an assertion has at least one part"),
        }
    }

    // `||`, `&&` and `!` bind as in conditions.
    fn assertion(&mut self) -> Result<usize, Diagnostic> {
        // For each open `( )`: what `||` and `&&` joined so far, and the `!` in front of the next part.
        #[derive(Default)]
        struct Level {
            alternatives: Vec<usize>,
            parts: Vec<usize>,
            flips: usize,
        }

        let (mut outer, mut level) = (Vec::new(), Level::default());
        loop {
            while self.eat_symbol("!") {
                level.flips += 1;
            }

            if self.eat_symbol("(") {
                outer.push(std::mem::take(&mut level));
                continue;
            }

            let mut part = self.claim()?;
            loop {
                for _ in 0..std::mem::take(&mut level.flips) {
                    part = self.add_assertion(Assertion::Not(part));
                }

                level.parts.push(part);
                if self.eat_symbol("&&") {
                    break;
                }

                let conjunction = self.joined(std::mem::take(&mut level.parts), Assertion::And);
                level.alternatives.push(conjunction);
                if self.eat_symbol("||") {
                    break;
                }

                part = self.joined(std::mem::take(&mut level.alternatives), Assertion::Or);
                level = match outer.pop() {
                    Some(around) => around,
                    None => return Ok(part),
                };
                self.expect_symbol(")")?;
            }
        }
    }

    // One `always(...)`, `sometimes(...)`, `reachable(...)` or `fires(...)`.
    fn claim(&mut self) -> Result<usize, Diagnostic> {
        const WANTED: &str = "`always(...)`, `sometimes(...)`, `reachable(...)` or `fires(...)`";
        let word = match self.peek() {
            TokenKind::Word(word) if self.is_symbol_at(1, "(") => word.clone(),
            _ => return Err(self.unexpected(WANTED)),
        };

        if !["always", "sometimes", "reachable", "fires"].contains(&word.as_str()) {
            return Err(self.unexpected(WANTED));
        }

        self.keyword();
        self.advance();
        let out = match word.as_str() {
            "always" => Assertion::Always(self.expression()?),
            "sometimes" => Assertion::Sometimes(self.expression()?),
            "reachable" => Assertion::Reachable(self.reference()?),
            _ => Assertion::Fires(self.reference()?),
        };

        self.expect_symbol(")")?;
        Ok(self.add_assertion(out))
    }

    fn operator(&mut self) -> Option<Operator> {
        let operator = match self.peek() {
            TokenKind::Symbol("==") => Operator::Equal,
            TokenKind::Symbol("!=") => Operator::NotEqual,
            TokenKind::Symbol(">=") => Operator::GreaterOrEqual,
            TokenKind::Symbol("<=") => Operator::LessOrEqual,
            TokenKind::Symbol(">") => Operator::Greater,
            TokenKind::Symbol("<") => Operator::Less,
            _ => return None,
        };

        self.advance();
        Some(operator)
    }
}
