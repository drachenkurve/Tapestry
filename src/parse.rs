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
}

#[derive(Debug, Clone)]
pub struct Name {
    pub text: String,
    pub span: Span,
}

// `name`, `name(a, b)` or, inside `fired`, `stage.name(a, b)`.
#[derive(Debug, Clone)]
pub struct Reference {
    pub stage: Option<Name>,
    pub name: Name,
    pub arguments: Vec<Name>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Parameter {
    pub name: Name,
    pub type_name: Name,
}

#[derive(Debug, Clone)]
pub enum Expression {
    Atom(Reference),
    Compare(Reference, Operator, i64),
    Fired(Reference, Operator, i64),
    Same(Name, bool, Name),
    Not(Box<Expression>),
    And(Vec<Expression>),
    Or(Vec<Expression>),
    Quantified(bool, Parameter, Box<Expression>),
}

#[derive(Debug, Clone)]
pub enum EffectKind {
    SetFlag(bool),
    Add(i64),
    Set(i64),
}

#[derive(Debug, Clone)]
pub enum Effect {
    Goto(Name),
    Variable(Reference, EffectKind, Span),
    All(Parameter, Box<Effect>),
}

#[derive(Debug, Clone)]
pub struct Rule {
    pub name: Name,
    pub parameters: Vec<Parameter>,
    pub max: Option<i64>,
    pub fallback: bool,
    pub condition: Option<Expression>,
    pub effects: Vec<Effect>,
}

#[derive(Debug, Clone)]
pub enum Item {
    Type(Name, Vec<Name>),
    Flag(Name, Vec<Name>),
    Value(Name, Vec<Name>, i64, i64, Option<(i64, Span)>),
    Start(Name),
    Stage(Name, Vec<Rule>),
    Ending(Name, Option<Expression>),
    Define(Name, Vec<Parameter>, Expression),
    Invariant(Name, Expression),
    Scenario(Name, Vec<Effect>),
    Include(String, Span),
}

// Items plus the spans of every word that was read as a keyword, for highlighting.
pub fn parse(tokens: Vec<Token>) -> Result<(Vec<Item>, Vec<Span>), Diagnostic> {
    let mut parser = Parser { tokens, position: 0, keywords: Vec::new() };
    let items = parser.file()?;
    Ok((items, parser.keywords))
}

const DECLARATION_WORDS: [&str; 10] = ["type", "flag", "value", "define", "start", "stage", "ending", "invariant", "scenario", "include"];

const DECLARATIONS: &str = "`type`, `flag`, `value`, `define`, `start`, `stage`, `ending`, `invariant`, `scenario` or `include`";

struct Parser {
    tokens: Vec<Token>,
    position: usize,
    keywords: Vec<Span>,
}

impl Parser {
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

    fn is_word(&self, word: &str) -> bool {
        self.is_word_at(0, word)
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

    // Only used for keywords, so a hit is recorded as one.
    fn eat_word(&mut self, word: &str) -> bool {
        let hit = self.is_word(word);
        if hit {
            self.keyword();
        }

        hit
    }

    fn keyword(&mut self) {
        let span = self.advance().span;
        self.keywords.push(span);
    }

    // `all(x: T)` or `any(x: T)` starts here, as opposed to an indexed name called `all`.
    fn is_quantifier(&self, word: &str) -> bool {
        self.is_word(word) && self.is_symbol_at(1, "(") && self.is_name_at(2) && self.is_symbol_at(3, ":")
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
        if let TokenKind::Word(text) = self.peek() {
            let text = text.clone();
            let span = self.span();
            self.advance();
            return Ok(Name { text, span });
        }

        Err(self.unexpected("a name"))
    }

    fn unsigned_integer(&mut self) -> Result<i64, Diagnostic> {
        if let TokenKind::Integer(n) = *self.peek() {
            self.advance();
            return Ok(n);
        }

        Err(self.unexpected("a number"))
    }

    fn integer(&mut self) -> Result<i64, Diagnostic> {
        let negative = self.eat_symbol("-");
        let n = self.unsigned_integer()?;
        Ok(if negative { -n } else { n })
    }

    // Comma list inside parentheses, after the opening `(` was eaten.
    fn list<T>(&mut self, mut item: impl FnMut(&mut Self) -> Result<T, Diagnostic>) -> Result<Vec<T>, Diagnostic> {
        let mut out = vec![item(self)?];
        while self.eat_symbol(",") {
            out.push(item(self)?);
        }

        self.expect_symbol(")")?;
        Ok(out)
    }

    fn parameter(&mut self) -> Result<Parameter, Diagnostic> {
        let name = self.name()?;
        self.expect_symbol(":")?;
        let type_name = self.name()?;
        Ok(Parameter { name, type_name })
    }

    fn optional_parameters(&mut self) -> Result<Vec<Parameter>, Diagnostic> {
        if self.eat_symbol("(") {
            return self.list(Self::parameter);
        }

        Ok(Vec::new())
    }

    fn optional_types(&mut self) -> Result<Vec<Name>, Diagnostic> {
        if self.eat_symbol("(") {
            return self.list(Self::name);
        }

        Ok(Vec::new())
    }

    fn reference(&mut self) -> Result<Reference, Diagnostic> {
        let start = self.span().start;
        let first = self.name()?;
        let (stage, name) = if self.is_symbol(".") && self.is_name_at(1) {
            self.advance();
            (Some(first), self.name()?)
        } else {
            (None, first)
        };

        let arguments = if self.eat_symbol("(") { self.list(Self::name)? } else { Vec::new() };
        Ok(Reference { stage, name, arguments, span: start..self.previous_end() })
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
                "type" => {
                    let name = self.name()?;
                    self.expect_symbol("=")?;
                    let mut constants = vec![self.name()?];
                    while self.eat_symbol(",") {
                        constants.push(self.name()?);
                    }

                    Item::Type(name, constants)
                }
                "flag" => {
                    loop {
                        let name = self.name()?;
                        let types = self.optional_types()?;
                        items.push(Item::Flag(name, types));
                        if !self.eat_symbol(",") {
                            break;
                        }
                    }

                    continue;
                }
                "value" => {
                    let name = self.name()?;
                    let types = self.optional_types()?;
                    let min = self.integer()?;
                    self.expect_symbol("..")?;
                    let max = self.integer()?;
                    let initial = if self.eat_symbol("=") {
                        let start = self.span().start;
                        let n = self.integer()?;
                        Some((n, start..self.previous_end()))
                    } else {
                        None
                    };

                    Item::Value(name, types, min, max, initial)
                }
                "start" => Item::Start(self.name()?),
                "stage" => {
                    let name = self.name()?;
                    self.expect_symbol("{")?;
                    let mut rules = Vec::new();
                    while !self.eat_symbol("}") {
                        let fallback = self.is_word("fallback") && self.is_word_at(1, "rule");
                        if fallback {
                            self.keyword();
                        }

                        if !self.eat_word("rule") {
                            return Err(self.unexpected("`rule`, `fallback rule` or `}`"));
                        }

                        rules.push(self.rule(fallback)?);
                    }

                    Item::Stage(name, rules)
                }
                "ending" => {
                    let name = self.name()?;
                    self.expect_symbol(":")?;
                    // A condition must begin on the `ending` line; otherwise the next line is the next declaration.
                    let condition = if self.tokens[self.position].starts_line { None } else { self.optional_expression()? };
                    Item::Ending(name, condition)
                }
                "define" => {
                    let name = self.name()?;
                    let parameters = self.optional_parameters()?;
                    self.expect_symbol(":")?;
                    Item::Define(name, parameters, self.expression()?)
                }
                "invariant" => {
                    let name = self.name()?;
                    self.expect_symbol(":")?;
                    Item::Invariant(name, self.expression()?)
                }
                "scenario" => {
                    let name = self.name()?;
                    self.expect_symbol(":")?;
                    Item::Scenario(name, self.effects()?)
                }
                "include" => {
                    let TokenKind::Quoted(path) = self.peek().clone() else {
                        return Err(self.unexpected("a quoted file path"));
                    };

                    let span = self.advance().span;
                    Item::Include(path, span)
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

    fn rule(&mut self, fallback: bool) -> Result<Rule, Diagnostic> {
        let name = self.name()?;
        let parameters = self.optional_parameters()?;
        let max = if self.is_word("max") && matches!(self.peek_ahead(1), TokenKind::Integer(_)) {
            self.keyword();
            Some(self.unsigned_integer()?)
        } else {
            None
        };

        self.expect_symbol(":")?;
        let condition = self.optional_expression()?;
        self.expect_symbol("->")?;
        let effects = self.effects()?;
        Ok(Rule { name, parameters, max, fallback, condition, effects })
    }

    fn effects(&mut self) -> Result<Vec<Effect>, Diagnostic> {
        let mut out = vec![self.effect()?];
        while self.eat_symbol(",") {
            out.push(self.effect()?);
        }

        Ok(out)
    }

    fn effect(&mut self) -> Result<Effect, Diagnostic> {
        let start = self.span().start;
        if self.is_word("goto") && self.is_name_at(1) {
            self.keyword();
            return Ok(Effect::Goto(self.name()?));
        }

        if self.is_quantifier("all") {
            self.keyword();
            self.advance();
            let parameter = self.parameter()?;
            self.expect_symbol(")")?;
            return Ok(Effect::All(parameter, Box::new(self.effect()?)));
        }

        let negated = self.is_word("not") && self.is_name_at(1);
        if negated {
            self.keyword();
        }

        let target = self.reference()?;
        let kind = if negated {
            EffectKind::SetFlag(false)
        } else if self.eat_symbol("+") {
            EffectKind::Add(self.unsigned_integer()?)
        } else if self.eat_symbol("-") {
            EffectKind::Add(-self.unsigned_integer()?)
        } else if self.eat_symbol("=") {
            EffectKind::Set(self.integer()?)
        } else {
            EffectKind::SetFlag(true)
        };

        Ok(Effect::Variable(target, kind, start..self.previous_end()))
    }

    fn optional_expression(&mut self) -> Result<Option<Expression>, Diagnostic> {
        if self.is_name_at(0) || self.is_symbol("(") {
            return Ok(Some(self.expression()?));
        }

        Ok(None)
    }

    // `or` binds loosest; `,` and `and` both mean and.
    // Two conditions are never side by side, so `and` and `or` after a condition are always connectives.
    fn expression(&mut self) -> Result<Expression, Diagnostic> {
        let mut parts = vec![self.and_expression()?];
        while self.eat_word("or") {
            parts.push(self.and_expression()?);
        }

        Ok(if parts.len() == 1 { parts.pop().unwrap() } else { Expression::Or(parts) })
    }

    fn and_expression(&mut self) -> Result<Expression, Diagnostic> {
        let mut parts = vec![self.unary()?];
        while self.eat_symbol(",") || self.eat_word("and") {
            parts.push(self.unary()?);
        }

        Ok(if parts.len() == 1 { parts.pop().unwrap() } else { Expression::And(parts) })
    }

    fn unary(&mut self) -> Result<Expression, Diagnostic> {
        if self.is_word("not") && (self.is_name_at(1) || self.is_symbol_at(1, "(")) {
            self.keyword();
            return Ok(Expression::Not(Box::new(self.unary()?)));
        }

        for (word, all) in [("all", true), ("any", false)] {
            if self.is_quantifier(word) {
                self.keyword();
                self.advance();
                let parameter = self.parameter()?;
                self.expect_symbol(")")?;
                return Ok(Expression::Quantified(all, parameter, Box::new(self.unary()?)));
            }
        }

        if self.eat_symbol("(") {
            let inner = self.expression()?;
            self.expect_symbol(")")?;
            return Ok(inner);
        }

        if !self.is_name_at(0) {
            return Err(self.unexpected("a condition"));
        }

        // `fired(rule) OP n` reads a rule counter, unless a variable called `fired` exists; grounding decides.
        let is_fired = self.is_word("fired") && self.is_symbol_at(1, "(");
        if is_fired {
            self.keyword();
            self.advance();
            let target = self.reference()?;
            self.expect_symbol(")")?;
            let Some(operator) = self.operator() else {
                return Err(self.unexpected("a comparison after `fired(...)`"));
            };

            return Ok(Expression::Fired(target, operator, self.integer()?));
        }

        let target = self.reference()?;
        let Some(operator) = self.operator() else {
            return Ok(Expression::Atom(target));
        };

        // `x == y` between rule parameters or constants.
        if matches!(operator, Operator::Equal | Operator::NotEqual) && self.is_name_at(0) {
            if target.stage.is_some() || !target.arguments.is_empty() {
                return Err(Diagnostic::error("only plain names can be compared with another name", target.span, "here"));
            }

            let other = self.name()?;
            return Ok(Expression::Same(target.name, operator == Operator::Equal, other));
        }

        Ok(Expression::Compare(target, operator, self.integer()?))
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