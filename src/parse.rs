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

// One addend of a numeric expression.
#[derive(Debug, Clone)]
pub enum Term {
    Integer(i64),
    // A value, a number, or in `x == y` a parameter or constant; `true` and `false` mean 1 and 0 unless declared.
    Name(Reference),
    Fired(Reference),
    Count(Parameter, Box<Expression>),
    Sum(Parameter, Reference),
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

#[derive(Debug, Clone)]
pub enum Expression {
    Atom(Reference),
    Compare(Numeric, Operator, Numeric),
    Stage(bool, Name),
    Not(Box<Expression>),
    And(Vec<Expression>),
    Or(Vec<Expression>),
    Quantified(bool, Parameter, Box<Expression>),
}

#[derive(Debug, Clone)]
pub enum EffectKind {
    SetFlag(bool),
    Add(Numeric),
    Subtract(Numeric),
    Set(Numeric),
}

#[derive(Debug, Clone)]
pub enum Effect {
    Goto(Name),
    Variable(Reference, EffectKind, Span),
    All(Parameter, Box<Effect>),
    If(Expression, Vec<Effect>, Vec<Effect>),
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum RuleKind {
    Normal,
    Fallback,
    // A choice the player can also decline; either way it is decided once.
    Offer,
}

#[derive(Debug, Clone)]
pub struct Rule {
    pub name: Name,
    pub parameters: Vec<Parameter>,
    pub max: Option<i64>,
    pub weight: Option<i64>,
    pub kind: RuleKind,
    pub condition: Option<Expression>,
    pub effects: Vec<Effect>,
}

#[derive(Debug, Clone)]
pub struct ValueDeclaration {
    pub name: Name,
    pub types: Vec<Name>,
    pub min: Numeric,
    pub max: Numeric,
    pub initial: Numeric,
    pub clamp: bool,
}

#[derive(Debug, Clone)]
pub enum Item {
    Type(Name, Vec<Name>),
    Flag(Name, Vec<Name>, bool),
    Value(ValueDeclaration),
    Number(Name, Numeric),
    Start(Name),
    Stage(Name, Vec<Rule>),
    // The parts are the top-level `and` pieces with their spans, used to explain an unreachable ending.
    Ending(Name, Option<Expression>, Vec<(Span, Expression)>),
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

const DECLARATION_WORDS: [&str; 11] = ["type", "flag", "value", "number", "define", "start", "stage", "ending", "invariant", "scenario", "include"];

const DECLARATIONS: &str = "`type`, `flag`, `value`, `number`, `define`, `start`, `stage`, `ending`, `invariant`, `scenario` or `include`";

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

    fn is_integer_at(&self, n: usize) -> bool {
        matches!(self.peek_ahead(n), TokenKind::Integer(_))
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

    // `all(x: T)`, `any(x: T)`, `count(x: T)` or `sum(x: T)` starts here, as opposed to an indexed name with that word.
    fn is_binder(&self, word: &str) -> bool {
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

    // `word(x: T)` after `is_binder(word)` was checked.
    fn binder(&mut self) -> Result<Parameter, Diagnostic> {
        self.keyword();
        self.advance();
        let parameter = self.parameter()?;
        self.expect_symbol(")")?;
        Ok(parameter)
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

    // `= value`, required on every declaration.
    fn initializer(&mut self, name: &Name, example: &str) -> Result<(), Diagnostic> {
        if self.eat_symbol("=") {
            return Ok(());
        }

        Err(Diagnostic::error(format!("start value of `{}` is required", name.text), self.span(), "expected `=` here").note(format!("for example `{example}`")))
    }

    fn boolean(&mut self) -> Result<bool, Diagnostic> {
        for (word, value) in [("true", true), ("false", false)] {
            if self.is_word(word) {
                self.keyword();
                return Ok(value);
            }
        }

        Err(self.unexpected("`true` or `false`"))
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
                        self.initializer(&name, &format!("flag {} = false", name.text))?;
                        items.push(Item::Flag(name, types, self.boolean()?));
                        if !self.eat_symbol(",") {
                            break;
                        }
                    }

                    continue;
                }
                "value" => {
                    let name = self.name()?;
                    let types = self.optional_types()?;
                    let min = self.numeric()?;
                    self.expect_symbol("..")?;
                    let max = self.numeric()?;
                    self.initializer(&name, &format!("value {} 0..10 = 0", name.text))?;
                    let initial = self.numeric()?;
                    let clamp = self.eat_word("clamp");
                    Item::Value(ValueDeclaration { name, types, min, max, initial, clamp })
                }
                "number" => {
                    let name = self.name()?;
                    self.initializer(&name, &format!("number {} = 3", name.text))?;
                    Item::Number(name, self.numeric()?)
                }
                "start" => Item::Start(self.name()?),
                "stage" => {
                    let name = self.name()?;
                    self.expect_symbol("{")?;
                    let mut rules = Vec::new();
                    while !self.eat_symbol("}") {
                        let mut kind = RuleKind::Normal;
                        for (word, k) in [("fallback", RuleKind::Fallback), ("offer", RuleKind::Offer)] {
                            if self.is_word(word) && self.is_word_at(1, "rule") {
                                self.keyword();
                                kind = k;
                            }
                        }

                        if !self.eat_word("rule") {
                            return Err(self.unexpected("`rule`, `fallback rule`, `offer rule` or `}`"));
                        }

                        rules.push(self.rule(kind)?);
                    }

                    Item::Stage(name, rules)
                }
                "ending" => {
                    let name = self.name()?;
                    self.expect_symbol(":")?;
                    // A condition must begin on the `ending` line; otherwise the next line is the next declaration.
                    if self.tokens[self.position].starts_line || !self.starts_expression() {
                        Item::Ending(name, None, Vec::new())
                    } else {
                        let (condition, parts) = self.expression_with_parts()?;
                        Item::Ending(name, Some(condition), parts)
                    }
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

    fn rule(&mut self, kind: RuleKind) -> Result<Rule, Diagnostic> {
        let name = self.name()?;
        let parameters = self.optional_parameters()?;
        let (mut max, mut weight) = (None, None);
        loop {
            if self.is_word("max") && self.is_integer_at(1) && max.is_none() {
                self.keyword();
                max = Some(self.unsigned_integer()?);
            } else if self.is_word("weight") && self.is_integer_at(1) && weight.is_none() {
                self.keyword();
                weight = Some(self.unsigned_integer()?);
            } else {
                break;
            }
        }

        self.expect_symbol(":")?;
        let condition = if self.starts_expression() { Some(self.expression()?) } else { None };
        self.expect_symbol("->")?;
        let effects = self.effects()?;
        Ok(Rule { name, parameters, max, weight, kind, condition, effects })
    }

    fn effects(&mut self) -> Result<Vec<Effect>, Diagnostic> {
        let mut out = vec![self.effect()?];
        while self.eat_symbol(",") {
            out.push(self.effect()?);
        }

        Ok(out)
    }

    // `{ effects }`, possibly empty.
    fn block(&mut self) -> Result<Vec<Effect>, Diagnostic> {
        self.expect_symbol("{")?;
        if self.eat_symbol("}") {
            return Ok(Vec::new());
        }

        let effects = self.effects()?;
        self.expect_symbol("}")?;
        Ok(effects)
    }

    fn effect(&mut self) -> Result<Effect, Diagnostic> {
        let start = self.span().start;
        if self.is_word("goto") && self.is_name_at(1) {
            self.keyword();
            return Ok(Effect::Goto(self.name()?));
        }

        if self.is_binder("all") {
            let parameter = self.binder()?;
            return Ok(Effect::All(parameter, Box::new(self.effect()?)));
        }

        // `if` followed by a condition; a flag called `if` is followed by `,` or nothing.
        if self.is_word("if") && (self.is_name_at(1) || self.is_integer_at(1) || self.is_symbol_at(1, "(")) {
            self.keyword();
            let condition = self.expression()?;
            let then = self.block()?;
            let otherwise = if self.eat_word("else") { self.block()? } else { Vec::new() };
            return Ok(Effect::If(condition, then, otherwise));
        }

        let negated = self.is_word("not") && self.is_name_at(1);
        if negated {
            self.keyword();
        }

        let target = self.reference()?;
        let kind = if negated {
            EffectKind::SetFlag(false)
        } else if self.eat_symbol("+") {
            EffectKind::Add(self.numeric()?)
        } else if self.eat_symbol("-") {
            EffectKind::Subtract(self.numeric()?)
        } else if self.eat_symbol("=") {
            EffectKind::Set(self.numeric()?)
        } else {
            EffectKind::SetFlag(true)
        };

        Ok(Effect::Variable(target, kind, start..self.previous_end()))
    }

    fn starts_expression(&self) -> bool {
        self.is_name_at(0) || self.is_integer_at(0) || self.is_symbol("(") || (self.is_symbol("-") && self.is_integer_at(1))
    }

    fn starts_term(&self, n: usize) -> bool {
        self.is_name_at(n) || self.is_integer_at(n)
    }

    // `a + b - 3`; a leading `-` negates the first term.
    fn numeric(&mut self) -> Result<Numeric, Diagnostic> {
        let start = self.span().start;
        let first_sign = if self.is_symbol("-") && self.starts_term(1) {
            self.advance();
            -1
        } else {
            1
        };

        let mut terms = vec![(first_sign, self.term()?)];
        loop {
            let sign = if self.is_symbol("+") && self.starts_term(1) {
                1
            } else if self.is_symbol("-") && self.starts_term(1) {
                -1
            } else {
                break;
            };

            self.advance();
            terms.push((sign, self.term()?));
        }

        Ok(Numeric { terms, span: start..self.previous_end() })
    }

    fn term(&mut self) -> Result<Term, Diagnostic> {
        if let TokenKind::Integer(n) = *self.peek() {
            self.advance();
            return Ok(Term::Integer(n));
        }

        // The body stops before any comparison, so `count(x: T) a(x) >= 2` compares the count.
        if self.is_binder("count") {
            let parameter = self.binder()?;
            return Ok(Term::Count(parameter, Box::new(self.simple_condition()?)));
        }

        if self.is_binder("sum") {
            let parameter = self.binder()?;
            return Ok(Term::Sum(parameter, self.reference()?));
        }

        // `fired(rule)` reads a rule counter, unless a variable called `fired` exists; grounding decides.
        if self.is_word("fired") && self.is_symbol_at(1, "(") {
            self.keyword();
            self.advance();
            let target = self.reference()?;
            self.expect_symbol(")")?;
            return Ok(Term::Fired(target));
        }

        if !self.is_name_at(0) {
            return Err(self.unexpected("a number or a name"));
        }

        Ok(Term::Name(self.reference()?))
    }

    // `or` binds loosest; `,` and `and` both mean and.
    // Two conditions are never side by side, so `and` and `or` after a condition are always connectives.
    fn expression(&mut self) -> Result<Expression, Diagnostic> {
        let (first, _) = self.and_expression()?;
        let mut parts = vec![first];
        while self.eat_word("or") {
            parts.push(self.and_expression()?.0);
        }

        Ok(if parts.len() == 1 { parts.pop().unwrap() } else { Expression::Or(parts) })
    }

    // Like `expression`, plus the top-level `and` parts with their spans when there is no `or`.
    fn expression_with_parts(&mut self) -> Result<(Expression, Vec<(Span, Expression)>), Diagnostic> {
        let (first, parts) = self.and_expression()?;
        if !self.is_word("or") {
            return Ok((first, parts));
        }

        let mut alternatives = vec![first];
        while self.eat_word("or") {
            alternatives.push(self.and_expression()?.0);
        }

        Ok((Expression::Or(alternatives), Vec::new()))
    }

    fn and_expression(&mut self) -> Result<(Expression, Vec<(Span, Expression)>), Diagnostic> {
        let mut parts = Vec::new();
        loop {
            let start = self.span().start;
            let part = self.unary()?;
            parts.push((start..self.previous_end(), part));
            if !(self.eat_symbol(",") || self.eat_word("and")) {
                break;
            }
        }

        let expression = if parts.len() == 1 { parts[0].1.clone() } else { Expression::And(parts.iter().map(|(_, p)| p.clone()).collect()) };
        Ok((expression, parts))
    }

    fn unary(&mut self) -> Result<Expression, Diagnostic> {
        if self.is_word("not") && (self.is_name_at(1) || self.is_symbol_at(1, "(")) {
            self.keyword();
            return Ok(Expression::Not(Box::new(self.unary()?)));
        }

        for (word, all) in [("all", true), ("any", false)] {
            if self.is_binder(word) {
                let parameter = self.binder()?;
                return Ok(Expression::Quantified(all, parameter, Box::new(self.unary()?)));
            }
        }

        // `stage == name` or `stage != name` tests the current stage.
        if self.is_word("stage") && (self.is_symbol_at(1, "==") || self.is_symbol_at(1, "!=")) && self.is_name_at(2) && !self.is_symbol_at(3, "+") && !self.is_symbol_at(3, "-") {
            self.keyword();
            let equal = self.is_symbol("==");
            self.advance();
            return Ok(Expression::Stage(equal, self.name()?));
        }

        if self.eat_symbol("(") {
            let inner = self.expression()?;
            self.expect_symbol(")")?;
            return Ok(inner);
        }

        if !self.starts_expression() {
            return Err(self.unexpected("a condition"));
        }

        let left = self.numeric()?;
        if let Some(operator) = self.operator() {
            return Ok(Expression::Compare(left, operator, self.numeric()?));
        }

        match left.as_name() {
            Some(reference) => Ok(Expression::Atom(reference.clone())),
            None => Err(Diagnostic::error("a number is not a condition", left.span.clone(), "expected a comparison after this")
                .note("for example `caps + 2 >= rent`")),
        }
    }

    // A condition without a comparison: a name, `not`, a quantifier or a parenthesized condition.
    fn simple_condition(&mut self) -> Result<Expression, Diagnostic> {
        if self.is_word("not") && (self.is_name_at(1) || self.is_symbol_at(1, "(")) {
            self.keyword();
            return Ok(Expression::Not(Box::new(self.simple_condition()?)));
        }

        for (word, all) in [("all", true), ("any", false)] {
            if self.is_binder(word) {
                let parameter = self.binder()?;
                return Ok(Expression::Quantified(all, parameter, Box::new(self.simple_condition()?)));
            }
        }

        if self.eat_symbol("(") {
            let inner = self.expression()?;
            self.expect_symbol(")")?;
            return Ok(inner);
        }

        Ok(Expression::Atom(self.reference()?))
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
