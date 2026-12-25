use crate::diagnostic::Diagnostic;
use crate::lexer::{CLOSE_TEXT, OPEN_TEXT, Token, TokenKind, describe, tokenize};
use crate::syntax::{
    Arithmetic, Bounded, Brackets, ConstDeclaration, Entry, Expression, ExpressionKind, FOLD, Fold, FunctionDeclaration, Item, ItemKind, MATH, Name, Operator, Parameter, Path, Piece,
    Reference, Rule, STAGE, Span, Statement, Tree, TypeName, VariableDeclaration, VariableKind,
};

// What one file holds, as far as it can be read.
pub struct Parsed {
    // Their parts go in the tree.
    pub items: Vec<Item>,
    // Every word that was read as a keyword, for highlighting.
    pub keywords: Vec<Span>,
    pub errors: Vec<Diagnostic>,
}

pub fn parse(source: &str, base: usize, tree: &mut Tree) -> Parsed {
    let (tokens, mut errors) = tokenize(source, base);
    let mut parser = Parser { tokens, position: 0, keywords: Vec::new(), claims: Claims::None, math: None, fold: None, errors: Vec::new(), stopped: None, tree };
    let items = parser.file();
    // What follows an unreadable character in its line may only be wrong because of it.
    let starts: Vec<usize> = errors.iter().map(|error| error.span.start).collect();
    let caused = |at: usize| starts.iter().any(|&start| start <= at && !source[start - base..at - base].contains('\n'));
    errors.extend(parser.errors.into_iter().filter(|error| !caused(error.span.start)));
    errors.sort_by_key(|error| error.span.start);
    Parsed { items, keywords: parser.keywords, errors }
}

// The words that give a story its shape; none of them can be a name.
// `stage` is reserved too, as the current stage, and `print` is a keyword only where its grammar fits.
const RESERVED: [&str; 26] = [
    "import", "export", "enum", "const", "clamp", "start", "ending", "assert", "checkpoint", "rule", "fallback", "optional", "limit", "total", "when", "if", "else", "foreach", "return",
    "invariably", "possibly", "inevitably", "reaches", "fires", "true", "false",
];

const DECLARATION_WORDS: [&str; 11] = ["import", "enum", "bool", "int", "clamp", "const", "start", "stage", "ending", "assert", "checkpoint"];

const DECLARATIONS: &str = "`import`, `export`, `enum`, `bool`, `int`, `clamp int`, an enum name, `const`, `start`, `stage`, `ending`, `assert` or `checkpoint`";

const BRACKETS: [(&str, Brackets, &str); 2] = [("[", Brackets::Square, "]"), ("(", Brackets::Round, ")")];

const MATH_FUNCTIONS: [(&str, Function); 9] = [
    ("min", Function::Min),
    ("max", Function::Max),
    ("clamp", Function::Clamp),
    ("abs", Function::Abs),
    ("sign", Function::Sign),
    ("divide_and_round_up", Function::DivideUp),
    ("divide_and_round_down", Function::DivideDown),
    ("divide_and_round_nearest", Function::DivideNearest),
    ("wrap", Function::Wrap),
];

const FOLDS: [(&str, Fold); 6] = [("all", Fold::All), ("any", Fold::Any), ("count", Fold::Count), ("sum", Fold::Sum), ("min", Fold::Min), ("max", Fold::Max)];

const CLAIMS: [(&str, Function); 5] = [
    ("invariably", Function::Invariably),
    ("possibly", Function::Possibly),
    ("inevitably", Function::Inevitably),
    ("reaches", Function::Reaches),
    ("fires", Function::Fires),
];

const ASSIGNMENTS: [(&str, Option<Arithmetic>); 6] = [
    ("=", None),
    ("+=", Some(Arithmetic::Add)),
    ("-=", Some(Arithmetic::Subtract)),
    ("*=", Some(Arithmetic::Multiply)),
    ("/=", Some(Arithmetic::Divide)),
    ("%=", Some(Arithmetic::Remainder)),
];

// Which claims can stand here.
#[derive(Clone, Copy, PartialEq)]
enum Claims {
    None,
    // Inside `invariably` and `possibly`, about the state: `reaches`, `fires` and `inevitably`.
    Ahead,
    // Inside `inevitably`: a condition and no claim.
    Plain,
    All,
}

struct Parser<'t> {
    tokens: Vec<Token>,
    position: usize,
    keywords: Vec<Span>,
    claims: Claims,
    // Where a function of `math` is called first.
    math: Option<Span>,
    // The same for `fold`.
    fold: Option<Span>,
    errors: Vec<Diagnostic>,
    // The token that reading stopped at because of a mistake; it is not reported again.
    stopped: Option<usize>,
    tree: &'t mut Tree,
}

// What stands between two operands.
#[derive(Clone, Copy)]
enum Infix {
    Or,
    And,
    Compare(Operator),
    Arithmetic(Arithmetic),
}

impl Infix {
    // How tightly it binds, as in C#.
    fn level(self) -> u8 {
        match self {
            Infix::Or => 1,
            Infix::And => 2,
            Infix::Compare(Operator::Equal | Operator::NotEqual) => 3,
            Infix::Compare(_) => 4,
            Infix::Arithmetic(Arithmetic::Add | Arithmetic::Subtract) => 5,
            Infix::Arithmetic(_) => 6,
        }
    }
}

// What stands in front of an operand and binds tighter than anything between two.
enum Prefix {
    Negate,
    Not,
}

// The built-in functions.
#[derive(Clone, Copy, PartialEq)]
enum Function {
    Min,
    Max,
    Clamp,
    Abs,
    Sign,
    DivideUp,
    DivideDown,
    DivideNearest,
    Wrap,
    Invariably,
    Possibly,
    Inevitably,
    Reaches,
    Fires,
}

// A part of an expression that was started and waits for its operands.
enum Open {
    Prefix(Prefix, usize),
    Infix(Infix),
    Group(usize),
    // A fold whose body is being read, up to its `)`.
    Fold(Fold, Parameter, usize),
    // The arguments of a name or of a function, which are the operands from this one on.
    Arguments { path: Path, brackets: Brackets, first: usize },
    // With the claims that could stand where it was written.
    Call { function: Function, start: usize, first: usize, claims: Claims },
}

// An operand that was read, and whether it is a row of `&&` or `||` that can still grow.
type Operand = (usize, bool);

// A block that was started, for the statement it belongs to.
enum Block {
    Whole,
    // The whole block after its `}`.
    Done,
    Foreach(Parameter),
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


    // A reserved word is always its keyword; `print` is one only where what follows fits its grammar, and a name elsewhere.
    fn is_keyword(&self, word: &str) -> bool {
        if !self.is_word_at(0, word) {
            return false;
        }

        word != "print" || self.is_symbol_at(1, "(")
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

    fn report(&mut self, error: Diagnostic) {
        if self.stopped != Some(self.position) {
            self.errors.push(error);
            self.stopped = Some(self.position);
        }
    }

    // 1 for `{`, -1 for `}`, and 0 for anything else, also for the braces in a string.
    fn brace(&self, at: usize) -> i32 {
        match self.tokens[at].kind {
            TokenKind::Symbol("{") if at == 0 || !matches!(self.tokens[at - 1].kind, TokenKind::Text(_)) => 1,
            TokenKind::Symbol("}") if !matches!(self.tokens.get(at + 1), Some(Token { kind: TokenKind::Text(_), .. })) => -1,
            _ => 0,
        }
    }

    // Whether a declaration starts here, or a rule: nothing in a block looks like either.
    fn starts_another(&self) -> bool {
        let declares = ["import", "export", "enum", "start", "stage", "ending", "assert", "checkpoint"].iter().any(|word| self.is_word_at(0, word));
        let prefixed = (self.is_word_at(1, "rule") && ["fallback", "optional"].iter().any(|word| self.is_word_at(0, word))) || (self.is_word_at(0, "fallback") && self.is_word_at(1, "optional"));
        self.is_name_at(1) && (declares || self.is_word_at(0, "rule") || prefixed)
    }

    fn is_over(&self) -> bool {
        matches!(self.peek(), TokenKind::End) || self.starts_another()
    }

    // Goes on after a mistake in what started at this token: behind its `;` or its block, or in front of what comes next.
    fn skip(&mut self, start: usize, declaration: bool) {
        let mut depth: i32 = (start..self.position).map(|at| self.brace(at)).sum();
        // A `;` is missing in front of this.
        let types = ["bool", "int", "clamp", "const"].iter().any(|word| self.is_word_at(0, word)) && (self.is_name_at(1) || self.is_symbol_at(1, "["));
        if declaration && types && depth == 0 && self.position > start && !matches!(self.tokens[self.position - 1].kind, TokenKind::Symbol("(" | ",")) {
            return;
        }

        loop {
            if matches!(self.peek(), TokenKind::End) || (self.position > start && self.starts_another()) {
                break;
            }

            let brace = self.brace(self.position);
            // This closes what is around the mistake.
            if brace < 0 && depth <= 0 && !declaration {
                break;
            }

            depth += brace;
            let ends = depth <= 0 && (brace < 0 || self.is_symbol(";"));
            self.advance();
            if ends && !self.is_word_at(0, "else") {
                // `... = { ... };`
                if brace < 0 {
                    self.eat_symbol(";");
                }

                return;
            }
        }

        self.stopped = Some(self.position);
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

    // The name of something that stands where a value does: `true` and `false` are values themselves.
    fn value_name(&mut self) -> Result<Name, Diagnostic> {
        if let Some(word) = ["true", "false"].into_iter().find(|word| self.is_word_at(0, word)) {
            return Err(Diagnostic::error(format!("`{word}` is a value and cannot be a name here"), self.span(), "a bool value"));
        }

        self.name()
    }

    // A name, or `stage` for the current stage.
    fn word(&mut self) -> Result<Name, Diagnostic> {
        if let TokenKind::Word(text) = self.peek() {
            let (text, span) = (text.clone(), self.span());
            // Reported, and read as the name all the same, so that the rest of the declaration is read too.
            if RESERVED.contains(&text.as_str()) {
                self.errors.push(Diagnostic::error(format!("`{text}` is a keyword and cannot be a name"), span.clone(), "reserved"));
            }

            self.advance();
            return Ok(Name { text, span });
        }

        Err(self.unexpected("a name"))
    }

    // `module.name`.
    fn path(&mut self) -> Result<Path, Diagnostic> {
        let mut path = Path { around: Vec::new(), name: self.name()? };
        while self.eat_symbol(".") {
            let name = self.name()?;
            path.around.push(std::mem::replace(&mut path.name, name));
        }

        Ok(path)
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

    // `동료 x`, `int x` or `bool x`.
    fn parameter(&mut self) -> Result<Parameter, Diagnostic> {
        let type_name = if self.is_word_at(0, "int") {
            self.keyword();
            TypeName::Int
        } else if self.is_word_at(0, "bool") {
            self.keyword();
            TypeName::Bool
        } else {
            TypeName::Enum(self.path()?)
        };
        Ok(Parameter { type_name, name: self.value_name()? })
    }

    // `동료 x`: a parameter that goes through the constants of an enum, of a rule, a `foreach` or a fold.
    fn enum_parameter(&mut self) -> Result<Parameter, Diagnostic> {
        if ["int", "bool"].iter().any(|word| self.is_word_at(0, word)) {
            return Err(Diagnostic::error("only a function takes a `bool` or an `int` parameter", self.span(), "not an enum").note("name an enum: it goes through each of its constants"));
        }

        Ok(Parameter { type_name: TypeName::Enum(self.path()?), name: self.value_name()? })
    }

    // `fold.all(T x,`: the body follows, up to the `)`.
    fn fold_binder(&mut self, word: &str) -> Result<Parameter, Diagnostic> {
        self.expect_symbol("(")?;
        let parameter = self.enum_parameter()?;
        if self.is_symbol(")") {
            let kind = if let TypeName::Enum(path) = &parameter.type_name { path.name.text.as_str() } else { "T" };
            let note = format!("write `fold.{word}({kind} {}, ...)`", parameter.name.text);
            return Err(Diagnostic::error("the body of a fold goes inside its brackets, after a comma", self.span(), "expected `,`").note(note));
        }

        self.expect_symbol(",")?;
        Ok(parameter)
    }

    // `foreach (T x)`.
    fn binder(&mut self) -> Result<Parameter, Diagnostic> {
        self.keyword();
        self.expect_symbol("(")?;
        let parameter = self.enum_parameter()?;
        self.expect_symbol(")")?;
        Ok(parameter)
    }

    // `[동료 x, 장소 y]`: one instance of a rule for each combination of constants.
    fn optional_parameters(&mut self) -> Result<Vec<Parameter>, Diagnostic> {
        if self.eat_symbol("[") {
            return self.list("]", Self::enum_parameter);
        }

        Ok(Vec::new())
    }

    fn semicolon(&mut self) -> Result<(), Diagnostic> {
        self.expect_symbol(";")
    }

    // `= value` or `= { [constant] = value, ... }`, required on every variable and const: the first value, and the entries.
    fn initializer(&mut self, name: &Name, indexed: bool, example: &str) -> Result<(usize, Vec<Entry>), Diagnostic> {
        if self.eat_symbol("=") {
            if !self.is_symbol("{") {
                return Ok((self.expression()?, Vec::new()));
            }

            let entries = self.entries(name, indexed)?;
            return Ok((entries[0].value, entries));
        }

        Err(Diagnostic::error(format!("start value of `{}` is required", name.text), self.span(), "expected `=` here").note(format!("for example `{example}`")))
    }

    fn file(&mut self) -> Vec<Item> {
        let mut items = Vec::new();
        while !matches!(self.peek(), TokenKind::End) {
            let start = self.position;
            match self.item() {
                Ok(item) => items.push(item),
                Err(error) => {
                    self.report(error);
                    self.claims = Claims::None;
                    self.skip(start, true);
                }
            }
        }

        // With a mistake in the file, the `import` may be there.
        for (module, used) in [(MATH, self.math.take()), (FOLD, self.fold.take())] {
            let imported = items.iter().any(|item| matches!(&item.kind, ItemKind::Import(path) if path.alone() == Some(module)));
            if let Some(span) = used.filter(|_| !imported && self.errors.is_empty()) {
                self.errors.push(Diagnostic::error(format!("`{module}` is not imported in this file"), span, "here").note(format!("add `import {module};`")));
            }
        }

        items
    }

    fn item(&mut self) -> Result<Item, Diagnostic> {
        let specifier = self.is_word_at(0, "export").then(|| self.span());
        if specifier.is_some() {
            self.keyword();
        }

        let word = if let TokenKind::Word(word) = self.peek() { word.clone() } else { String::new() };
        if let Some(span) = &specifier
            && ["import", "start", "assert", "checkpoint"].contains(&word.as_str())
        {
            // The declaration itself is fine.
            self.errors.push(Diagnostic::error(format!("`{word}` cannot be exported"), span.clone(), "here").note("no other file can name it"));
        }

        let kind = self.declaration(&word)?;
        if let (Some(span), ItemKind::Placed(_)) = (&specifier, &kind) {
            self.errors.push(Diagnostic::error("a placed ending cannot be exported", span.clone(), "here").note("it is exported where it is written"));
        }

        Ok(Item { exported: specifier.is_some(), kind })
    }

    // One declaration, which starts with this word.
    fn declaration(&mut self, word: &str) -> Result<ItemKind, Diagnostic> {
        if !DECLARATION_WORDS.contains(&word) {
            // `동료 동행 = 도그미트;`: a declaration that starts with an enum name.
            if self.is_name_at(0) && (self.is_name_at(1) || self.is_symbol_at(1, ".")) {
                let type_name = self.path()?;
                // `동료 단짝(동료 x) { ... }`: a function that gives a constant of the enum.
                if self.is_name_at(0) && self.is_symbol_at(1, "(") {
                    return Ok(ItemKind::Function(self.function(TypeName::Enum(type_name))?));
                }

                return self.variable(VariableKind::Enum(type_name));
            }

            return Err(self.unexpected("a declaration").note(format!("declarations start with {DECLARATIONS}")));
        }

        self.keyword();
        Ok(match word {
            "import" => {
                let path = self.path()?;
                self.semicolon()?;
                ItemKind::Import(path)
            }
            "enum" => {
                let name = self.name()?;
                // `clamp` and `const` are reserved, and were reported as such.
                if ["bool", "int"].contains(&name.text.as_str()) {
                    return Err(Diagnostic::error(format!("an enum cannot be called `{}`", name.text), name.span, "part of a type").note("`bool` and `int` stand where a type is written"));
                }

                self.expect_symbol("{")?;
                let mut constants = vec![self.value_name()?];
                while self.eat_symbol(",") && !self.is_symbol("}") {
                    constants.push(self.value_name()?);
                }

                self.expect_symbol("}")?;
                ItemKind::Enum(name, constants)
            }
            "bool" if self.is_name_at(0) && self.is_symbol_at(1, "(") => ItemKind::Function(self.function(TypeName::Bool)?),
            "int" if self.is_name_at(0) && self.is_symbol_at(1, "(") => ItemKind::Function(self.function(TypeName::Int)?),
            "bool" => self.variable(VariableKind::Bool)?,
            "int" | "clamp" => {
                let clamp = word == "clamp";
                if clamp && !self.eat_keyword("int") {
                    return Err(self.unexpected("`int` after `clamp`"));
                }

                self.expect_symbol("[")?;
                let min = self.expression()?;
                self.expect_symbol(",")?;
                let max = self.expression()?;
                self.expect_symbol("]")?;
                self.variable(VariableKind::Int { min, max, clamp })?
            }
            "const" => ItemKind::Const(self.constant()?),
            "start" => {
                let path = self.path()?;
                self.semicolon()?;
                ItemKind::Start(path)
            }
            "stage" => {
                let name = self.name()?;
                self.expect_symbol("{")?;
                let mut rules = Vec::new();
                while !self.eat_symbol("}") {
                    let start = self.position;
                    match self.rule() {
                        Ok(rule) => rules.push(rule),
                        Err(error) => {
                            self.report(error);
                            self.skip(start, false);
                        }
                    }

                    // Without its `}`, the stage ends where the next declaration starts.
                    let is_rule = (0..3).any(|n| self.is_word_at(n, "rule"));
                    if self.is_over() && !is_rule {
                        let error = self.unexpected("`rule`, `fallback rule`, `optional rule`, `fallback optional rule` or `}`");
                        self.report(error);
                        break;
                    }
                }

                ItemKind::Stage(name, rules)
            }
            "ending" => {
                let path = self.path()?;
                if !path.around.is_empty() {
                    let note = "an ending of another file is placed by its name alone; its condition and block stay where it is written";
                    self.semicolon().map_err(|error| error.note(note))?;
                    return Ok(ItemKind::Placed(path));
                }

                let name = path.name;
                let condition = self.clause("when")?;
                let statements = if self.is_symbol("{") {
                    self.block()?
                } else {
                    self.semicolon()?;
                    Vec::new()
                };
                ItemKind::Ending(name, condition, statements)
            }
            "assert" => {
                // `assert invariably(...)`: without this, the claim would be read as the name.
                if self.is_symbol_at(1, "(") && CLAIMS.iter().any(|(word, _)| self.is_word_at(0, word)) {
                    return Err(self.unexpected("a name for the assert").note("for example `assert solvent invariably(caps > 0);`"));
                }

                let name = self.name()?;
                self.claims = Claims::All;
                let claim = self.expression()?;
                self.claims = Claims::None;
                self.semicolon()?;
                ItemKind::Assert(name, claim)
            }
            _ => {
                let name = self.name()?;
                ItemKind::Checkpoint(name, self.block()?)
            }
        })
    }

    // The rest of a variable declaration, after its type.
    fn variable(&mut self, kind: VariableKind) -> Result<ItemKind, Diagnostic> {
        let name = self.value_name()?;
        let indices = if self.eat_symbol("[") { self.list("]", Self::path)? } else { Vec::new() };
        let example = match &kind {
            VariableKind::Bool => format!("bool {} = false;", name.text),
            VariableKind::Int { .. } => format!("int[0, 10] {} = 0;", name.text),
            VariableKind::Enum(type_name) => format!("{} {} = <constant>;", type_name.name.text, name.text),
        };

        let (initial, entries) = self.initializer(&name, !indices.is_empty(), &example)?;
        self.semicolon()?;
        Ok(ItemKind::Variable(VariableDeclaration { name, indices, kind, initial, entries }))
    }

    // `bool name(T x) { statements }`, after its type.
    fn function(&mut self, type_name: TypeName) -> Result<FunctionDeclaration, Diagnostic> {
        let name = self.value_name()?;
        self.expect_symbol("(")?;
        let parameters = if self.eat_symbol(")") { Vec::new() } else { self.list(")", Self::parameter)? };
        let (start, first, mistakes) = (self.span().start, self.tree.statements.len(), self.errors.len());
        let statements = self.block()?;

        // Whether each statement always ends in a `return`; what is inside a statement stands before it.
        let mut returns: Vec<bool> = Vec::new();
        let any = |block: &[usize], returns: &[bool]| block.iter().any(|statement| returns[statement - first]);
        for statement in &self.tree.statements[first..] {
            returns.push(match statement {
                Statement::Return(..) => true,
                Statement::If(_, then, otherwise) => any(then, &returns) && any(otherwise, &returns),
                // Every enum has a constant, so the block runs at least once.
                Statement::Foreach(_, block) => any(block, &returns),
                _ => false,
            });
        }

        // A statement with a mistake may have been the `return`.
        if !any(&statements, &returns) && self.errors.len() == mistakes {
            self.errors.push(Diagnostic::error(format!("function `{}` can end without a `return`", name.text), name.span.clone(), "here").note("every way through its block has to reach a `return`"));
        }

        Ok(FunctionDeclaration { name, parameters, type_name, statements, block: start..self.previous_end() })
    }

    // `const bool name = condition;`, `const int name = number;` or `const 동료 name = constant;`, after the `const`.
    fn constant(&mut self) -> Result<ConstDeclaration, Diagnostic> {
        if self.is_name_at(0) && !self.is_name_at(1) && !self.is_symbol_at(1, ".") {
            return Err(self.unexpected("a type after `const`").note("for example `const int rent = 3;`"));
        }

        let type_name = if self.eat_keyword("bool") {
            TypeName::Bool
        } else if self.eat_keyword("int") {
            TypeName::Int
        } else {
            TypeName::Enum(self.path()?)
        };
        let (word, value) = match &type_name {
            TypeName::Bool => ("bool", "true"),
            TypeName::Int => ("int", "3"),
            TypeName::Enum(path) => (path.name.text.as_str(), "<constant>"),
        };
        let name = self.value_name()?;
        if self.is_symbol("(") {
            return Err(Diagnostic::error("a `const` takes no parameters", self.span(), "here").note(format!("write a function outside the stages: `{word} {}(...) {{ return ...; }}`", name.text)));
        }

        let indices = if self.eat_symbol("[") { self.list("]", Self::path)? } else { Vec::new() };
        let example = format!("const {word} {} = {value};", name.text);
        let (body, entries) = self.initializer(&name, !indices.is_empty(), &example)?;
        let whole = self.tree.expressions[body].span.start..self.previous_end();
        self.semicolon()?;
        Ok(ConstDeclaration { name, type_name, indices, body, entries, whole, changes: false })
    }

    // `{ [도그미트] = 2, [포크스] = 0 }`: a value for each instance, at least one.
    fn entries(&mut self, name: &Name, indexed: bool) -> Result<Vec<Entry>, Diagnostic> {
        if !indexed {
            return Err(Diagnostic::error(format!("`{}` has no index, so it takes one value", name.text), self.span(), "here").note(format!("declare one value for each constant of an enum: `{}[<enum>]`", name.text)));
        }

        self.expect_symbol("{")?;
        let mut entries = Vec::new();
        while entries.is_empty() || !self.eat_symbol("}") {
            let start = self.span().start;
            self.expect_symbol("[")?;
            let indices = self.list("]", Self::path)?;
            self.expect_symbol("=")?;
            let value = self.expression()?;
            entries.push(Entry { indices, value, span: start..self.previous_end() });
            if !self.eat_symbol(",") {
                self.expect_symbol("}")?;
                break;
            }
        }

        Ok(entries)
    }

    // `rule name[T x] limit(N) total(M) when(condition) { statements }`, with `fallback`, `optional` or both in front.
    fn rule(&mut self) -> Result<Rule, Diagnostic> {
        let fallback = self.eat_keyword("fallback");
        let optional = self.eat_keyword("optional");
        if optional && self.is_word_at(0, "fallback") {
            return Err(Diagnostic::error("`fallback` stands before `optional`", self.span(), "here").note("write `fallback optional rule`"));
        }

        if !self.eat_keyword("rule") {
            return Err(self.unexpected("`rule`, `fallback rule`, `optional rule`, `fallback optional rule` or `}`"));
        }

        let name = self.name()?;
        let parameters = self.optional_parameters()?;
        let mut rule = Rule { name, parameters, limit: None, total: None, fallback, optional, condition: None, statements: Vec::new() };
        if let Err(error) = self.clauses(&mut rule) {
            self.report(error);
            // The block is read all the same.
            while self.brace(self.position) == 0 && !self.is_over() {
                self.advance();
            }

            if !self.is_symbol("{") {
                self.stopped = Some(self.position);
                return Ok(rule);
            }
        }

        rule.statements = self.block()?;
        Ok(rule)
    }

    // What stands between the name of a rule and its block.
    fn clauses(&mut self, rule: &mut Rule) -> Result<(), Diagnostic> {
        for (word, at) in [("limit", &mut rule.limit), ("total", &mut rule.total)] {
            let span = self.span();
            *at = self.clause(word)?;
            if rule.optional && at.is_some() {
                return Err(Diagnostic::error(format!("an `optional rule` is decided once and takes no `{word}`"), span, "optional"));
            }
        }

        rule.condition = self.clause("when")?;

        for (word, given, after) in [("limit", rule.limit.is_some(), "`total` and `when`"), ("total", rule.total.is_some(), "`when`")] {
            if self.is_word_at(0, word) {
                let message = if given { format!("`{word}` is given twice") } else { format!("`{word}` stands before {after}") };
                return Err(Diagnostic::error(message, self.span(), "here").note("write `rule name limit(N) total(M) when(condition) { ... }`"));
            }
        }

        if self.is_symbol("(") {
            let note = format!("write `rule {}[<enum> x]`: one instance for each constant", rule.name.text);
            return Err(Diagnostic::error("the instances of a rule go in `[ ]`", self.span(), "not `( )`").note(note));
        }

        if self.is_symbol("{") { Ok(()) } else { Err(self.unexpected("`{`")) }
    }

    // `word(expression)`, if the word stands here.
    fn clause(&mut self, word: &str) -> Result<Option<usize>, Diagnostic> {
        if !self.eat_keyword(word) {
            return Ok(None);
        }

        if !self.eat_symbol("(") {
            return Err(Diagnostic::error(format!("the value of `{word}` goes in brackets"), self.span(), "expected `(`").note(format!("write `{word}(...)`")));
        }

        let value = self.expression()?;
        self.expect_symbol(")")?;
        Ok(Some(value))
    }

    // `{ statement; ... }`, possibly empty; a statement with a mistake is left out.
    fn block(&mut self) -> Result<Vec<usize>, Diagnostic> {
        self.expect_symbol("{")?;
        let mut open = vec![(Block::Whole, Vec::new())];
        while !open.is_empty() {
            if self.is_over() {
                let error = self.unexpected("`}`");
                self.report(error);
                return Ok(open.swap_remove(0).1);
            }

            let start = self.position;
            if let Err(error) = self.statement(&mut open) {
                self.report(error);
                // The `if` inside an `else if` closed, and its `else` is what went wrong.
                while matches!(open.last(), Some((Block::ElseIf(..), _))) {
                    open.pop();
                }

                self.skip(start, false);
            }

            if let [(Block::Done, _)] = open.as_slice() {
                return Ok(open.swap_remove(0).1);
            }
        }

        unreachable!("the whole block is returned when it closes")
    }

    // Reads up to the end of the next statement, or into or out of a block.
    fn statement(&mut self, open: &mut Vec<(Block, Vec<usize>)>) -> Result<(), Diagnostic> {
        if let Some((block, statements)) = open.last_mut() {
            if !self.eat_symbol("}") {
                if self.is_keyword("if") {
                    let condition = self.if_condition()?;
                    open.push((Block::Then(condition), Vec::new()));
                } else if self.is_keyword("foreach") {
                    let parameter = self.binder()?;
                    self.expect_symbol("{")?;
                    open.push((Block::Foreach(parameter), Vec::new()));
                } else {
                    let statement = self.simple_statement()?;
                    statements.push(self.add_statement(statement));
                }

                return Ok(());
            }

            if matches!(block, Block::Whole) {
                *block = Block::Done;
                return Ok(());
            }

            let (block, inside) = (std::mem::replace(block, Block::Done), std::mem::take(statements));
            open.pop();
            let statement = match block {
                Block::Foreach(parameter) => Statement::Foreach(parameter, inside),
                Block::Then(condition) if self.eat_keyword("else") => {
                    if self.is_keyword("if") {
                        let next = self.if_condition()?;
                        open.push((Block::ElseIf(condition, inside), Vec::new()));
                        open.push((Block::Then(next), Vec::new()));
                    } else {
                        self.expect_symbol("{")?;
                        open.push((Block::Else(condition, inside), Vec::new()));
                    }

                    return Ok(());
                }
                Block::Then(condition) => Statement::If(condition, inside, Vec::new()),
                Block::Else(condition, then) => Statement::If(condition, then, inside),
                Block::ElseIf(..) | Block::Whole | Block::Done => unreachable!("an `else if` ends with the statement after it"),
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

        Ok(())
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
        if self.eat_keyword("print") {
            self.expect_symbol("(")?;
            let pieces = self.text()?;
            self.expect_symbol(")")?;
            self.semicolon()?;
            return Ok(Statement::Print(pieces));
        }

        if self.is_word_at(0, "int") && self.is_symbol_at(1, "[") {
            let note = "write `int name = ...;`: only a variable of the story is kept in a range";
            return Err(Diagnostic::error("a value in a block has no range", self.span(), "here").note(note));
        }

        // `int 합 = 0;`: a value of the block that the statements after it can change.
        let changes = self.is_local_at();
        if changes || self.eat_keyword("const") {
            let mut declaration = self.constant()?;
            if !declaration.indices.is_empty() {
                return Err(Diagnostic::error("a value in a block takes no index", declaration.name.span, "here").note("declare the table outside the stages"));
            }

            declaration.changes = changes;
            return Ok(Statement::Local(declaration));
        }

        if self.eat_keyword("return") {
            let value = self.expression()?;
            let span = start..self.previous_end();
            self.semicolon()?;
            return Ok(Statement::Return(value, span));
        }

        if self.eat_keyword(STAGE) {
            self.expect_symbol("=")?;
            let stage = self.path()?;
            self.semicolon()?;
            return Ok(Statement::Move(stage));
        }

        let path = self.path()?;
        let (mut brackets, mut arguments) = (Brackets::None, Vec::new());
        if let Some((_, written, close)) = BRACKETS.into_iter().find(|(open, ..)| self.eat_symbol(open)) {
            brackets = written;
            if brackets != Brackets::Round || !self.eat_symbol(")") {
                arguments = self.list(close, Self::expression)?;
            }
        }

        let target = Reference { path, arguments, brackets, span: start..self.previous_end() };
        let Some((_, arithmetic)) = ASSIGNMENTS.into_iter().find(|(symbol, _)| self.is_symbol(symbol)) else {
            let n = &target.path.name.text;
            let hint = match self.peek() {
                TokenKind::Symbol("+" | "-" | "++" | "--") => format!("write `{n} += ...` or `{n} -= ...`"),
                _ => format!("write `{n} = true;` or `{n} = ...;`"),
            };

            let symbols: Vec<String> = ASSIGNMENTS.iter().map(|(symbol, _)| format!("`{symbol}`")).collect();
            return Err(self.unexpected(&symbols.join(", ")).note(hint));
        };

        self.advance();
        let value = self.expression()?;
        let span = start..self.previous_end();
        self.semicolon()?;
        Ok(Statement::Assign(target, arithmetic, value, span))
    }

    // Whether a value of a block is declared here: a type, then a name.
    fn is_local_at(&self) -> bool {
        if self.is_word_at(0, "bool") || self.is_word_at(0, "int") {
            return self.is_name_at(1);
        }

        // A statement that starts with a keyword is that statement.
        if RESERVED.iter().chain(&[STAGE]).any(|word| self.is_word_at(0, word)) {
            return false;
        }

        let mut n = 0;
        while self.is_name_at(n) && self.is_symbol_at(n + 1, ".") {
            n += 2;
        }

        self.is_name_at(n) && self.is_name_at(n + 1)
    }

    // `"text"` or `$"text {expression} text"`.
    fn text(&mut self) -> Result<Vec<Piece>, Diagnostic> {
        if let TokenKind::Quoted(text) = self.peek() {
            let pieces = vec![Piece::Text(text.clone())];
            self.advance();
            return Ok(pieces);
        }

        if !self.eat_symbol(OPEN_TEXT) {
            return Err(self.unexpected("a string").note("for example `print($\"caps: {caps}\");`"));
        }

        let mut pieces = Vec::new();
        loop {
            if let TokenKind::Text(text) = self.peek() {
                pieces.push(Piece::Text(text.clone()));
                self.advance();
            }

            if self.eat_symbol(CLOSE_TEXT) {
                return Ok(pieces);
            }

            self.expect_symbol("{")?;
            pieces.push(Piece::Value(self.expression()?));
            self.expect_symbol("}")?;
        }
    }

    fn add(&mut self, kind: ExpressionKind, span: Span) -> usize {
        self.tree.expressions.push(Expression { kind, span });
        self.tree.expressions.len() - 1
    }

    // From loosest to tightest: `||`, `&&`, `==` and `!=`, the other comparisons, `+` and `-`, `*`, `/` and `%`, and what stands in front of an operand.
    // The parts around the one being read wait in a list, not in calls, so any depth fits.
    fn expression(&mut self) -> Result<usize, Diagnostic> {
        let (mut operands, mut open): (Vec<Operand>, Vec<Open>) = (Vec::new(), Vec::new());
        loop {
            self.operand(&mut operands, &mut open)?;
            // Everything that ends before the next operand.
            loop {
                let infix = self.infix();
                let level = infix.map_or(0, Infix::level);
                while let Some(tighter) = open.pop_if(|open| match open {
                    Open::Prefix(..) => true,
                    Open::Infix(infix) => infix.level() >= level,
                    _ => false,
                }) {
                    self.apply(tighter, &mut operands);
                }

                if let Some(infix) = infix {
                    self.advance();
                    open.push(Open::Infix(infix));
                    break;
                }

                if matches!(open.last(), Some(Open::Arguments { .. } | Open::Call { .. })) && self.eat_symbol(",") {
                    break;
                }

                match open.pop() {
                    Some(Open::Fold(fold, parameter, start)) => {
                        self.expect_symbol(")")?;
                        let (body, _) = operands.pop().expect("a fold has a body");
                        operands.push((self.add(ExpressionKind::Fold(fold, parameter, body), start..self.previous_end()), false));
                    }
                    Some(Open::Group(start)) => {
                        self.expect_symbol(")")?;
                        if let Some((inside, grows)) = operands.last_mut() {
                            self.tree.expressions[*inside].span = start..self.previous_end();
                            *grows = false;
                        }
                    }
                    Some(Open::Arguments { path, brackets, first }) => {
                        self.expect_symbol(if brackets == Brackets::Square { "]" } else { ")" })?;
                        let span = path.span().start..self.previous_end();
                        let arguments = operands.drain(first..).map(|(argument, _)| argument).collect();
                        let reference = Reference { path, arguments, brackets, span: span.clone() };
                        operands.push((self.add(ExpressionKind::Name(reference), span), false));
                    }
                    Some(Open::Call { function, start, first, claims }) => {
                        self.expect_symbol(")")?;
                        self.claims = claims;
                        let arguments: Vec<usize> = operands.drain(first..).map(|(argument, _)| argument).collect();
                        let span = start..self.previous_end();
                        let kind = self.call(function, &arguments, &span)?;
                        operands.push((self.add(kind, span), false));
                    }
                    _ => return Ok(operands.pop().map_or(0, |(whole, _)| whole)),
                }
            }
        }
    }

    // Reads up to the end of the next number or name, whatever has to be opened on the way.
    fn operand(&mut self, operands: &mut Vec<Operand>, open: &mut Vec<Open>) -> Result<(), Diagnostic> {
        loop {
            let span = self.span();
            if let TokenKind::Integer(n) = *self.peek() {
                self.advance();
                operands.push((self.add(ExpressionKind::Integer(n), span), false));
                return Ok(());
            }

            let next = if self.eat_symbol("-") {
                Some(Open::Prefix(Prefix::Negate, span.start))
            } else if self.eat_symbol("!") {
                Some(Open::Prefix(Prefix::Not, span.start))
            } else if self.eat_symbol("(") {
                Some(Open::Group(span.start))
            } else if self.is_word_at(0, FOLD) && self.is_symbol_at(1, ".") {
                self.fold.get_or_insert(span.clone());
                self.keyword();
                self.advance();
                let Some((word, fold)) = FOLDS.into_iter().find(|(word, _)| self.is_word_at(0, word)) else {
                    return Err(self.unexpected("`all`, `any`, `count`, `sum`, `min` or `max`").note("these are the functions of `fold`"));
                };

                self.keyword();
                Some(Open::Fold(fold, self.fold_binder(word)?, span.start))
            } else if let Some(function) = self.built_in()? {
                self.expect_symbol("(")?;
                let claims = self.claims;
                if matches!(function, Function::Invariably | Function::Possibly) {
                    self.claims = Claims::Ahead;
                } else if function == Function::Inevitably {
                    self.claims = Claims::Plain;
                }

                Some(Open::Call { function, start: span.start, first: operands.len(), claims })
            } else {
                None
            };

            if let Some(next) = next {
                open.push(next);
                continue;
            }

            if !self.is_name_at(0) {
                return Err(self.unexpected("a value"));
            }

            if let Some((word, function)) = CLAIMS.into_iter().find(|(word, _)| self.is_word_at(0, word)) {
                let message = match (self.claims, function) {
                    (Claims::Ahead, _) => format!("`{word}` cannot stand inside another claim"),
                    (Claims::Plain, _) => format!("`{word}` cannot stand inside `inevitably`"),
                    (Claims::None, Function::Reaches | Function::Fires) => format!("`{word}` stands only in an `assert`"),
                    _ => format!("`{word}` stands only in an `assert`, around a condition"),
                };
                return Err(Diagnostic::error(message, span, "a claim").note("for example `assert escape_stays_open invariably(reaches(escape));`"));
            }

            if [STAGE, "true", "false"].iter().any(|word| self.is_word_at(0, word)) {
                self.keywords.push(span.clone());
            }

            // A built-in value is no name, so its word is taken as it is.
            let path = if [STAGE, "true", "false"].iter().any(|word| self.is_word_at(0, word)) {
                let Token { kind: TokenKind::Word(text), span } = self.advance() else {
                    unreachable!("a word was just seen")
                };

                Path { around: Vec::new(), name: Name { text, span } }
            } else {
                self.path()?
            };
            let written = BRACKETS.into_iter().find(|(open, ..)| self.eat_symbol(open)).map_or(Brackets::None, |(_, brackets, _)| brackets);
            if written != Brackets::None && !(written == Brackets::Round && self.eat_symbol(")")) {
                open.push(Open::Arguments { path, brackets: written, first: operands.len() });
                continue;
            }

            let span = if written == Brackets::None { path.span() } else { span.start..self.previous_end() };
            let reference = Reference { path, arguments: Vec::new(), brackets: written, span: span.clone() };
            operands.push((self.add(ExpressionKind::Name(reference), span), false));
            return Ok(());
        }
    }

    // The name of a built-in function that is called here.
    fn built_in(&mut self) -> Result<Option<Function>, Diagnostic> {
        if self.is_word_at(0, MATH) && self.is_symbol_at(1, ".") {
            let span = self.span();
            self.math.get_or_insert(span);
            self.keyword();
            self.advance();
            if let Some((_, function)) = MATH_FUNCTIONS.into_iter().find(|(word, _)| self.is_word_at(0, word)) {
                self.keyword();
                return Ok(Some(function));
            }

            let names: Vec<String> = MATH_FUNCTIONS.iter().map(|(word, _)| format!("`{word}`")).collect();
            return Err(self.unexpected(&names.join(", ")).note("these are the functions of `math`"));
        }

        let stands = |claims: Claims, function: Function| match claims {
            Claims::None | Claims::Plain => false,
            Claims::Ahead => matches!(function, Function::Reaches | Function::Fires | Function::Inevitably),
            Claims::All => true,
        };
        Ok(CLAIMS.into_iter().find(|(word, function)| stands(self.claims, *function) && self.eat_keyword(word)).map(|(_, function)| function))
    }

    // A built-in function with its arguments.
    fn call(&mut self, function: Function, arguments: &[usize], span: &Span) -> Result<ExpressionKind, Diagnostic> {
        let takes = match function {
            Function::Min | Function::Max | Function::DivideUp | Function::DivideDown | Function::DivideNearest => 2,
            Function::Clamp | Function::Wrap => 3,
            _ => 1,
        };
        let mut number = |n: i64| self.add(ExpressionKind::Integer(n), span.clone());
        let divide = match function {
            Function::DivideUp => Some(Arithmetic::DivideUp),
            Function::DivideDown => Some(Arithmetic::DivideDown),
            Function::DivideNearest => Some(Arithmetic::DivideNearest),
            _ => None,
        };
        match (function, divide, arguments) {
            (_, Some(arithmetic), &[a, b]) => return Ok(ExpressionKind::Arithmetic(arithmetic, a, b)),
            (Function::Abs, _, &[value]) => return Ok(ExpressionKind::Arithmetic(Arithmetic::Abs, value, number(0))),
            // The sign is the value kept between -1 and 1.
            (Function::Sign, _, &[value]) => return Ok(ExpressionKind::Clamp(Bounded::Clamp, [value, number(-1), number(1)])),
            (Function::Wrap, _, &[value, low, high]) => return Ok(ExpressionKind::Clamp(Bounded::Wrap, [value, low, high])),
            _ => {}
        }

        let wrong = |note: &str| Err(Diagnostic::error(format!("this function takes {takes} argument(s), got {}", arguments.len()), span.clone(), "wrong number of arguments").note(note));
        let argument = match (function, arguments) {
            (Function::Min, &[a, b]) => return Ok(ExpressionKind::Arithmetic(Arithmetic::Min, a, b)),
            (Function::Max, &[a, b]) => return Ok(ExpressionKind::Arithmetic(Arithmetic::Max, a, b)),
            (Function::Clamp, &[value, low, high]) => return Ok(ExpressionKind::Clamp(Bounded::Clamp, [value, low, high])),
            (Function::Min | Function::Max, _) => return wrong("write `math.min(a, b)`; for one value per constant, write `fold.min(T x, a[x])`"),
            (Function::Clamp, _) => return wrong("write `math.clamp(value, low, high)`"),
            (Function::Wrap, _) => return wrong("write `math.wrap(value, low, high)`"),
            (Function::DivideUp | Function::DivideDown | Function::DivideNearest, _) => return wrong("write `math.divide_and_round_up(a, b)`"),
            (Function::Abs | Function::Sign, _) => return wrong("it takes one number"),
            (_, &[argument]) => argument,
            _ => return wrong("it takes one condition or one name"),
        };

        let inside = &self.tree.expressions[argument];
        if let ExpressionKind::Name(Reference { arguments, brackets, .. }) = &inside.kind {
            let wrong = match (function, brackets) {
                (Function::Reaches, Brackets::Round | Brackets::Square) => Some(("an ending takes no arguments", "drop the brackets")),
                (Function::Fires, Brackets::Round) => Some(("a rule is not called: one instance of it is written with `[ ]`", "not `( )`")),
                (Function::Fires, Brackets::Square) if arguments.is_empty() => Some(("empty `[ ]`", "drop the `[ ]`")),
                _ => None,
            };
            if let Some((message, label)) = wrong {
                return Err(Diagnostic::error(message, inside.span.clone(), label));
            }
        }

        Ok(match (function, &inside.kind) {
            (Function::Invariably, _) => ExpressionKind::Invariably(argument),
            (Function::Possibly, _) => ExpressionKind::Possibly(argument),
            (Function::Inevitably, _) => ExpressionKind::Inevitably(argument),
            (Function::Reaches, ExpressionKind::Name(reference)) => ExpressionKind::Reaches(reference.clone()),
            (Function::Fires, ExpressionKind::Name(reference)) => ExpressionKind::Fires(reference.clone()),
            _ => {
                let wanted = if function == Function::Reaches { "an ending" } else { "a rule" };
                return Err(Diagnostic::error(format!("expected the name of {wanted}"), inside.span.clone(), "not a name"));
            }
        })
    }

    // Puts a prefix or an infix together with its operands.
    fn apply(&mut self, open: Open, operands: &mut Vec<Operand>) {
        let (right, right_grows) = operands.pop().expect("an operand was just read");
        let end = self.tree.expressions[right].span.end;
        let infix = match open {
            Open::Prefix(prefix, start) => {
                let kind = match prefix {
                    Prefix::Negate => ExpressionKind::Negate(right),
                    Prefix::Not => ExpressionKind::Not(right),
                };
                return operands.push((self.add(kind, start..end), false));
            }
            Open::Infix(infix) => infix,
            _ => unreachable!("only these bind to operands"),
        };

        let (left, grows) = operands.pop().expect("an infix follows an operand");
        // `a == b == c` would compare a bool with `c`, which is seldom what is meant.
        let compares = |side: usize, grows: bool| grows && matches!(self.tree.expressions[side].kind, ExpressionKind::Compare(..));
        if let Infix::Compare(_) = infix
            && (compares(left, grows) || compares(right, right_grows))
        {
            let span = self.tree.expressions[left].span.start..end;
            self.errors.push(Diagnostic::error("comparisons do not chain", span, "two comparisons in a row").note("write `a <= b && b <= c`, or put one of them in `( )`"));
        }

        let whole = &mut self.tree.expressions[left];
        if let (true, Infix::And, ExpressionKind::And(parts)) | (true, Infix::Or, ExpressionKind::Or(parts)) = (grows, infix, &mut whole.kind) {
            parts.push(right);
            whole.span.end = end;
            return operands.push((left, true));
        }

        let span = whole.span.start..end;
        let kind = match infix {
            Infix::And => ExpressionKind::And(vec![left, right]),
            Infix::Or => ExpressionKind::Or(vec![left, right]),
            Infix::Compare(operator) => ExpressionKind::Compare(operator, left, right),
            Infix::Arithmetic(arithmetic) => ExpressionKind::Arithmetic(arithmetic, left, right),
        };
        operands.push((self.add(kind, span), true));
    }

    fn infix(&self) -> Option<Infix> {
        let TokenKind::Symbol(symbol) = self.peek() else {
            return None;
        };

        Some(match *symbol {
            "||" => Infix::Or,
            "&&" => Infix::And,
            "==" => Infix::Compare(Operator::Equal),
            "!=" => Infix::Compare(Operator::NotEqual),
            ">=" => Infix::Compare(Operator::GreaterOrEqual),
            "<=" => Infix::Compare(Operator::LessOrEqual),
            ">" => Infix::Compare(Operator::Greater),
            "<" => Infix::Compare(Operator::Less),
            "+" => Infix::Arithmetic(Arithmetic::Add),
            "-" => Infix::Arithmetic(Arithmetic::Subtract),
            "*" => Infix::Arithmetic(Arithmetic::Multiply),
            "/" => Infix::Arithmetic(Arithmetic::Divide),
            "%" => Infix::Arithmetic(Arithmetic::Remainder),
            _ => return None,
        })
    }
}
