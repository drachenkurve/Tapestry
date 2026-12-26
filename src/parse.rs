use crate::diagnostic::Diagnostic;
use crate::lexer::{CLOSE_TEXT, OPEN_TEXT, Token, TokenKind, describe, tokenize};
use crate::syntax::{
    Arithmetic, Bounded, Brackets, ConstDeclaration, Entry, Expression, ExpressionKind, FOLD, Fold,
    FunctionDeclaration, Item, ItemKind, MATH, Name, Operator, Parameter, Path, Piece, Reference,
    Rule, STAGE, Span, Statement, Tree, TypeName, VariableDeclaration, VariableKind,
};

mod declaration;

mod expression;
mod statement;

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
    let mut parser = Parser {
        tokens,
        position: 0,
        keywords: Vec::new(),
        claims: Claims::None,
        math: None,
        fold: None,
        errors: Vec::new(),
        stopped: None,
        tree,
    };
    let items = parser.file();
    // What follows an unreadable character in its line may only be wrong because of it: the last one before it is on its line.
    let mut starts: Vec<usize> = errors.iter().map(|error| error.span.start).collect();
    starts.sort_unstable();
    let breaks: Vec<usize> = source
        .bytes()
        .enumerate()
        .filter(|&(_, byte)| byte == b'\n' || byte == b'\r')
        .map(|(i, _)| base + i)
        .collect();
    let line = |at: usize| breaks.partition_point(|&end| end < at);
    let caused = |at: usize| {
        starts
            .partition_point(|&start| start <= at)
            .checked_sub(1)
            .is_some_and(|last| line(starts[last]) == line(at))
    };
    errors.extend(
        parser
            .errors
            .into_iter()
            .filter(|error| !caused(error.span.start)),
    );
    errors.sort_by_key(|error| error.span.start);
    Parsed {
        items,
        keywords: parser.keywords,
        errors,
    }
}

// Whether a word can never be a name: one of the words below, or `stage`, the current stage.
pub fn is_reserved(word: &str) -> bool {
    word == STAGE || RESERVED.contains(&word)
}

// The words that give a story its shape; none of them can be a name.
const RESERVED: [&str; 29] = [
    "import",
    "export",
    "enum",
    "bool",
    "int",
    "const",
    "clamp",
    "start",
    "ending",
    "assert",
    "checkpoint",
    "rule",
    "fallback",
    "optional",
    "limit",
    "total",
    "when",
    "if",
    "else",
    "foreach",
    "return",
    "print",
    "invariably",
    "possibly",
    "inevitably",
    "ends",
    "fires",
    "true",
    "false",
];

const DECLARATION_WORDS: [&str; 11] = [
    "import",
    "enum",
    "bool",
    "int",
    "clamp",
    "const",
    "start",
    "stage",
    "ending",
    "assert",
    "checkpoint",
];

const DECLARATIONS: &str = "`import`, `export`, `enum`, `bool`, `int`, `clamp int`, an enum name, `const`, `start`, `stage`, `ending`, `assert` or `checkpoint`";

const BRACKETS: [(&str, Brackets, &str); 2] =
    [("[", Brackets::Square, "]"), ("(", Brackets::Round, ")")];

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

const FOLDS: [(&str, Fold); 6] = [
    ("all", Fold::All),
    ("any", Fold::Any),
    ("count", Fold::Count),
    ("sum", Fold::Sum),
    ("min", Fold::Min),
    ("max", Fold::Max),
];

const CLAIMS: [(&str, Function); 5] = [
    ("invariably", Function::Invariably),
    ("possibly", Function::Possibly),
    ("inevitably", Function::Inevitably),
    ("ends", Function::Ends),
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
    // In an assert, and inside any claim there.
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
    Ends,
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
    Arguments {
        path: Path,
        brackets: Brackets,
        first: usize,
    },
    // With the claims that could stand where it was written.
    Call {
        function: Function,
        start: usize,
        first: usize,
    },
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

    // Records a hit for highlighting.
    fn eat_keyword(&mut self, word: &str) -> bool {
        let hit = self.is_word_at(0, word);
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
            TokenKind::Symbol("{")
                if at == 0 || !matches!(self.tokens[at - 1].kind, TokenKind::Text(_)) =>
            {
                1
            }
            TokenKind::Symbol("}")
                if !matches!(
                    self.tokens.get(at + 1),
                    Some(Token {
                        kind: TokenKind::Text(_),
                        ..
                    })
                ) =>
            {
                -1
            }
            _ => 0,
        }
    }

    // Whether a declaration starts here, or a rule: nothing in a block looks like either.
    fn starts_another(&self) -> bool {
        let declares = [
            "import",
            "export",
            "enum",
            "start",
            "stage",
            "ending",
            "assert",
            "checkpoint",
        ]
        .iter()
        .any(|word| self.is_word_at(0, word));
        let prefixed = (self.is_word_at(1, "rule")
            && ["fallback", "optional"]
                .iter()
                .any(|word| self.is_word_at(0, word)))
            || (self.is_word_at(0, "fallback")
                && ["optional", "ending"]
                    .iter()
                    .any(|word| self.is_word_at(1, word)));
        self.is_name_at(1) && (declares || self.is_word_at(0, "rule") || prefixed)
    }

    fn is_over(&self) -> bool {
        matches!(self.peek(), TokenKind::End) || self.starts_another()
    }

    // Goes on after a mistake in what started at this token: behind its `;` or its block, or in front of what comes next.
    fn skip(&mut self, start: usize, declaration: bool) {
        let mut depth: i32 = (start..self.position).map(|at| self.brace(at)).sum();
        // A `;` is missing in front of this.
        let types = ["bool", "int", "clamp", "const"]
            .iter()
            .any(|word| self.is_word_at(0, word))
            && (self.is_name_at(1) || self.is_symbol_at(1, "["));
        if declaration
            && types
            && depth == 0
            && self.position > start
            && !matches!(
                self.tokens[self.position - 1].kind,
                TokenKind::Symbol("(" | ",")
            )
        {
            return;
        }

        loop {
            if matches!(self.peek(), TokenKind::End)
                || (self.position > start && self.starts_another())
            {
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
        Diagnostic::error(
            format!("expected {wanted}, found {}", describe(self.peek())),
            self.span(),
            "here",
        )
    }

    fn expect_symbol(&mut self, symbol: &str) -> Result<(), Diagnostic> {
        if self.eat_symbol(symbol) {
            return Ok(());
        }

        Err(self.unexpected(&format!("`{symbol}`")))
    }

    fn name(&mut self) -> Result<Name, Diagnostic> {
        if self.is_word_at(0, STAGE) {
            return Err(Diagnostic::error(
                "`stage` is the current stage and cannot be a name here",
                self.span(),
                "reserved",
            )
            .note("read it with `stage == <name>` and change it with `stage = <name>;`"));
        }

        self.word()
    }

    // The name of something that stands where a value does: `true` and `false` are values themselves.
    fn value_name(&mut self) -> Result<Name, Diagnostic> {
        if let Some(word) = ["true", "false"]
            .into_iter()
            .find(|word| self.is_word_at(0, word))
        {
            return Err(Diagnostic::error(
                format!("`{word}` is a value and cannot be a name here"),
                self.span(),
                "a bool value",
            ));
        }

        self.name()
    }

    // A name, or `stage` for the current stage.
    fn word(&mut self) -> Result<Name, Diagnostic> {
        if let TokenKind::Word(text) = self.peek() {
            let (text, span) = (text.clone(), self.span());
            // Reported, and read as the name all the same, so that the rest of the declaration is read too.
            if RESERVED.contains(&text.as_str()) {
                self.errors.push(Diagnostic::error(
                    format!("`{text}` is a keyword and cannot be a name"),
                    span.clone(),
                    "reserved",
                ));
            }

            self.advance();
            return Ok(Name { text, span });
        }

        Err(self.unexpected("a name"))
    }

    // `module.name`.
    fn path(&mut self) -> Result<Path, Diagnostic> {
        let mut path = Path {
            around: Vec::new(),
            name: self.name()?,
        };
        while self.eat_symbol(".") {
            let name = self.name()?;
            path.around.push(std::mem::replace(&mut path.name, name));
        }

        Ok(path)
    }

    // Comma list up to the closing symbol, after the opening one was eaten.
    fn list<T>(
        &mut self,
        close: &str,
        mut item: impl FnMut(&mut Self) -> Result<T, Diagnostic>,
    ) -> Result<Vec<T>, Diagnostic> {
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
        Ok(Parameter {
            type_name,
            name: self.value_name()?,
        })
    }

    // `동료 x`: a parameter that goes through the constants of an enum, of a rule, a `foreach` or a fold.
    fn enum_parameter(&mut self) -> Result<Parameter, Diagnostic> {
        if ["int", "bool"].iter().any(|word| self.is_word_at(0, word)) {
            return Err(Diagnostic::error(
                "only a function takes a `bool` or an `int` parameter",
                self.span(),
                "not an enum",
            )
            .note("name an enum: it goes through each of its constants"));
        }

        Ok(Parameter {
            type_name: TypeName::Enum(self.path()?),
            name: self.value_name()?,
        })
    }

    // `fold.all(T x,`: the body follows, up to the `)`.
    fn fold_binder(&mut self, word: &str) -> Result<Parameter, Diagnostic> {
        self.expect_symbol("(")?;
        let parameter = self.enum_parameter()?;
        if self.is_symbol(")") {
            let kind = if let TypeName::Enum(path) = &parameter.type_name {
                path.name.text.as_str()
            } else {
                "T"
            };
            let note = format!("write `fold.{word}({kind} {}, ...)`", parameter.name.text);
            return Err(Diagnostic::error(
                "the body of a fold goes inside its brackets, after a comma",
                self.span(),
                "expected `,`",
            )
            .note(note));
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
    fn initializer(
        &mut self,
        name: &Name,
        indexed: bool,
        example: &str,
    ) -> Result<(usize, Vec<Entry>), Diagnostic> {
        if self.eat_symbol("=") {
            if !self.is_symbol("{") {
                return Ok((self.expression()?, Vec::new()));
            }

            let entries = self.entries(name, indexed)?;
            return Ok((entries[0].value, entries));
        }

        Err(Diagnostic::error(
            format!("start value of `{}` is required", name.text),
            self.span(),
            "expected `=` here",
        )
        .note(format!("for example `{example}`")))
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
            let imported = items.iter().any(
                |item| matches!(&item.kind, ItemKind::Import(path) if path.alone() == Some(module)),
            );
            if let Some(span) = used.filter(|_| !imported && self.errors.is_empty()) {
                self.errors.push(
                    Diagnostic::error(
                        format!("`{module}` is not imported in this file"),
                        span,
                        "here",
                    )
                    .note(format!("add `import {module};`")),
                );
            }
        }

        items
    }

    fn item(&mut self) -> Result<Item, Diagnostic> {
        let specifier = self.is_word_at(0, "export").then(|| self.span());
        if specifier.is_some() {
            self.keyword();
        }

        // `fallback ending name;`: the ending of the end states that no other ending matches.
        let fallback =
            (self.is_word_at(0, "fallback") && self.is_word_at(1, "ending")).then(|| self.span());
        if fallback.is_some() {
            self.keyword();
        }

        let word = if let TokenKind::Word(word) = self.peek() {
            word.clone()
        } else {
            String::new()
        };
        if let Some(span) = &specifier
            && ["import", "start", "assert", "checkpoint"].contains(&word.as_str())
        {
            // The declaration itself is fine.
            self.errors.push(
                Diagnostic::error(format!("`{word}` cannot be exported"), span.clone(), "here")
                    .note("no other file can name it"),
            );
        }

        let mut kind = self.declaration(&word)?;
        match (&mut kind, fallback) {
            (ItemKind::Ending(_, Some(condition), ..), Some(_)) => {
                let span = self.tree.expressions[*condition].span.clone();
                self.errors.push(
                    Diagnostic::error("a fallback ending takes no condition", span, "a condition")
                        .note("it matches where no other ending does"),
                );
            }
            (ItemKind::Ending(.., is_fallback), Some(_)) => *is_fallback = true,
            _ => {}
        }

        Ok(Item {
            exported: specifier.is_some(),
            kind,
        })
    }
}
