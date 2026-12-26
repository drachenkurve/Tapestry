use std::ops::Range;

pub type Span = Range<usize>;

// The one reserved word.
pub const STAGE: &str = "stage";
// The built-in module of functions on numbers.
pub const MATH: &str = "math";
pub const FOLD: &str = "fold";
// The modules that come with the language.
pub const BUILT_IN: [&str; 2] = [MATH, FOLD];

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Operator {
    Equal,
    NotEqual,
    GreaterOrEqual,
    LessOrEqual,
    Greater,
    Less,
}

impl Operator {
    pub fn evaluate<T: Ord>(self, a: T, b: T) -> bool {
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

// What makes one number of two: `+`, `-`, `*`, `/`, `%` and the functions of `math` that take two.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Arithmetic {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
    Min,
    Max,
    // Division that rounds up, down or to the nearest number, whatever the signs; halves go away from zero.
    DivideUp,
    DivideDown,
    DivideNearest,
    // The size of the left side; the right side is 0 and only keeps the shape of two sides.
    Abs,
}

// How `math.clamp` and `math.wrap` keep a value between two bounds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Bounded {
    // At the nearer bound.
    Clamp,
    // Around a ring of the numbers from the low bound to the high one, both included.
    Wrap,
}

#[derive(Debug, Clone)]
pub struct Name {
    pub text: String,
    pub span: Span,
}

// A name with the modules or the stage in front of it: `state.caps`, `night.sleep`.
#[derive(Debug, Clone)]
pub struct Path {
    pub around: Vec<Name>,
    pub name: Name,
}

impl Path {
    pub fn span(&self) -> Span {
        self.around.first().unwrap_or(&self.name).span.start..self.name.span.end
    }

    // The name alone, if nothing stands in front of it.
    pub fn alone(&self) -> Option<&str> {
        self.around.is_empty().then_some(self.name.text.as_str())
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Brackets {
    None,
    Round,
    Square,
}

// `name`, `name[a, b]` for an indexed variable, and `name(a, b)` for a function or a rule.
#[derive(Debug, Clone)]
pub struct Reference {
    pub path: Path,
    // Expressions of the tree.
    pub arguments: Vec<usize>,
    pub brackets: Brackets,
    pub span: Span,
}

impl Reference {
    // The built-in `stage`: the stage the play is in, available everywhere.
    pub fn is_stage(&self) -> bool {
        self.path.alone() == Some(STAGE) && self.brackets == Brackets::None
    }
}

// `동료 x`: a parameter of a rule or function, or the variable of a fold or `foreach`.
#[derive(Debug, Clone)]
pub struct Parameter {
    // An enum; in a function it can also be an `int` or a `bool`.
    pub type_name: TypeName,
    pub name: Name,
}

// What `fold.word(T x, ...)` makes of the values of its body, one for each constant of the enum.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Fold {
    All,
    Any,
    Count,
    Sum,
    Min,
    Max,
}

// Everything that can hold more of itself, each part named by its place here.
// Parts in place of boxes: nothing that walks, copies or drops a story has to recurse, however deep it nests.
#[derive(Debug, Default)]
pub struct Tree {
    pub expressions: Vec<Expression>,
    pub statements: Vec<Statement>,
}

#[derive(Debug, Clone)]
pub struct Expression {
    pub kind: ExpressionKind,
    pub span: Span,
}

// Grounding checks the types; the parser only knows the shapes.
#[derive(Debug, Clone)]
pub enum ExpressionKind {
    Integer(i64),
    Name(Reference),
    Negate(usize),
    Not(usize),
    Arithmetic(Arithmetic, usize, usize),
    Compare(Operator, usize, usize),
    // A row of `&&` or `||` is one part, however long.
    And(Vec<usize>),
    Or(Vec<usize>),
    Fold(Fold, Parameter, usize),
    // `math.clamp(value, low, high)` and `math.wrap(value, low, high)`.
    Clamp(Bounded, [usize; 3]),
    // Claims about the whole search, only in an `assert`: the condition holds in every reachable state, or in some.
    Invariably(usize),
    Possibly(usize),
    // Every play from the state comes to a state where the condition holds.
    Inevitably(usize),
    // The play has ended here, in this ending or in any.
    Ends(Option<Reference>),
    // The rule can fire here; with a condition, some firing of it here leads to a state where the condition holds.
    Fires(Reference, Option<usize>),
}

impl Tree {
    // The stage that `stage == <name>` or `stage != <name>` names, on either side; an error if it compares `stage` with anything else.
    pub fn stage_test(
        &self,
        operator: Operator,
        left: usize,
        right: usize,
    ) -> Option<Result<&Path, ()>> {
        let name = |side: usize| {
            if let ExpressionKind::Name(reference) = &self.expressions[side].kind {
                Some(reference)
            } else {
                None
            }
        };
        let is_stage = |side: usize| name(side).is_some_and(Reference::is_stage);
        let other = match (is_stage(left), is_stage(right)) {
            (false, false) => return None,
            (true, _) => right,
            (false, true) => left,
        };

        Some(match (name(other), operator) {
            (Some(name), Operator::Equal | Operator::NotEqual)
                if name.brackets == Brackets::None && !name.is_stage() =>
            {
                Ok(&name.path)
            }
            _ => Err(()),
        })
    }
}

// A part of a string that `print` shows.
#[derive(Debug, Clone)]
pub enum Piece {
    Text(String),
    Value(usize),
}

#[derive(Debug, Clone)]
pub enum Statement {
    // `stage = name;`: the play goes on in that stage; the statements after it still run.
    Move(Path),
    // `x = value;`, or `x += value;` and the like with what it does.
    Assign(Reference, Option<Arithmetic>, usize, Span),
    If(usize, Vec<usize>, Vec<usize>),
    // `foreach (T x) { ... }`: the block once per constant.
    Foreach(Parameter, Vec<usize>),
    Print(Vec<Piece>),
    // `const int x = value;` in a block: the value at that line, for the rest of the block.
    Local(ConstDeclaration),
    // `return value;`: only in a function.
    Return(usize, Span),
}

#[derive(Debug, Clone)]
pub struct Rule {
    pub name: Name,
    pub parameters: Vec<Parameter>,
    // Each instance fires at most this many times.
    pub limit: Option<usize>,
    // All instances together fire at most this many times.
    pub total: Option<usize>,
    // Fires only when no ordinary rule of the stage applies.
    pub fallback: bool,
    // A choice the player can also decline; either way it is decided once.
    pub optional: bool,
    pub condition: Option<usize>,
    pub statements: Vec<usize>,
}

#[derive(Debug, Clone)]
pub enum VariableKind {
    Bool,
    Int { min: usize, max: usize, clamp: bool },
    Enum(Path),
}

// `[도그미트] = 2`: the value of one instance of an indexed declaration, in `{ }`.
#[derive(Debug, Clone)]
pub struct Entry {
    // The constant for each index.
    pub indices: Vec<Path>,
    pub value: usize,
    pub span: Span,
}

// Every value of a declaration: the one it has, or those of its entries.
pub fn values_of(one: usize, entries: &[Entry]) -> impl Iterator<Item = usize> {
    let one = entries.is_empty().then_some(one);
    one.into_iter()
        .chain(entries.iter().map(|entry| entry.value))
}

// `bool 떠남[동료] = false;`, `clamp int[0, 30] 캡 = 5;` or `동료 동행 = 도그미트;`.
#[derive(Debug, Clone)]
pub struct VariableDeclaration {
    pub name: Name,
    pub indices: Vec<Path>,
    pub kind: VariableKind,
    // The one start value, or the first of the entries.
    pub initial: usize,
    // A value for each instance, if they are written one by one.
    pub entries: Vec<Entry>,
}

// The type that a const or a function is declared with.
#[derive(Debug, Clone)]
pub enum TypeName {
    Bool,
    Int,
    Enum(Path),
}

// `const int 월세 = 3;`, or with an index a table: `const int 값[상점] = { [고물상] = 3, [술집] = 5 };`.
#[derive(Debug, Clone)]
pub struct ConstDeclaration {
    pub name: Name,
    pub type_name: TypeName,
    pub indices: Vec<Path>,
    // The one value, or the first of the entries.
    pub body: usize,
    pub entries: Vec<Entry>,
    // From its first value to the end of the last.
    pub whole: Span,
    // A value of a block written without `const`, which statements after it can change.
    pub changes: bool,
}

// `bool 친함(동료 x) { return 호감[x] >= 2; }`: worked out at every call.
#[derive(Debug, Clone)]
pub struct FunctionDeclaration {
    pub name: Name,
    pub parameters: Vec<Parameter>,
    pub type_name: TypeName,
    pub statements: Vec<usize>,
    // The whole block.
    pub block: Span,
}

#[derive(Debug, Clone)]
pub struct Item {
    pub exported: bool,
    pub kind: ItemKind,
}

#[derive(Debug, Clone)]
pub enum ItemKind {
    Import(Path),
    Enum(Name, Vec<Name>),
    Variable(VariableDeclaration),
    Const(ConstDeclaration),
    Function(FunctionDeclaration),
    Start(Path),
    Stage(Name, Vec<Rule>),
    // With its condition, the block that prints when a play ends in it, and whether it is the `fallback ending`.
    Ending(Name, Option<usize>, Vec<usize>, bool),
    Assert(Name, usize),
    Checkpoint(Name, Vec<usize>),
}
