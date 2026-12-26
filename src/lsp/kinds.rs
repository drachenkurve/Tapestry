use super::*;

pub const KEYWORDS: [&str; 32] = [
    "import",
    "export",
    "enum",
    "bool",
    "int",
    "const",
    "start",
    "stage",
    "rule",
    "fallback",
    "optional",
    "limit",
    "total",
    "when",
    "clamp",
    "ending",
    "assert",
    "checkpoint",
    "math",
    "fold",
    "if",
    "else",
    "foreach",
    "print",
    "return",
    "true",
    "false",
    "invariably",
    "possibly",
    "inevitably",
    "ends",
    "fires",
];

pub(super) const TOKEN_TYPES: [&str; 12] = [
    "keyword",
    "type",
    "enumMember",
    "variable",
    "property",
    "function",
    "namespace",
    "method",
    "event",
    "macro",
    "class",
    "parameter",
];

// Bit 0: declaration, bit 1: read only.
pub(super) const TOKEN_MODIFIERS: [&str; 2] = ["declaration", "readonly"];

// Token type and extra modifier bits for a symbol kind.
pub(super) fn token_type(kind: SymbolKind) -> (u32, u32) {
    match kind {
        SymbolKind::Enum => (1, 0),
        SymbolKind::Constant => (2, 0),
        SymbolKind::Bool => (3, 0),
        SymbolKind::Variable => (4, 0),
        SymbolKind::Const | SymbolKind::Local => (4, 2),
        SymbolKind::Function => (5, 0),
        SymbolKind::Stage | SymbolKind::Module => (6, 0),
        SymbolKind::Rule => (7, 0),
        SymbolKind::Ending => (8, 0),
        SymbolKind::Assertion => (9, 0),
        SymbolKind::Checkpoint => (10, 0),
        SymbolKind::Parameter => (11, 0),
    }
}

pub(super) fn outline_kind(kind: SymbolKind) -> lsp::SymbolKind {
    match kind {
        SymbolKind::Enum => lsp::SymbolKind::ENUM,
        SymbolKind::Constant => lsp::SymbolKind::ENUM_MEMBER,
        SymbolKind::Bool => lsp::SymbolKind::BOOLEAN,
        SymbolKind::Variable => lsp::SymbolKind::NUMBER,
        SymbolKind::Const | SymbolKind::Local => lsp::SymbolKind::CONSTANT,
        SymbolKind::Function => lsp::SymbolKind::FUNCTION,
        SymbolKind::Stage => lsp::SymbolKind::NAMESPACE,
        SymbolKind::Rule => lsp::SymbolKind::METHOD,
        SymbolKind::Ending => lsp::SymbolKind::EVENT,
        SymbolKind::Assertion => lsp::SymbolKind::CONSTANT,
        SymbolKind::Checkpoint => lsp::SymbolKind::OBJECT,
        SymbolKind::Parameter => lsp::SymbolKind::VARIABLE,
        SymbolKind::Module => lsp::SymbolKind::MODULE,
    }
}

pub(super) fn completion_kind(kind: SymbolKind) -> lsp::CompletionItemKind {
    match kind {
        SymbolKind::Enum => lsp::CompletionItemKind::ENUM,
        SymbolKind::Constant => lsp::CompletionItemKind::ENUM_MEMBER,
        SymbolKind::Bool | SymbolKind::Parameter => lsp::CompletionItemKind::VARIABLE,
        SymbolKind::Variable => lsp::CompletionItemKind::FIELD,
        SymbolKind::Const | SymbolKind::Local => lsp::CompletionItemKind::CONSTANT,
        SymbolKind::Function => lsp::CompletionItemKind::FUNCTION,
        SymbolKind::Stage | SymbolKind::Module => lsp::CompletionItemKind::MODULE,
        SymbolKind::Rule => lsp::CompletionItemKind::METHOD,
        SymbolKind::Ending | SymbolKind::Assertion | SymbolKind::Checkpoint => {
            lsp::CompletionItemKind::EVENT
        }
    }
}
