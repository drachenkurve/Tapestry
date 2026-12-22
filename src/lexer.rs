use crate::diagnostic::Diagnostic;
use crate::parse::Span;

// Two-character symbols come first so `+=` wins over `+`, `::` over `:` and `!=` over `!`.
// `++` and `--` are in no grammar; as symbols of their own they are errors, as a C++ reader expects, not two signs.
const SYMBOLS: [&str; 27] = ["..", "::", "++", "--", ">=", "<=", "==", "!=", "&&", "||", "+=", "-=", "{", "}", "(", ")", "[", "]", ":", ";", ",", "+", "-", "=", ">", "<", "!"];

// An `int` holds what a 32-bit C++ `int` does, so sums of them cannot overflow the 64 bits they are computed in.
pub const INT: std::ops::RangeInclusive<i64> = i32::MIN as i64..=i32::MAX as i64;
pub const INT_NOTE: &str = "an `int` holds -2147483648 to 2147483647";

// Keywords are contextual, so every word is a Word here and the parser decides by position.
#[derive(Debug, Clone, PartialEq)]
pub enum TokenKind {
    Word(String),
    Integer(i64),
    Quoted(String),
    Symbol(&'static str),
    End,
}

#[derive(Debug, Clone)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

pub fn describe(kind: &TokenKind) -> String {
    match kind {
        TokenKind::Word(text) => format!("`{text}`"),
        TokenKind::Integer(n) => format!("`{n}`"),
        TokenKind::Quoted(text) => format!("\"{text}\""),
        TokenKind::Symbol(symbol) => format!("`{symbol}`"),
        TokenKind::End => "end of file".to_string(),
    }
}

// `base` shifts every span so all files share one offset space.
pub fn tokenize(source: &str, base: usize) -> Result<Vec<Token>, Diagnostic> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < source.len() {
        let rest = &source[i..];
        let c = rest.chars().next().unwrap();
        let at = base + i;
        if c.is_whitespace() {
            i += c.len_utf8();
            continue;
        }

        if rest.starts_with("//") {
            i += rest.find('\n').unwrap_or(rest.len());
            continue;
        }

        if let Some(body) = rest.strip_prefix("/*") {
            let Some(end) = body.find("*/") else {
                return Err(Diagnostic::error("unterminated comment", at..at + 2, "comment starts here"));
            };

            i += end + 4;
            continue;
        }

        let (kind, length) = if c == '"' {
            let Some(length) = rest[1..].find(['"', '\n']).filter(|&n| rest[1 + n..].starts_with('"')) else {
                return Err(Diagnostic::error("unterminated string", at..at + 1, "string starts here"));
            };

            (TokenKind::Quoted(rest[1..1 + length].to_string()), length + 2)
        } else if c.is_ascii_digit() {
            // Takes in letters too, so `0x10` and `1_000` are one wrong number and not a number and a name.
            let length = rest.find(|ch: char| !unicode_ident::is_xid_continue(ch)).unwrap_or(rest.len());
            let text = &rest[..length];
            // C++ reads a leading 0 as octal.
            if !text.bytes().all(|b| b.is_ascii_digit()) || (text.len() > 1 && text.starts_with('0')) {
                return Err(Diagnostic::error(format!("invalid number `{text}`"), at..at + length, "here").note("write a number in plain decimal digits, such as `1000`"));
            }

            let Some(n) = text.parse::<i64>().ok().filter(|n| INT.contains(n)) else {
                return Err(Diagnostic::error("number is too large", at..at + length, "here").note(INT_NOTE));
            };

            (TokenKind::Integer(n), length)
        } else if c == '_' || unicode_ident::is_xid_start(c) {
            // Names follow the same Unicode rule as Rust and Python identifiers, so Hangul works.
            let length = rest.find(|ch: char| !unicode_ident::is_xid_continue(ch)).unwrap_or(rest.len());
            (TokenKind::Word(rest[..length].to_string()), length)
        } else if let Some(symbol) = SYMBOLS.iter().find(|s| rest.starts_with(**s)) {
            (TokenKind::Symbol(symbol), symbol.len())
        } else {
            return Err(Diagnostic::error(format!("unexpected character `{c}`"), at..at + c.len_utf8(), "here"));
        };

        out.push(Token { kind, span: at..at + length });
        i += length;
    }

    out.push(Token { kind: TokenKind::End, span: base + source.len()..base + source.len() });
    Ok(out)
}
