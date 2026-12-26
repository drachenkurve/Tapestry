use crate::diagnostic::Diagnostic;
use crate::syntax::Span;

// Two-character symbols come first so `+=` wins over `+` and `!=` over `!`.
// `++` and `--` are in no grammar; as symbols of their own they are errors, not two signs.
const SYMBOLS: [&str; 31] = [
    "++", "--", ">=", "<=", "==", "!=", "&&", "||", "+=", "-=", "*=", "/=", "%=", "{", "}", "(",
    ")", "[", "]", ";", ",", "+", "-", "*", "/", "%", "=", ">", "<", "!", ".",
];

// The two ends of an interpolated string: `$"caps: {caps}"` is `$"`, a text, `{`, the words of the expression, `}`, a text and `"`.
pub const OPEN_TEXT: &str = "$\"";
pub const CLOSE_TEXT: &str = "\"";

// An `int` holds what a C# `int` does, and numbers are worked out in 64 bits.
pub const INT: std::ops::RangeInclusive<i64> = i32::MIN as i64..=i32::MAX as i64;
pub const INT_NOTE: &str = "an `int` holds -2147483648 to 2147483647";

// Keywords are contextual, so every word is a Word here and the parser decides by position.
#[derive(Debug, Clone, PartialEq)]
pub enum TokenKind {
    Word(String),
    Integer(i64),
    Quoted(String),
    // A piece of an interpolated string outside its `{ }`.
    Text(String),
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
        TokenKind::Quoted(text) | TokenKind::Text(text) => format!("\"{text}\""),
        TokenKind::Symbol(symbol) => format!("`{symbol}`"),
        TokenKind::End => "end of file".to_string(),
    }
}

// The text up to the closing quote or, in an interpolated string, up to the next `{`, and how long it is written.
fn text(source: &str, at: usize, interpolated: bool) -> Result<(String, usize), Diagnostic> {
    let mut out = String::new();
    let mut characters = source.char_indices().peekable();
    while let Some((i, c)) = characters.next() {
        let next = characters.peek().map(|(_, next)| *next);
        match c {
            '\n' | '\r' => break,
            '"' => return Ok((out, i)),
            '\\' => match next {
                Some(escaped @ ('"' | '\\')) => {
                    out.push(escaped);
                    characters.next();
                }
                _ => {
                    return Err(
                        Diagnostic::error("unknown escape", at + i..at + i + 1, "here")
                            .note("write `\\\"` for a quote and `\\\\` for a backslash"),
                    );
                }
            },
            '{' | '}' if interpolated && next == Some(c) => {
                out.push(c);
                characters.next();
            }
            '{' if interpolated => return Ok((out, i)),
            '}' if interpolated => {
                return Err(
                    Diagnostic::error("`}` without `{`", at + i..at + i + 1, "here")
                        .note("write `}}` for the character itself"),
                );
            }
            _ => out.push(c),
        }
    }

    Err(Diagnostic::error(
        "unterminated string",
        at.saturating_sub(1)..at,
        "string starts here",
    ))
}

// `base` shifts every span so all files share one offset space.
// What cannot be read is reported and left out.
pub fn tokenize(source: &str, base: usize) -> (Vec<Token>, Vec<Diagnostic>) {
    let (mut out, mut errors) = (Vec::new(), Vec::new());
    let mut i = 0;
    // Whether this is inside the `{ }` of an interpolated string.
    let mut inside = false;
    while i < source.len() {
        let rest = &source[i..];
        let c = rest.chars().next().unwrap();
        let at = base + i;
        if c.is_whitespace() {
            i += c.len_utf8();
            continue;
        }

        if rest.starts_with("//") {
            i += line(rest);
            continue;
        }

        if let Some(body) = rest.strip_prefix("/*") {
            let Some(end) = body.find("*/") else {
                errors.push(Diagnostic::error(
                    "unterminated comment",
                    at..at + 2,
                    "comment starts here",
                ));
                break;
            };

            i += end + 4;
            continue;
        }

        let opens = !inside && rest.starts_with(OPEN_TEXT);
        if opens || (inside && c == '}') {
            let symbol = if opens { OPEN_TEXT } else { "}" };
            out.push(Token {
                kind: TokenKind::Symbol(symbol),
                span: at..at + symbol.len(),
            });
            i += symbol.len();
            let (piece, length) = match text(&source[i..], base + i, true) {
                Ok(read) => read,
                // The string is taken to end with its line.
                Err(error) => {
                    errors.push(error);
                    let length = line(&source[i..]);
                    out.push(Token {
                        kind: TokenKind::Text(String::new()),
                        span: base + i..base + i + length,
                    });
                    out.push(Token {
                        kind: TokenKind::Symbol(CLOSE_TEXT),
                        span: base + i + length..base + i + length,
                    });
                    inside = false;
                    i += length;
                    continue;
                }
            };
            out.push(Token {
                kind: TokenKind::Text(piece),
                span: base + i..base + i + length,
            });
            i += length;
            inside = source[i..].starts_with('{');
            out.push(Token {
                kind: TokenKind::Symbol(if inside { "{" } else { CLOSE_TEXT }),
                span: base + i..base + i + 1,
            });
            i += 1;
            continue;
        }

        let (kind, length) = if c == '"' {
            match text(&rest[1..], at + 1, false) {
                Ok((text, length)) => (TokenKind::Quoted(text), length + 2),
                Err(error) => {
                    errors.push(error);
                    (TokenKind::Quoted(String::new()), line(rest))
                }
            }
        } else if c.is_ascii_digit() {
            // Takes in letters too, so `0x10` and `1_000` are one wrong number and not a number and a name.
            let length = rest
                .find(|ch: char| !unicode_ident::is_xid_continue(ch))
                .unwrap_or(rest.len());
            let text = &rest[..length];
            // Many languages read a leading 0 as octal.
            let plain = text.bytes().all(|b| b.is_ascii_digit())
                && (text.len() == 1 || !text.starts_with('0'));

            // The lowest `int` is a `-` and a number that is one too large on its own.
            let negative = matches!(
                out.last(),
                Some(Token {
                    kind: TokenKind::Symbol("-"),
                    ..
                })
            );
            let fits = |n: &i64| INT.contains(n) || (negative && -n == *INT.start());
            let number = text.parse::<i64>().ok().filter(fits);
            if !plain {
                errors.push(
                    Diagnostic::error(format!("invalid number `{text}`"), at..at + length, "here")
                        .note("write a number in plain decimal digits, such as `1000`"),
                );
            } else if number.is_none() {
                errors.push(
                    Diagnostic::error("number is too large", at..at + length, "here")
                        .note(INT_NOTE),
                );
            }

            (TokenKind::Integer(number.unwrap_or(0)), length)
        } else if c == '_' || unicode_ident::is_xid_start(c) {
            // Names follow the same Unicode rule as Rust and Python identifiers, so Hangul works.
            let length = rest
                .find(|ch: char| !unicode_ident::is_xid_continue(ch))
                .unwrap_or(rest.len());
            (TokenKind::Word(rest[..length].to_string()), length)
        } else if let Some(symbol) = SYMBOLS.iter().find(|s| rest.starts_with(**s)) {
            (TokenKind::Symbol(symbol), symbol.len())
        } else {
            errors.push(Diagnostic::error(
                format!("unexpected character `{c}`"),
                at..at + c.len_utf8(),
                "here",
            ));
            i += c.len_utf8();
            continue;
        };

        out.push(Token {
            kind,
            span: at..at + length,
        });
        i += length;
    }

    out.push(Token {
        kind: TokenKind::End,
        span: base + i..base + i,
    });
    (out, errors)
}

// How long the rest of this line is; a line ends at `\n`, `\r\n` or a `\r` alone.
fn line(rest: &str) -> usize {
    rest.find(['\n', '\r']).unwrap_or(rest.len())
}
