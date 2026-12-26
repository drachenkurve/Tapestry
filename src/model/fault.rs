use super::*;

// The label of a claim in a state where working out its condition failed; holding is 1 and not holding 0.
pub const LABEL_FAILED: i64 = 2;

// Why a number could not be worked out.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Reason {
    // A change that would push a variable outside its range, and the value it would get.
    Range(usize, i64),
    DivisionByZero,
    Overflow,
    // `math.clamp` or `math.wrap` with its low bound above its high one.
    EmptyRange(Bounded),
    // Two endings that match one end state.
    Endings(usize, usize),
    // A claim inside, in this place, whose condition failed where its answer is needed.
    Claim(u32),
}

// What goes wrong in a play, and where it is written.
#[derive(Debug, Clone)]
pub struct Fault {
    pub reason: Reason,
    pub span: Span,
}

impl Fault {
    // Where it is reported once: its place, and for two endings that match, also the first of them.
    pub fn place(&self) -> (usize, usize) {
        let other = if let Reason::Endings(first, _) = self.reason {
            first + 1
        } else {
            0
        };
        (self.span.start, other)
    }
}

impl Fault {
    // In a few words, for a list of choices.
    pub fn brief(&self) -> &'static str {
        match self.reason {
            Reason::Range(..) => "goes out of range",
            Reason::DivisionByZero => "divides by zero",
            Reason::Overflow => "does not fit in 64 bits",
            Reason::EmptyRange(Bounded::Clamp) => "has an empty `math.clamp`",
            Reason::EmptyRange(Bounded::Wrap) => "has an empty `math.wrap`",
            Reason::Endings(..) => "matches two endings",
            Reason::Claim(_) => "reads a claim that cannot be worked out",
        }
    }

    // Only a range is about a variable of the model.
    pub fn diagnostic(&self, model: Option<&Model>) -> Diagnostic {
        let (message, label) = match (self.reason, model) {
            (Reason::Range(variable, value), Some(model)) => {
                let Variable { name, min, max, .. } = &model.variables[variable];
                (
                    format!("`{name}` goes out of range [{min}, {max}]"),
                    format!("would become {value}"),
                )
            }
            (Reason::Range(..), None) => (
                "a variable goes out of range".to_string(),
                "here".to_string(),
            ),
            (Reason::DivisionByZero, _) => {
                ("division by zero".to_string(), "divides by 0".to_string())
            }
            (Reason::Overflow, _) => (
                "number does not fit in 64 bits".to_string(),
                "too large".to_string(),
            ),
            (Reason::Endings(first, second), Some(model)) => (
                format!(
                    "endings `{}` and `{}` both match",
                    model.endings[first].name, model.endings[second].name
                ),
                "matches as well".to_string(),
            ),
            (Reason::Endings(..), None) => (
                "two endings match".to_string(),
                "matches as well".to_string(),
            ),
            (Reason::Claim(_), _) => (
                "a claim inside cannot be worked out".to_string(),
                "here".to_string(),
            ),
            (Reason::EmptyRange(bounded), _) => {
                let name = if bounded == Bounded::Clamp {
                    "clamp"
                } else {
                    "wrap"
                };
                (
                    format!("`math.{name}` has its low bound above its high bound"),
                    "no value fits".to_string(),
                )
            }
        };
        Diagnostic::error(message, self.span.clone(), label)
    }
}
