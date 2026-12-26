use super::*;

impl Parser<'_> {
    // `"text"` or `$"text {expression} text"`.
    pub(super) fn text(&mut self) -> Result<Vec<Piece>, Diagnostic> {
        if let TokenKind::Quoted(text) = self.peek() {
            let pieces = vec![Piece::Text(text.clone())];
            self.advance();
            return Ok(pieces);
        }

        if !self.eat_symbol(OPEN_TEXT) {
            return Err(self
                .unexpected("a string")
                .note("for example `print($\"caps: {caps}\");`"));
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

    pub(super) fn add(&mut self, kind: ExpressionKind, span: Span) -> usize {
        self.tree.expressions.push(Expression { kind, span });
        self.tree.expressions.len() - 1
    }

    // From loosest to tightest: `||`, `&&`, `==` and `!=`, the other comparisons, `+` and `-`, `*`, `/` and `%`, and what stands in front of an operand.
    // The parts around the one being read wait in a list, not in calls, so any depth fits.
    pub(super) fn expression(&mut self) -> Result<usize, Diagnostic> {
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

                if matches!(
                    open.last(),
                    Some(Open::Arguments { .. } | Open::Call { .. })
                ) && self.eat_symbol(",")
                {
                    break;
                }

                match open.pop() {
                    Some(Open::Fold(fold, parameter, start)) => {
                        self.expect_symbol(")")?;
                        let (body, _) = operands.pop().expect("a fold has a body");
                        operands.push((
                            self.add(
                                ExpressionKind::Fold(fold, parameter, body),
                                start..self.previous_end(),
                            ),
                            false,
                        ));
                    }
                    Some(Open::Group(start)) => {
                        self.expect_symbol(")")?;
                        if let Some((inside, grows)) = operands.last_mut() {
                            self.tree.expressions[*inside].span = start..self.previous_end();
                            *grows = false;
                        }
                    }
                    Some(Open::Arguments {
                        path,
                        brackets,
                        first,
                    }) => {
                        self.expect_symbol(if brackets == Brackets::Square {
                            "]"
                        } else {
                            ")"
                        })?;
                        let span = path.span().start..self.previous_end();
                        let arguments = operands
                            .drain(first..)
                            .map(|(argument, _)| argument)
                            .collect();
                        let reference = Reference {
                            path,
                            arguments,
                            brackets,
                            span: span.clone(),
                        };
                        operands.push((self.add(ExpressionKind::Name(reference), span), false));
                    }
                    Some(Open::Call {
                        function,
                        start,
                        first,
                    }) => {
                        self.expect_symbol(")")?;
                        let arguments: Vec<usize> = operands
                            .drain(first..)
                            .map(|(argument, _)| argument)
                            .collect();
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
    pub(super) fn operand(
        &mut self,
        operands: &mut Vec<Operand>,
        open: &mut Vec<Open>,
    ) -> Result<(), Diagnostic> {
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
                let Some((word, fold)) =
                    FOLDS.into_iter().find(|(word, _)| self.is_word_at(0, word))
                else {
                    return Err(self
                        .unexpected("`all`, `any`, `count`, `sum`, `min` or `max`")
                        .note("these are the functions of `fold`"));
                };

                self.keyword();
                Some(Open::Fold(fold, self.fold_binder(word)?, span.start))
            } else if self.claims == Claims::All
                && self.is_word_at(0, "ends")
                && !self.is_symbol_at(1, "(")
            {
                // `ends` alone: the play has ended here, in any ending.
                self.keyword();
                operands.push((self.add(ExpressionKind::Ends(None), span), false));
                return Ok(());
            } else if let Some(function) = self.built_in()? {
                self.expect_symbol("(")?;
                Some(Open::Call {
                    function,
                    start: span.start,
                    first: operands.len(),
                })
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

            if let Some((word, function)) = CLAIMS
                .into_iter()
                .find(|(word, _)| self.is_word_at(0, word))
            {
                let message = match function {
                    Function::Ends | Function::Fires => {
                        format!("`{word}` stands only in an `assert`")
                    }
                    _ => format!("`{word}` stands only in an `assert`, around a condition"),
                };
                return Err(Diagnostic::error(message, span, "a claim").note(
                    "for example `assert escape_stays_open invariably(possibly(ends(escape)));`",
                ));
            }

            if [STAGE, "true", "false"]
                .iter()
                .any(|word| self.is_word_at(0, word))
            {
                self.keywords.push(span.clone());
            }

            // A built-in value is no name, so its word is taken as it is.
            let path = if [STAGE, "true", "false"]
                .iter()
                .any(|word| self.is_word_at(0, word))
            {
                let Token {
                    kind: TokenKind::Word(text),
                    span,
                } = self.advance()
                else {
                    unreachable!("a word was just seen")
                };

                Path {
                    around: Vec::new(),
                    name: Name { text, span },
                }
            } else {
                self.path()?
            };
            let written = BRACKETS
                .into_iter()
                .find(|(open, ..)| self.eat_symbol(open))
                .map_or(Brackets::None, |(_, brackets, _)| brackets);
            if written != Brackets::None && !(written == Brackets::Round && self.eat_symbol(")")) {
                open.push(Open::Arguments {
                    path,
                    brackets: written,
                    first: operands.len(),
                });
                continue;
            }

            let span = if written == Brackets::None {
                path.span()
            } else {
                span.start..self.previous_end()
            };
            let reference = Reference {
                path,
                arguments: Vec::new(),
                brackets: written,
                span: span.clone(),
            };
            operands.push((self.add(ExpressionKind::Name(reference), span), false));
            return Ok(());
        }
    }

    // The name of a built-in function that is called here.
    pub(super) fn built_in(&mut self) -> Result<Option<Function>, Diagnostic> {
        if self.is_word_at(0, MATH) && self.is_symbol_at(1, ".") {
            let span = self.span();
            self.math.get_or_insert(span);
            self.keyword();
            self.advance();
            if let Some((_, function)) = MATH_FUNCTIONS
                .into_iter()
                .find(|(word, _)| self.is_word_at(0, word))
            {
                self.keyword();
                return Ok(Some(function));
            }

            let names: Vec<String> = MATH_FUNCTIONS
                .iter()
                .map(|(word, _)| format!("`{word}`"))
                .collect();
            return Err(self
                .unexpected(&names.join(", "))
                .note("these are the functions of `math`"));
        }

        let stands = self.claims == Claims::All;
        Ok(CLAIMS
            .into_iter()
            .find(|(word, _)| stands && self.eat_keyword(word))
            .map(|(_, function)| function))
    }

    // A built-in function with its arguments.
    pub(super) fn call(
        &mut self,
        function: Function,
        arguments: &[usize],
        span: &Span,
    ) -> Result<ExpressionKind, Diagnostic> {
        let takes = match function {
            Function::Min
            | Function::Max
            | Function::DivideUp
            | Function::DivideDown
            | Function::DivideNearest => 2,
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
            (_, Some(arithmetic), &[a, b]) => {
                return Ok(ExpressionKind::Arithmetic(arithmetic, a, b));
            }
            (Function::Abs, _, &[value]) => {
                return Ok(ExpressionKind::Arithmetic(
                    Arithmetic::Abs,
                    value,
                    number(0),
                ));
            }
            // The sign is the value kept between -1 and 1.
            (Function::Sign, _, &[value]) => {
                return Ok(ExpressionKind::Clamp(
                    Bounded::Clamp,
                    [value, number(-1), number(1)],
                ));
            }
            (Function::Wrap, _, &[value, low, high]) => {
                return Ok(ExpressionKind::Clamp(Bounded::Wrap, [value, low, high]));
            }
            _ => {}
        }

        let wrong = |note: &str| {
            Err(Diagnostic::error(
                format!(
                    "this function takes {takes} argument(s), got {}",
                    arguments.len()
                ),
                span.clone(),
                "wrong number of arguments",
            )
            .note(note))
        };
        let word = MATH_FUNCTIONS
            .iter()
            .find(|(_, known)| *known == function)
            .map_or("", |(word, _)| *word);
        let argument = match (function, arguments) {
            (Function::Min, &[a, b]) => {
                return Ok(ExpressionKind::Arithmetic(Arithmetic::Min, a, b));
            }
            (Function::Max, &[a, b]) => {
                return Ok(ExpressionKind::Arithmetic(Arithmetic::Max, a, b));
            }
            (Function::Clamp, &[value, low, high]) => {
                return Ok(ExpressionKind::Clamp(Bounded::Clamp, [value, low, high]));
            }
            (Function::Min | Function::Max, _) => {
                return wrong(&format!(
                    "write `math.{word}(a, b)`; for one value per constant, write `fold.{word}(T x, a[x])`"
                ));
            }
            (Function::Clamp, _) => return wrong("write `math.clamp(value, low, high)`"),
            (Function::Wrap, _) => return wrong("write `math.wrap(value, low, high)`"),
            (Function::DivideUp | Function::DivideDown | Function::DivideNearest, _) => {
                return wrong(&format!("write `math.{word}(a, b)`"));
            }
            (Function::Abs | Function::Sign, _) => return wrong("it takes one number"),
            (Function::Fires, &[rule, condition]) => (rule, Some(condition)),
            (Function::Fires, &[rule]) => (rule, None),
            (Function::Fires, _) => {
                let error = Diagnostic::error(
                    format!("`fires` takes 1 or 2 arguments, got {}", arguments.len()),
                    span.clone(),
                    "wrong number of arguments",
                );
                return Err(error.note(
                    "write `fires(rule)`, or `fires(rule, claim)` for where its firing leads",
                ));
            }
            (_, &[argument]) => (argument, None),
            _ => return wrong("it takes one condition or one name"),
        };
        let (argument, then) = argument;

        let inside = &self.tree.expressions[argument];
        if let ExpressionKind::Name(Reference {
            arguments,
            brackets,
            ..
        }) = &inside.kind
        {
            let wrong = match (function, brackets) {
                (Function::Ends, Brackets::Round | Brackets::Square) => {
                    Some(("an ending takes no arguments", "drop the brackets"))
                }
                (Function::Fires, Brackets::Round) => Some((
                    "a rule is not called: one instance of it is written with `[ ]`",
                    "not `( )`",
                )),
                (Function::Fires, Brackets::Square) if arguments.is_empty() => {
                    Some(("empty `[ ]`", "drop the `[ ]`"))
                }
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
            (Function::Ends, ExpressionKind::Name(reference)) => {
                ExpressionKind::Ends(Some(reference.clone()))
            }
            (Function::Fires, ExpressionKind::Name(reference)) => {
                ExpressionKind::Fires(reference.clone(), then)
            }
            _ => {
                let wanted = if function == Function::Ends {
                    "an ending"
                } else {
                    "a rule"
                };
                return Err(Diagnostic::error(
                    format!("expected the name of {wanted}"),
                    inside.span.clone(),
                    "not a name",
                ));
            }
        })
    }

    // Puts a prefix or an infix together with its operands.
    pub(super) fn apply(&mut self, open: Open, operands: &mut Vec<Operand>) {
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
        let compares = |side: usize, grows: bool| {
            grows
                && matches!(
                    self.tree.expressions[side].kind,
                    ExpressionKind::Compare(..)
                )
        };
        if let Infix::Compare(_) = infix
            && (compares(left, grows) || compares(right, right_grows))
        {
            let span = self.tree.expressions[left].span.start..end;
            self.errors.push(
                Diagnostic::error("comparisons do not chain", span, "two comparisons in a row")
                    .note("write `a <= b && b <= c`, or put one of them in `( )`"),
            );
        }

        let whole = &mut self.tree.expressions[left];
        if let (true, Infix::And, ExpressionKind::And(parts))
        | (true, Infix::Or, ExpressionKind::Or(parts)) = (grows, infix, &mut whole.kind)
        {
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

    pub(super) fn infix(&self) -> Option<Infix> {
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
