use super::*;

impl Parser<'_> {
    // `{ statement; ... }`, possibly empty; a statement with a mistake is left out.
    pub(super) fn block(&mut self) -> Result<Vec<usize>, Diagnostic> {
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
    pub(super) fn statement(
        &mut self,
        open: &mut Vec<(Block, Vec<usize>)>,
    ) -> Result<(), Diagnostic> {
        if let Some((block, statements)) = open.last_mut() {
            if !self.eat_symbol("}") {
                if self.is_word_at(0, "if") {
                    let condition = self.if_condition()?;
                    open.push((Block::Then(condition), Vec::new()));
                } else if self.is_word_at(0, "foreach") {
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

            let (block, inside) = (
                std::mem::replace(block, Block::Done),
                std::mem::take(statements),
            );
            open.pop();
            let statement = match block {
                Block::Foreach(parameter) => Statement::Foreach(parameter, inside),
                Block::Then(condition) if self.eat_keyword("else") => {
                    if self.is_word_at(0, "if") {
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
                Block::ElseIf(..) | Block::Whole | Block::Done => {
                    unreachable!("an `else if` ends with the statement after it")
                }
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
    pub(super) fn if_condition(&mut self) -> Result<usize, Diagnostic> {
        self.keyword();
        self.expect_symbol("(")?;
        let condition = self.expression()?;
        self.expect_symbol(")")?;
        self.expect_symbol("{")?;
        Ok(condition)
    }

    pub(super) fn add_statement(&mut self, statement: Statement) -> usize {
        self.tree.statements.push(statement);
        self.tree.statements.len() - 1
    }

    // A statement without a block.
    pub(super) fn simple_statement(&mut self) -> Result<Statement, Diagnostic> {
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
            return Err(
                Diagnostic::error("a value in a block has no range", self.span(), "here")
                    .note(note),
            );
        }

        // `int 합 = 0;`: a value of the block that the statements after it can change.
        let changes = self.is_local_at();
        if changes || self.eat_keyword("const") {
            let mut declaration = self.constant()?;
            if !declaration.indices.is_empty() {
                return Err(Diagnostic::error(
                    "a value in a block takes no index",
                    declaration.name.span,
                    "here",
                )
                .note("declare the table outside the stages"));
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
        if let Some((_, written, close)) = BRACKETS
            .into_iter()
            .find(|(open, ..)| self.eat_symbol(open))
        {
            brackets = written;
            if brackets != Brackets::Round || !self.eat_symbol(")") {
                arguments = self.list(close, Self::expression)?;
            }
        }

        let target = Reference {
            path,
            arguments,
            brackets,
            span: start..self.previous_end(),
        };
        let Some((_, arithmetic)) = ASSIGNMENTS
            .into_iter()
            .find(|(symbol, _)| self.is_symbol(symbol))
        else {
            let n = &target.path.name.text;
            let hint = match self.peek() {
                TokenKind::Symbol("+" | "-" | "++" | "--") => {
                    format!("write `{n} += ...` or `{n} -= ...`")
                }
                _ => format!("write `{n} = true;` or `{n} = ...;`"),
            };

            let symbols: Vec<String> = ASSIGNMENTS
                .iter()
                .map(|(symbol, _)| format!("`{symbol}`"))
                .collect();
            return Err(self.unexpected(&symbols.join(", ")).note(hint));
        };

        self.advance();
        let value = self.expression()?;
        let span = start..self.previous_end();
        self.semicolon()?;
        Ok(Statement::Assign(target, arithmetic, value, span))
    }

    // Whether a value of a block is declared here: a type, then a name.
    pub(super) fn is_local_at(&self) -> bool {
        if self.is_word_at(0, "bool") || self.is_word_at(0, "int") {
            return self.is_name_at(1);
        }

        // A statement that starts with a keyword is that statement.
        if RESERVED
            .iter()
            .chain(&[STAGE])
            .any(|word| self.is_word_at(0, word))
        {
            return false;
        }

        let mut n = 0;
        while self.is_name_at(n) && self.is_symbol_at(n + 1, ".") {
            n += 2;
        }

        self.is_name_at(n) && self.is_name_at(n + 1)
    }
}
