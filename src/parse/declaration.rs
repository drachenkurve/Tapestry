use super::*;

impl Parser<'_> {
    // One declaration, which starts with this word.
    pub(super) fn declaration(&mut self, word: &str) -> Result<ItemKind, Diagnostic> {
        if !DECLARATION_WORDS.contains(&word) {
            // `동료 동행 = 도그미트;`: a declaration that starts with an enum name.
            if self.is_name_at(0) && (self.is_name_at(1) || self.is_symbol_at(1, ".")) {
                let type_name = self.path()?;
                // `동료 단짝(동료 x) { ... }`: a function that gives a constant of the enum.
                if self.is_name_at(0) && self.is_symbol_at(1, "(") {
                    return Ok(ItemKind::Function(
                        self.function(TypeName::Enum(type_name))?,
                    ));
                }

                return self.variable(VariableKind::Enum(type_name));
            }

            return Err(self
                .unexpected("a declaration")
                .note(format!("declarations start with {DECLARATIONS}")));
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
                self.expect_symbol("{")?;
                let mut constants = vec![self.value_name()?];
                while self.eat_symbol(",") && !self.is_symbol("}") {
                    constants.push(self.value_name()?);
                }

                self.expect_symbol("}")?;
                ItemKind::Enum(name, constants)
            }
            "bool" if self.is_name_at(0) && self.is_symbol_at(1, "(") => {
                ItemKind::Function(self.function(TypeName::Bool)?)
            }
            "int" if self.is_name_at(0) && self.is_symbol_at(1, "(") => {
                ItemKind::Function(self.function(TypeName::Int)?)
            }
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
                let name = self.name()?;
                let condition = self.clause("when")?;
                let statements = if self.is_symbol("{") {
                    self.block()?
                } else {
                    self.semicolon()?;
                    Vec::new()
                };
                ItemKind::Ending(name, condition, statements, false)
            }
            "assert" => {
                // `assert invariably(...)`: without this, the claim would be read as the name.
                if self.is_symbol_at(1, "(")
                    && CLAIMS.iter().any(|(word, _)| self.is_word_at(0, word))
                {
                    return Err(self
                        .unexpected("a name for the assert")
                        .note("for example `assert solvent invariably(caps > 0);`"));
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
    pub(super) fn variable(&mut self, kind: VariableKind) -> Result<ItemKind, Diagnostic> {
        let name = self.value_name()?;
        let indices = if self.eat_symbol("[") {
            self.list("]", Self::path)?
        } else {
            Vec::new()
        };
        let example = match &kind {
            VariableKind::Bool => format!("bool {} = false;", name.text),
            VariableKind::Int { .. } => format!("int[0, 10] {} = 0;", name.text),
            VariableKind::Enum(type_name) => {
                format!("{} {} = <constant>;", type_name.name.text, name.text)
            }
        };

        let (initial, entries) = self.initializer(&name, !indices.is_empty(), &example)?;
        self.semicolon()?;
        Ok(ItemKind::Variable(VariableDeclaration {
            name,
            indices,
            kind,
            initial,
            entries,
        }))
    }

    // `bool name(T x) { statements }`, after its type.
    pub(super) fn function(
        &mut self,
        type_name: TypeName,
    ) -> Result<FunctionDeclaration, Diagnostic> {
        let name = self.value_name()?;
        self.expect_symbol("(")?;
        let parameters = if self.eat_symbol(")") {
            Vec::new()
        } else {
            self.list(")", Self::parameter)?
        };
        let (start, first, mistakes) = (
            self.span().start,
            self.tree.statements.len(),
            self.errors.len(),
        );
        let statements = self.block()?;

        // Whether each statement always ends in a `return`; what is inside a statement stands before it.
        let mut returns: Vec<bool> = Vec::new();
        let any = |block: &[usize], returns: &[bool]| {
            block.iter().any(|statement| returns[statement - first])
        };
        for statement in &self.tree.statements[first..] {
            returns.push(match statement {
                Statement::Return(..) => true,
                Statement::If(_, then, otherwise) => {
                    any(then, &returns) && any(otherwise, &returns)
                }
                // Every enum has a constant, so the block runs at least once.
                Statement::Foreach(_, block) => any(block, &returns),
                _ => false,
            });
        }

        // A statement with a mistake may have been the `return`.
        if !any(&statements, &returns) && self.errors.len() == mistakes {
            self.errors.push(
                Diagnostic::error(
                    format!("function `{}` can end without a `return`", name.text),
                    name.span.clone(),
                    "here",
                )
                .note("every way through its block has to reach a `return`"),
            );
        }

        Ok(FunctionDeclaration {
            name,
            parameters,
            type_name,
            statements,
            block: start..self.previous_end(),
        })
    }

    // `const bool name = condition;`, `const int name = number;` or `const 동료 name = constant;`, after the `const`.
    pub(super) fn constant(&mut self) -> Result<ConstDeclaration, Diagnostic> {
        if self.is_name_at(0) && !self.is_name_at(1) && !self.is_symbol_at(1, ".") {
            return Err(self
                .unexpected("a type after `const`")
                .note("for example `const int rent = 3;`"));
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
            return Err(
                Diagnostic::error("a `const` takes no parameters", self.span(), "here").note(
                    format!(
                        "write a function outside the stages: `{word} {}(...) {{ return ...; }}`",
                        name.text
                    ),
                ),
            );
        }

        let indices = if self.eat_symbol("[") {
            self.list("]", Self::path)?
        } else {
            Vec::new()
        };
        let example = format!("const {word} {} = {value};", name.text);
        let (body, entries) = self.initializer(&name, !indices.is_empty(), &example)?;
        let whole = self.tree.expressions[body].span.start..self.previous_end();
        self.semicolon()?;
        Ok(ConstDeclaration {
            name,
            type_name,
            indices,
            body,
            entries,
            whole,
            changes: false,
        })
    }

    // `{ [도그미트] = 2, [포크스] = 0 }`: a value for each instance, at least one.
    pub(super) fn entries(&mut self, name: &Name, indexed: bool) -> Result<Vec<Entry>, Diagnostic> {
        if !indexed {
            return Err(Diagnostic::error(
                format!("`{}` has no index, so it takes one value", name.text),
                self.span(),
                "here",
            )
            .note(format!(
                "declare one value for each constant of an enum: `{}[<enum>]`",
                name.text
            )));
        }

        self.expect_symbol("{")?;
        let mut entries = Vec::new();
        while entries.is_empty() || !self.eat_symbol("}") {
            let start = self.span().start;
            self.expect_symbol("[")?;
            let indices = self.list("]", Self::path)?;
            self.expect_symbol("=")?;
            let value = self.expression()?;
            entries.push(Entry {
                indices,
                value,
                span: start..self.previous_end(),
            });
            if !self.eat_symbol(",") {
                self.expect_symbol("}")?;
                break;
            }
        }

        Ok(entries)
    }

    // `rule name[T x] limit(N) total(M) when(condition) { statements }`, with `fallback`, `optional` or both in front.
    pub(super) fn rule(&mut self) -> Result<Rule, Diagnostic> {
        let fallback = self.eat_keyword("fallback");
        let optional = self.eat_keyword("optional");
        if optional && self.is_word_at(0, "fallback") {
            return Err(Diagnostic::error(
                "`fallback` stands before `optional`",
                self.span(),
                "here",
            )
            .note("write `fallback optional rule`"));
        }

        if !self.eat_keyword("rule") {
            return Err(self.unexpected(
                "`rule`, `fallback rule`, `optional rule`, `fallback optional rule` or `}`",
            ));
        }

        let name = self.name()?;
        let parameters = self.optional_parameters()?;
        let mut rule = Rule {
            name,
            parameters,
            limit: None,
            total: None,
            fallback,
            optional,
            condition: None,
            statements: Vec::new(),
        };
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
    pub(super) fn clauses(&mut self, rule: &mut Rule) -> Result<(), Diagnostic> {
        for (word, at) in [("limit", &mut rule.limit), ("total", &mut rule.total)] {
            let span = self.span();
            *at = self.clause(word)?;
            if rule.optional && at.is_some() {
                return Err(Diagnostic::error(
                    format!("an `optional rule` is decided once and takes no `{word}`"),
                    span,
                    "optional",
                ));
            }
        }

        rule.condition = self.clause("when")?;

        for (word, given, after) in [
            ("limit", rule.limit.is_some(), "`total` and `when`"),
            ("total", rule.total.is_some(), "`when`"),
        ] {
            if self.is_word_at(0, word) {
                let message = if given {
                    format!("`{word}` is given twice")
                } else {
                    format!("`{word}` stands before {after}")
                };
                return Err(Diagnostic::error(message, self.span(), "here")
                    .note("write `rule name limit(N) total(M) when(condition) { ... }`"));
            }
        }

        if self.is_symbol("(") {
            let note = format!(
                "write `rule {}[<enum> x]`: one instance for each constant",
                rule.name.text
            );
            return Err(Diagnostic::error(
                "the instances of a rule go in `[ ]`",
                self.span(),
                "not `( )`",
            )
            .note(note));
        }

        if self.is_symbol("{") {
            Ok(())
        } else {
            Err(self.unexpected("`{`"))
        }
    }

    // `word(expression)`, if the word stands here.
    pub(super) fn clause(&mut self, word: &str) -> Result<Option<usize>, Diagnostic> {
        if !self.eat_keyword(word) {
            return Ok(None);
        }

        if !self.eat_symbol("(") {
            return Err(Diagnostic::error(
                format!("the value of `{word}` goes in brackets"),
                self.span(),
                "expected `(`",
            )
            .note(format!("write `{word}(...)`")));
        }

        let value = self.expression()?;
        self.expect_symbol(")")?;
        Ok(Some(value))
    }
}
