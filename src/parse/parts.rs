use super::*;

impl Parser<'_> {
    pub(super) fn name(&mut self) -> Result<Name, Diagnostic> {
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
    pub(super) fn value_name(&mut self) -> Result<Name, Diagnostic> {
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
    pub(super) fn word(&mut self) -> Result<Name, Diagnostic> {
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
    pub(super) fn path(&mut self) -> Result<Path, Diagnostic> {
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
    pub(super) fn list<T>(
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
    pub(super) fn parameter(&mut self) -> Result<Parameter, Diagnostic> {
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
    pub(super) fn enum_parameter(&mut self) -> Result<Parameter, Diagnostic> {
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
    pub(super) fn fold_binder(&mut self, word: &str) -> Result<Parameter, Diagnostic> {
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
    pub(super) fn binder(&mut self) -> Result<Parameter, Diagnostic> {
        self.keyword();
        self.expect_symbol("(")?;
        let parameter = self.enum_parameter()?;
        self.expect_symbol(")")?;
        Ok(parameter)
    }

    // `[동료 x, 장소 y]`: one instance of a rule for each combination of constants.
    pub(super) fn optional_parameters(&mut self) -> Result<Vec<Parameter>, Diagnostic> {
        if self.eat_symbol("[") {
            return self.list("]", Self::enum_parameter);
        }

        Ok(Vec::new())
    }

    pub(super) fn semicolon(&mut self) -> Result<(), Diagnostic> {
        self.expect_symbol(";")
    }

    // `= value` or `= { [constant] = value, ... }`, required on every variable and const: the first value, and the entries.
    pub(super) fn initializer(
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
}
