use super::*;

impl Server {
    // The analysis that holds a file, preferring the one rooted at it, and the file's index in its source map.
    pub(super) fn locate(&self, uri: &lsp::Uri) -> Option<(&Analysis, usize)> {
        let path = self.files.canonical(&path_of(uri)?);
        let find = |analysis: &Analysis| {
            analysis
                .map
                .files
                .iter()
                .position(|f| self.files.canonical(&f.path) == path)
        };
        self.analyses
            .iter()
            .filter(|a| a.root == path)
            .chain(self.analyses.iter())
            .find_map(|a| find(a).map(|file| (a, file)))
    }

    pub(super) fn occurrence_at(
        &self,
        position: &lsp::TextDocumentPositionParams,
    ) -> Option<(&Analysis, &Index, usize)> {
        let (analysis, file) = self.locate(&position.text_document.uri)?;
        let index = analysis.index.as_deref()?;
        let offset = analysis
            .map
            .offset(file, position.position.line, position.position.character);
        let occurrence = index.at(offset)?;
        Some((analysis, index, occurrence.symbol))
    }

    pub(super) fn hover(&self, position: &lsp::TextDocumentPositionParams) -> Option<lsp::Hover> {
        let (analysis, index, symbol) = self.occurrence_at(position)?;
        let declared = &index.names.symbols[symbol];
        if declared.kind == SymbolKind::Module {
            let value = format!("module `{}`", declared.name);
            return Some(lsp::Hover {
                contents: lsp::HoverContents::Markup(lsp::MarkupContent {
                    kind: lsp::MarkupKind::Markdown,
                    value,
                }),
                range: None,
            });
        }

        let file = analysis.map.file_of(declared.span.start)?;
        let source = &analysis.map.files[file];
        let local = declared.span.start - source.base;
        let (line_index, start) = source.line_at(local);
        let line = source.text[start..source.line_end(line_index)].trim();
        // The comment right above it says what it is for; above a parameter it is about the rule.
        let above = if declared.kind == SymbolKind::Parameter {
            0
        } else {
            line_index
        };
        let lines_above = (0..above)
            .rev()
            .map(|line| &source.text[source.line_start(line)..source.line_end(line)]);
        let mut comment: Vec<&str> = lines_above
            .map_while(|line| line.trim().strip_prefix("//"))
            .map(str::trim)
            .collect();
        comment.reverse();
        let comment = if comment.is_empty() {
            String::new()
        } else {
            format!("\n\n{}", comment.join("\n"))
        };
        let value = format!(
            "```tapestry\n{line}\n```\n{} `{}`{comment}",
            declared.kind.word(),
            declared.name
        );
        Some(lsp::Hover {
            contents: lsp::HoverContents::Markup(lsp::MarkupContent {
                kind: lsp::MarkupKind::Markdown,
                value,
            }),
            range: None,
        })
    }

    pub(super) fn definition(
        &self,
        position: &lsp::TextDocumentPositionParams,
    ) -> Option<lsp::GotoDefinitionResponse> {
        let (analysis, index, symbol) = self.occurrence_at(position)?;
        Some(lsp::GotoDefinitionResponse::Scalar(
            self.location(&analysis.map, &index.names.symbols[symbol].span),
        ))
    }

    pub(super) fn references(&self, request: &lsp::ReferenceParams) -> Option<Vec<lsp::Location>> {
        let (analysis, index, symbol) = self.occurrence_at(&request.text_document_position)?;
        let include_declaration = request.context.include_declaration;
        Some(
            self.everywhere(analysis, index, symbol)
                .into_iter()
                .filter(|(_, declaration)| include_declaration || !declaration)
                .map(|(place, _)| place)
                .collect(),
        )
    }

    // Every place a symbol is written in any story that holds its file, and whether it is the declaration.
    pub(super) fn everywhere(
        &self,
        analysis: &Analysis,
        index: &Index,
        symbol: usize,
    ) -> Vec<(lsp::Location, bool)> {
        let declared = &index.names.symbols[symbol];
        let mut out: Vec<(lsp::Location, bool)> = Vec::new();
        let mut seen = HashSet::new();
        let place = analysis.map.file_of(declared.span.start).map(|file| {
            (
                &analysis.map.files[file].path,
                declared.span.start - analysis.map.files[file].base,
            )
        });
        let Some((path, offset)) = place else {
            return out;
        };

        let path = self.files.canonical(path);
        for other in &self.analyses {
            let Some(index) = &other.index else {
                continue;
            };

            let Some(file) = other
                .map
                .files
                .iter()
                .find(|f| self.files.canonical(&f.path) == path)
            else {
                continue;
            };

            let start = file.base + offset;
            let same = same_symbol(index, start, declared.kind);
            for occurrence in same.into_iter().flat_map(|symbol| index.uses_of(symbol)) {
                let place = self.location(&other.map, &occurrence.span);
                if seen.insert((
                    place.uri.as_str().to_string(),
                    place.range.start.line,
                    place.range.start.character,
                )) {
                    out.push((place, occurrence.declaration));
                }
            }
        }

        out
    }

    // Whether a new name for a symbol leaves every name meaning what it did in each story that holds it.
    // A name another one in scope already has would take its uses, or lose its own to it.
    pub(super) fn renames_cleanly(
        &self,
        analysis: &Analysis,
        index: &Index,
        symbol: usize,
        new_name: &str,
    ) -> bool {
        let declared = &index.names.symbols[symbol];
        let Some(file) = analysis.map.file_of(declared.span.start) else {
            return true;
        };

        let (path, offset) = (
            self.files.canonical(&analysis.map.files[file].path),
            declared.span.start - analysis.map.files[file].base,
        );
        let grown = new_name.len() as isize - declared.name.len() as isize;
        for other in &self.analyses {
            let Some(index) = other.index.as_deref() else {
                continue;
            };

            let Some(file) = other
                .map
                .files
                .iter()
                .find(|f| self.files.canonical(&f.path) == path)
            else {
                continue;
            };

            let Some(same) = same_symbol(index, file.base + offset, declared.kind) else {
                continue;
            };

            // Where the name is written, by file and from the start of it.
            let place = |map: &SourceMap, at: usize| {
                map.file_of(at)
                    .map(|file| (file, at - map.files[file].base))
            };
            let mut renamed: Vec<Vec<usize>> = vec![Vec::new(); other.map.files.len()];
            for (file, at) in index
                .uses_of(same)
                .filter_map(|occurrence| place(&other.map, occurrence.span.start))
            {
                renamed[file].push(at);
            }

            renamed.iter_mut().for_each(|starts| starts.sort_unstable());
            let mut texts = HashMap::new();
            for (file, starts) in renamed
                .iter()
                .enumerate()
                .filter(|(_, starts)| !starts.is_empty())
            {
                let text = &other.map.files[file].text;
                let mut changed = String::with_capacity(text.len());
                let mut from = 0;
                for &start in starts {
                    changed += &text[from..start];
                    changed += new_name;
                    from = start + declared.name.len();
                }

                changed += &text[from..];
                texts.insert(self.files.canonical(&other.map.files[file].path), changed);
            }

            let mut map = SourceMap::default();
            let Ok(loaded) = load::load(
                &other.root,
                &mut map,
                &Changed {
                    files: &self.files,
                    texts,
                },
            ) else {
                return false;
            };

            let after = Index::new(&loaded);
            if after.names.errors.len() > index.names.errors.len()
                || after.occurrences.len() != index.occurrences.len()
            {
                return false;
            }

            // Each place before, where it is after: the names before it in its file moved it.
            let moved = |(file, at): (usize, usize)| {
                (
                    file,
                    (at as isize
                        + grown * renamed[file].partition_point(|&start| start < at) as isize)
                        as usize,
                )
            };
            let files: HashMap<PathBuf, usize> = other
                .map
                .files
                .iter()
                .enumerate()
                .map(|(file, f)| (self.files.canonical(&f.path), file))
                .collect();
            let before_file: Vec<Option<usize>> = map
                .files
                .iter()
                .map(|f| files.get(&self.files.canonical(&f.path)).copied())
                .collect();
            let place_after =
                |at: usize| place(&map, at).and_then(|(file, at)| Some((before_file[file]?, at)));
            let mut meant: HashMap<(usize, usize), Option<(usize, usize)>> =
                HashMap::with_capacity(after.occurrences.len());
            for occurrence in &after.occurrences {
                if let Some(at) = place_after(occurrence.span.start) {
                    meant.insert(
                        at,
                        place_after(after.names.symbols[occurrence.symbol].span.start),
                    );
                }
            }

            let same_meaning = index.occurrences.iter().all(|occurrence| {
                let at = place(&other.map, occurrence.span.start).map(moved);
                let declaration = place(
                    &other.map,
                    index.names.symbols[occurrence.symbol].span.start,
                )
                .map(moved);
                at.is_some_and(|at| meant.get(&at) == Some(&declaration))
            });
            if !same_meaning {
                return false;
            }
        }

        true
    }

    // `lsp_types::Uri` hashes only its text, so clippy's mutable-key warning is a false positive; WorkspaceEdit needs this map.
    #[allow(clippy::mutable_key_type)]
    pub(super) fn rename(&self, request: &lsp::RenameParams) -> Result<lsp::WorkspaceEdit, String> {
        let single_word = matches!(lexer::tokenize(&request.new_name, 0).0.as_slice(), [word, end] if word.kind == TokenKind::Word(request.new_name.clone()) && end.kind == TokenKind::End);
        if !single_word || crate::parse::is_reserved(&request.new_name) {
            return Err(format!("`{}` is not a valid name", request.new_name));
        }

        let Some((analysis, index, symbol)) = self.occurrence_at(&request.text_document_position)
        else {
            return Err("no name here".to_string());
        };

        let declared = &index.names.symbols[symbol];
        if declared.kind == SymbolKind::Module {
            return Err("a module has the name of its file; rename the file".to_string());
        }

        // A story that does not parse can use the name in places nobody knows.
        if declared.exported
            && let Some(broken) = self.analyses.iter().find(|other| !other.whole)
        {
            return Err(format!(
                "`{}` has errors; fix them first, or its uses of the name would be missed",
                broken.root.display()
            ));
        }

        if !self.renames_cleanly(analysis, index, symbol, &request.new_name) {
            return Err(format!(
                "another name `{}` is in scope there, so some names would mean something else",
                request.new_name
            ));
        }

        let mut changes: HashMap<lsp::Uri, Vec<lsp::TextEdit>> = HashMap::new();
        for (place, _) in self.everywhere(analysis, index, symbol) {
            changes.entry(place.uri).or_default().push(lsp::TextEdit {
                range: place.range,
                new_text: request.new_name.clone(),
            });
        }

        Ok(lsp::WorkspaceEdit {
            changes: Some(changes),
            ..Default::default()
        })
    }

    pub(super) fn outline(&self, uri: &lsp::Uri) -> Option<lsp::DocumentSymbolResponse> {
        let (analysis, file) = self.locate(uri)?;
        let index = analysis.index.as_deref()?;
        let in_file = |span: &Span| analysis.map.file_of(span.start) == Some(file);
        #[allow(deprecated)]
        let entry = |symbol: usize, children: Option<Vec<lsp::DocumentSymbol>>| {
            let declared = &index.names.symbols[symbol];
            let range = range_of(&analysis.map, &declared.span);
            lsp::DocumentSymbol {
                name: declared.name.clone(),
                detail: Some(declared.kind.word().to_string()),
                kind: outline_kind(declared.kind),
                tags: None,
                deprecated: None,
                range,
                selection_range: range,
                children,
            }
        };

        // Constants follow their enum and rules follow their stage.
        let mut out: Vec<lsp::DocumentSymbol> = Vec::new();
        for (i, declared) in index
            .names
            .symbols
            .iter()
            .enumerate()
            .filter(|(_, declared)| in_file(&declared.span))
        {
            match declared.kind {
                SymbolKind::Parameter | SymbolKind::Local | SymbolKind::Module => {}
                SymbolKind::Constant | SymbolKind::Rule => {
                    if let Some(children) = out.last_mut().and_then(|owner| owner.children.as_mut())
                    {
                        children.push(entry(i, None));
                    }
                }
                SymbolKind::Enum | SymbolKind::Stage => out.push(entry(i, Some(Vec::new()))),
                _ => out.push(entry(i, None)),
            }
        }

        // An enum or a stage reaches over its constants or rules, which come after its name.
        for owner in &mut out {
            if let Some(last) = owner.children.as_ref().and_then(|children| children.last()) {
                owner.range.end = last.range.end;
            }
        }

        Some(lsp::DocumentSymbolResponse::Nested(out))
    }

    pub(super) fn completion(
        &self,
        position: &lsp::TextDocumentPositionParams,
    ) -> lsp::CompletionResponse {
        let mut items: Vec<lsp::CompletionItem> = KEYWORDS
            .iter()
            .map(|k| lsp::CompletionItem {
                label: k.to_string(),
                kind: Some(lsp::CompletionItemKind::KEYWORD),
                ..Default::default()
            })
            .collect();

        if let Some((analysis, file)) = self.locate(&position.text_document.uri)
            && let Some(index) = &analysis.index
        {
            let source = &analysis.map.files[file];
            let offset =
                analysis
                    .map
                    .offset(file, position.position.line, position.position.character);
            let (tokens, _) = lexer::tokenize(&source.text, source.base);
            let is_inner =
                |symbol: &Symbol| matches!(symbol.kind, SymbolKind::Parameter | SymbolKind::Local);
            let scope = Scope::new(&tokens, offset);
            let inner = index
                .names
                .symbols
                .iter()
                .filter(|s| s.module == file && is_inner(s) && scope.reaches(s));
            let mut seen = HashSet::new();
            for declared in inner.chain(index.names.visible(file).filter(|s| !is_inner(s))) {
                if seen.insert(declared.name.clone()) {
                    items.push(lsp::CompletionItem {
                        label: declared.name.clone(),
                        kind: Some(completion_kind(declared.kind)),
                        detail: Some(declared.kind.word().to_string()),
                        ..Default::default()
                    });
                }
            }
        }

        lsp::CompletionResponse::Array(items)
    }

    pub(super) fn semantic_tokens(&self, uri: &lsp::Uri) -> Option<lsp::SemanticTokensResult> {
        let (analysis, file) = self.locate(uri)?;
        let index = analysis.index.as_deref()?;
        // Only the words of this file, which lie together in both lists.
        let source = &analysis.map.files[file];
        let whole = source.base..source.base + source.text.len() + 1;
        let keywords = &index.keywords[index
            .keywords
            .partition_point(|span| span.start < whole.start)
            ..index
                .keywords
                .partition_point(|span| span.start < whole.end)];
        let mut spans: Vec<(Span, u32, u32)> =
            keywords.iter().map(|span| (span.clone(), 0, 0)).collect();
        spans.extend(index.within(&whole).iter().map(|o| {
            let (token, modifiers) = token_type(index.names.symbols[o.symbol].kind);
            (o.span.clone(), token, modifiers | u32::from(o.declaration))
        }));
        spans.sort_by_key(|(span, ..)| span.start);
        spans.dedup_by_key(|(span, ..)| span.start);

        let mut data = Vec::new();
        let width = |from: usize, to: usize| source.columns(from, to).1 as u32;
        // The line of the last token, and where the token starts.
        let (mut previous_line, mut previous_start) = (0, 0);
        for (span, token_type, modifiers) in spans {
            let (start, end) = (span.start - source.base, span.end - source.base);
            let (line, line_start) = source.line_at(start);
            let delta_line = (line - previous_line) as u32;
            let delta_start = width(
                if delta_line == 0 {
                    previous_start
                } else {
                    line_start
                },
                start,
            );
            data.push(lsp::SemanticToken {
                delta_line,
                delta_start,
                length: width(start, end),
                token_type,
                token_modifiers_bitset: modifiers,
            });
            (previous_line, previous_start) = (line, start);
        }

        Some(lsp::SemanticTokensResult::Tokens(lsp::SemanticTokens {
            result_id: None,
            data,
        }))
    }

    pub(super) fn location(&self, map: &SourceMap, span: &Span) -> lsp::Location {
        let path = map.file_of(span.start).map_or_else(PathBuf::new, |file| {
            self.files.canonical(&map.files[file].path)
        });
        lsp::Location {
            uri: uri_of(&path),
            range: range_of(map, span),
        }
    }
}

// Which parameters and local consts are in scope at a place, worked out with one walk over the tokens before it.
// A parameter of `fold.all(T x, ...)` lasts for its brackets, another parameter up to the end of the block behind it, and a local const up to the end of its block.
pub(crate) struct Scope<'t> {
    pub(super) tokens: &'t [Token],
    pub(super) offset: usize,
    // The depth of the brackets after each token before the place, and the least of it from each token on.
    pub(super) depth: Vec<i64>,
    pub(super) least_depth: Vec<i64>,
    // The same for twice the depth, one less at a `}` or `;`: where a parameter's block or declaration ends.
    pub(super) least_end: Vec<i64>,
    // The innermost bracket open before each token, by its place.
    pub(super) opener: Vec<Option<usize>>,
}

impl<'t> Scope<'t> {
    pub(crate) fn new(tokens: &'t [Token], offset: usize) -> Self {
        let before = tokens.partition_point(|token| token.span.start < offset);
        let (mut depth, mut opener, mut open) = (
            Vec::with_capacity(before),
            Vec::with_capacity(before),
            Vec::new(),
        );
        let mut level = 0i64;
        for (at, token) in tokens[..before].iter().enumerate() {
            opener.push(open.last().copied());
            match token.kind {
                TokenKind::Symbol("(" | "[" | "{") => {
                    level += 1;
                    open.push(at);
                }
                TokenKind::Symbol(")" | "]" | "}") => {
                    level -= 1;
                    open.pop();
                }
                _ => {}
            }

            depth.push(level);
        }

        let ends = |at: usize| matches!(tokens[at].kind, TokenKind::Symbol("}" | ";"));
        let (mut least_depth, mut least_end) =
            (vec![i64::MAX; before + 1], vec![i64::MAX; before + 1]);
        for at in (0..before).rev() {
            least_depth[at] = least_depth[at + 1].min(depth[at]);
            least_end[at] = least_end[at + 1].min(2 * depth[at] + i64::from(!ends(at)));
        }

        Scope {
            tokens,
            offset,
            depth,
            least_depth,
            least_end,
            opener,
        }
    }

    pub(crate) fn reaches(&self, declared: &Symbol) -> bool {
        if declared.span.end > self.offset {
            return false;
        }

        let at = self
            .tokens
            .partition_point(|token| token.span.start < declared.span.start);
        if at >= self.depth.len() || self.tokens[at].span != declared.span {
            return false;
        }

        let is_word = |token: &Token, words: &[&str]| matches!(&token.kind, TokenKind::Word(word) if words.contains(&word.as_str()));
        // Only `fold.sum(` opens a fold: a function may be named `sum` as well.
        let folds = declared.kind == SymbolKind::Parameter
            && self.opener[at].is_some_and(|open| {
                self.tokens[open].kind == TokenKind::Symbol("(")
                    && open >= 3
                    && is_word(
                        &self.tokens[open - 1],
                        &["all", "any", "count", "sum", "min", "max"],
                    )
                    && self.tokens[open - 2].kind == TokenKind::Symbol(".")
                    && is_word(&self.tokens[open - 3], &["fold"])
            });
        if declared.kind != SymbolKind::Parameter || folds {
            // Its block, or the brackets of its fold, stays open.
            return self.least_depth[at + 1] >= self.depth[at];
        }

        // Outside its brackets, its block never closes and no declaration ends.
        let outside = self.depth[at] - 1;
        self.least_end[at + 1] > 2 * outside
    }
}

// The symbol of a kind declared at a place in another analysis of the same file; a module is declared at the start of its file, where no name is written.
pub(super) fn same_symbol(index: &Index, start: usize, kind: SymbolKind) -> Option<usize> {
    let found = index
        .declared_at(start)
        .find(|&symbol| index.names.symbols[symbol].kind == kind);
    found.or_else(|| {
        (kind == SymbolKind::Module)
            .then(|| {
                index
                    .names
                    .symbols
                    .iter()
                    .position(|s| s.span.start == start && s.kind == kind)
            })
            .flatten()
    })
}

pub(super) fn range_of(map: &SourceMap, span: &Span) -> lsp::Range {
    let position = |offset: usize| {
        map.position(offset)
            .map_or(lsp::Position::default(), |(_, line, character)| {
                lsp::Position { line, character }
            })
    };
    lsp::Range {
        start: position(span.start),
        end: position(span.end),
    }
}
