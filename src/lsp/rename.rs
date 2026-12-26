use super::*;

impl Server {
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
}
