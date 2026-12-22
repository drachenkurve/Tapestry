use std::collections::{HashMap, HashSet};
use std::error::Error;
use std::path::{Path, PathBuf};
use std::str::FromStr;

use lsp_server::{Connection, ErrorCode, Message, Notification, Request, Response};
use lsp_types as lsp;
use serde::de::DeserializeOwned;
use serde_json::Value;

use crate::check;
use crate::diagnostic::{Diagnostic, Level, SourceMap};
use crate::ground;
use crate::index::{Index, SymbolKind};
use crate::lexer::{self, TokenKind};
use crate::load;
use crate::parse::{STAGE, Span};
use crate::search;

pub const KEYWORDS: [&str; 31] = [
    "import", "enum", "bool", "int", "const", "start", "stage", "rule", "default", "offer", "limit", "weight", "requires", "clamp", "ending", "assert",
    "checkpoint", "all", "any", "count", "sum", "times", "if", "else", "for", "true", "false", "always", "sometimes", "reachable", "fires",
];

const TOKEN_TYPES: [&str; 12] = ["keyword", "type", "enumMember", "variable", "property", "function", "namespace", "method", "event", "macro", "class", "parameter"];

// An editor waits for the search on every save, so it gives up on a loose story much earlier than `tapestry check`.
const STATE_LIMIT: usize = 10_000_000;

// Bit 0: declaration, bit 1: read only.
const TOKEN_MODIFIERS: [&str; 2] = ["declaration", "readonly"];

// Token type and extra modifier bits for a symbol kind.
fn token_type(kind: SymbolKind) -> (u32, u32) {
    match kind {
        SymbolKind::Enum => (1, 0),
        SymbolKind::Constant => (2, 0),
        SymbolKind::Bool => (3, 0),
        SymbolKind::Variable => (4, 0),
        SymbolKind::ConstInt => (4, 2),
        SymbolKind::ConstBool => (5, 0),
        SymbolKind::Stage => (6, 0),
        SymbolKind::Rule => (7, 0),
        SymbolKind::Ending => (8, 0),
        SymbolKind::Assertion => (9, 0),
        SymbolKind::Checkpoint => (10, 0),
        SymbolKind::Parameter => (11, 0),
    }
}

fn outline_kind(kind: SymbolKind) -> lsp::SymbolKind {
    match kind {
        SymbolKind::Enum => lsp::SymbolKind::ENUM,
        SymbolKind::Constant => lsp::SymbolKind::ENUM_MEMBER,
        SymbolKind::Bool => lsp::SymbolKind::BOOLEAN,
        SymbolKind::Variable => lsp::SymbolKind::NUMBER,
        SymbolKind::ConstInt => lsp::SymbolKind::CONSTANT,
        SymbolKind::ConstBool => lsp::SymbolKind::FUNCTION,
        SymbolKind::Stage => lsp::SymbolKind::NAMESPACE,
        SymbolKind::Rule => lsp::SymbolKind::METHOD,
        SymbolKind::Ending => lsp::SymbolKind::EVENT,
        SymbolKind::Assertion => lsp::SymbolKind::CONSTANT,
        SymbolKind::Checkpoint => lsp::SymbolKind::OBJECT,
        SymbolKind::Parameter => lsp::SymbolKind::VARIABLE,
    }
}

fn completion_kind(kind: SymbolKind) -> lsp::CompletionItemKind {
    match kind {
        SymbolKind::Enum => lsp::CompletionItemKind::ENUM,
        SymbolKind::Constant => lsp::CompletionItemKind::ENUM_MEMBER,
        SymbolKind::Bool | SymbolKind::Parameter => lsp::CompletionItemKind::VARIABLE,
        SymbolKind::Variable => lsp::CompletionItemKind::FIELD,
        SymbolKind::ConstInt => lsp::CompletionItemKind::CONSTANT,
        SymbolKind::ConstBool => lsp::CompletionItemKind::FUNCTION,
        SymbolKind::Stage => lsp::CompletionItemKind::MODULE,
        SymbolKind::Rule => lsp::CompletionItemKind::METHOD,
        SymbolKind::Ending | SymbolKind::Assertion | SymbolKind::Checkpoint => lsp::CompletionItemKind::EVENT,
    }
}

// One root file with everything it includes, as last analyzed.
struct Analysis {
    root: PathBuf,
    map: SourceMap,
    index: Option<Index>,
    diagnostics: Vec<Diagnostic>,
}

// The files a story was read from, with their text.
type Sources = Vec<(PathBuf, String)>;

#[derive(Default)]
struct Server {
    folders: Vec<PathBuf>,
    open: HashMap<PathBuf, String>,
    analyses: Vec<Analysis>,
    // Full-search results per root, kept until a file of that root changes.
    // The last full search of each root, with the files it was made from.
    checked: HashMap<PathBuf, (Sources, Vec<Diagnostic>)>,
    published: HashSet<PathBuf>,
}

pub fn serve() -> Result<(), Box<dyn Error + Sync + Send>> {
    let (connection, io_threads) = Connection::stdio();
    run(&connection)?;

    // The writer thread ends only when its channel closes, so the connection must go before the join.
    drop(connection);
    io_threads.join()?;
    Ok(())
}

pub fn run(connection: &Connection) -> Result<(), Box<dyn Error + Sync + Send>> {
    let legend = lsp::SemanticTokensLegend {
        token_types: TOKEN_TYPES.iter().map(|t| lsp::SemanticTokenType::new(t)).collect(),
        token_modifiers: TOKEN_MODIFIERS.iter().map(|m| lsp::SemanticTokenModifier::new(m)).collect(),
    };

    let capabilities = lsp::ServerCapabilities {
        position_encoding: Some(lsp::PositionEncodingKind::UTF16),
        text_document_sync: Some(lsp::TextDocumentSyncCapability::Options(lsp::TextDocumentSyncOptions {
            open_close: Some(true),
            change: Some(lsp::TextDocumentSyncKind::FULL),
            save: Some(lsp::TextDocumentSyncSaveOptions::Supported(true)),
            ..Default::default()
        })),
        hover_provider: Some(lsp::HoverProviderCapability::Simple(true)),
        definition_provider: Some(lsp::OneOf::Left(true)),
        references_provider: Some(lsp::OneOf::Left(true)),
        rename_provider: Some(lsp::OneOf::Left(true)),
        document_symbol_provider: Some(lsp::OneOf::Left(true)),
        completion_provider: Some(lsp::CompletionOptions::default()),
        semantic_tokens_provider: Some(lsp::SemanticTokensServerCapabilities::SemanticTokensOptions(lsp::SemanticTokensOptions {
            legend,
            full: Some(lsp::SemanticTokensFullOptions::Bool(true)),
            ..Default::default()
        })),
        ..Default::default()
    };

    let parameters: lsp::InitializeParams = serde_json::from_value(connection.initialize(serde_json::to_value(capabilities)?)?)?;
    let mut server = Server::default();
    #[allow(deprecated)]
    let folders: Vec<lsp::Uri> = match parameters.workspace_folders {
        Some(folders) => folders.into_iter().map(|f| f.uri).collect(),
        None => parameters.root_uri.into_iter().collect(),
    };

    server.folders = folders.iter().filter_map(path_of).collect();
    server.analyze(true);
    server.publish(connection)?;

    for message in &connection.receiver {
        match message {
            Message::Request(request) => {
                if connection.handle_shutdown(&request)? {
                    break;
                }

                let response = server.respond(request);
                connection.sender.send(Message::Response(response))?;
            }
            Message::Notification(notification) => {
                if server.notify(notification) {
                    server.publish(connection)?;
                }
            }
            Message::Response(_) => {}
        }
    }

    Ok(())
}

// `file:///d%3A/x/y.tap` to `d:/x/y.tap`, normalized so the same file always gets the same key.
fn path_of(uri: &lsp::Uri) -> Option<PathBuf> {
    let text = uri.as_str().strip_prefix("file://")?;
    let mut bytes = Vec::new();
    let raw = text.as_bytes();
    let mut i = 0;
    while i < raw.len() {
        if raw[i] == b'%'
            && let Some(digits) = text.get(i + 1..i + 3)
            && let Ok(byte) = u8::from_str_radix(digits, 16)
        {
            bytes.push(byte);
            i += 3;
            continue;
        }

        bytes.push(raw[i]);
        i += 1;
    }

    let decoded = String::from_utf8(bytes).ok()?;
    let windows_drive = decoded.len() > 2 && decoded.starts_with('/') && decoded.as_bytes()[2] == b':';
    let path = if windows_drive { &decoded[1..] } else { &decoded[..] };
    Some(normalize(Path::new(path)))
}

fn normalize(path: &Path) -> PathBuf {
    let canonical = load::canonical(path);
    let text = canonical.to_string_lossy();
    PathBuf::from(text.strip_prefix(r"\\?\").unwrap_or(&text).to_string())
}

fn uri_of(path: &Path) -> lsp::Uri {
    let text = path.to_string_lossy().replace('\\', "/");
    let mut out = String::from(if text.starts_with('/') { "file://" } else { "file:///" });
    for byte in text.bytes() {
        let keep = byte.is_ascii_alphanumeric() || b"-._~/".contains(&byte);
        if keep {
            out.push(byte as char);
        } else {
            out += &format!("%{byte:02X}");
        }
    }

    lsp::Uri::from_str(&out).expect("percent-encoded file path is a valid uri")
}

// Unsaved editor text wins over the file on disk.
fn read_open_or_disk(open: &HashMap<PathBuf, String>, path: &Path) -> std::io::Result<String> {
    match open.get(&normalize(path)) {
        Some(text) => Ok(text.clone()),
        None => load::read_disk(path),
    }
}

fn json(value: impl serde::Serialize) -> Value {
    serde_json::to_value(value).unwrap_or(Value::Null)
}

fn parameters<T: DeserializeOwned>(value: Value) -> Option<T> {
    serde_json::from_value(value).ok()
}

impl Server {
    fn read(&self, path: &Path) -> std::io::Result<String> {
        read_open_or_disk(&self.open, path)
    }

    fn files(&self) -> Vec<PathBuf> {
        let mut out: Vec<PathBuf> = self.open.keys().cloned().collect();
        for folder in &self.folders {
            collect_tap_files(folder, &mut out);
        }

        out.sort();
        out.dedup();
        out
    }

    // Re-reads every `.tap` file; `full` also searches the stories whose files are not as they were at their last search.
    fn analyze(&mut self, full: bool) {
        let files = self.files();
        let mut included = HashSet::new();
        for file in &files {
            if let Ok(text) = self.read(file) {
                included.extend(load::includes(file, &text).iter().map(|p| normalize(p)));
            }
        }

        let mut roots: Vec<PathBuf> = files.iter().filter(|f| !included.contains(*f)).cloned().collect();
        if roots.is_empty() {
            roots = files.clone();
        }

        let open = &self.open;
        let read = |path: &Path| read_open_or_disk(open, path);
        let mut loaded_roots = Vec::new();
        for root in roots {
            let mut map = SourceMap::default();
            let (index, diagnostics, model) = match load::load(&root, &mut map, &read) {
                Err(diagnostic) => (None, vec![diagnostic], None),
                Ok(loaded) => {
                    let index = Index::build(&loaded.items, &loaded.tree, loaded.keywords);
                    match ground::ground(&loaded.items, &loaded.tree) {
                        Ok(model) => (Some(index), Vec::new(), Some(model)),
                        Err(diagnostics) => (Some(index), diagnostics, None),
                    }
                }
            };

            let sources: Sources = map.files.iter().map(|f| (f.path.clone(), f.text.clone())).collect();
            loaded_roots.push((root, map, index, diagnostics, model, sources));
        }

        if full {
            // One story after another: each search uses every processor, and only one takes memory at a time.
            for (root, .., model, sources) in &loaded_roots {
                if let Some(model) = model
                    && self.checked.get(root).is_none_or(|(searched, _)| searched != sources)
                {
                    let found = check::check(model, search::default_threads(), STATE_LIMIT).0;
                    self.checked.insert(root.clone(), (sources.clone(), found));
                }
            }
        }

        let mut analyses = Vec::new();
        for (root, map, index, mut diagnostics, model, sources) in loaded_roots {
            // Results of an older version would point at the wrong places.
            if model.is_some()
                && let Some((searched, found)) = self.checked.get(&root)
                && *searched == sources
            {
                diagnostics.extend(found.iter().cloned());
            }

            analyses.push(Analysis { root, map, index, diagnostics });
        }

        self.analyses = analyses;
    }

    fn publish(&mut self, connection: &Connection) -> Result<(), Box<dyn Error + Sync + Send>> {
        let mut by_file: HashMap<PathBuf, Vec<lsp::Diagnostic>> = HashMap::new();
        for file in self.files() {
            by_file.entry(file).or_default();
        }

        for analysis in &self.analyses {
            for diagnostic in &analysis.diagnostics {
                let (path, range) = match analysis.map.file_of(diagnostic.span.start) {
                    Some(file) if !analysis.map.files.is_empty() => (normalize(&analysis.map.files[file].path), range_of(&analysis.map, &diagnostic.span)),
                    _ => (analysis.root.clone(), lsp::Range::default()),
                };

                let mut message = diagnostic.message.clone();
                for note in &diagnostic.notes {
                    message += &format!("\n{note}");
                }

                let severity = match diagnostic.level {
                    Level::Error => lsp::DiagnosticSeverity::ERROR,
                    Level::Warning => lsp::DiagnosticSeverity::WARNING,
                    Level::Information => lsp::DiagnosticSeverity::INFORMATION,
                    Level::Hint => lsp::DiagnosticSeverity::HINT,
                };

                let entry = by_file.entry(path).or_default();
                if !entry.iter().any(|d| d.range == range && d.message == message) {
                    entry.push(lsp::Diagnostic { range, severity: Some(severity), source: Some("tapestry".to_string()), message, ..Default::default() });
                }
            }
        }

        let stale: Vec<PathBuf> = self.published.iter().filter(|p| !by_file.contains_key(*p)).cloned().collect();
        for path in stale {
            by_file.insert(path, Vec::new());
        }

        self.published = by_file.keys().cloned().collect();
        for (path, diagnostics) in by_file {
            let parameters = lsp::PublishDiagnosticsParams { uri: uri_of(&path), diagnostics, version: None };
            connection.sender.send(Message::Notification(Notification::new("textDocument/publishDiagnostics".to_string(), parameters)))?;
        }

        Ok(())
    }

    // Returns whether diagnostics should be published again.
    fn notify(&mut self, notification: Notification) -> bool {
        match notification.method.as_str() {
            "textDocument/didOpen" => {
                let Some(p) = parameters::<lsp::DidOpenTextDocumentParams>(notification.params) else {
                    return false;
                };

                let Some(path) = path_of(&p.text_document.uri) else {
                    return false;
                };

                self.open.insert(path, p.text_document.text);
                self.analyze(false);
                true
            }
            "textDocument/didChange" => {
                let Some(p) = parameters::<lsp::DidChangeTextDocumentParams>(notification.params) else {
                    return false;
                };

                let (Some(path), Some(change)) = (path_of(&p.text_document.uri), p.content_changes.into_iter().last()) else {
                    return false;
                };

                self.open.insert(path.clone(), change.text);
                self.analyze(false);
                true
            }
            "textDocument/didSave" => {
                self.analyze(true);
                true
            }
            "textDocument/didClose" => {
                let Some(p) = parameters::<lsp::DidCloseTextDocumentParams>(notification.params) else {
                    return false;
                };

                let Some(path) = path_of(&p.text_document.uri) else {
                    return false;
                };

                // Closing without saving falls back to the text on disk.
                self.open.remove(&path);
                self.analyze(false);
                true
            }
            _ => false,
        }
    }

    fn respond(&self, request: Request) -> Response {
        let id = request.id.clone();
        match self.handle(&request.method, request.params) {
            Ok(value) => Response::new_ok(id, value),
            Err((code, message)) => Response::new_err(id, code as i32, message),
        }
    }

    fn handle(&self, method: &str, params: Value) -> Result<Value, (ErrorCode, String)> {
        let invalid = || (ErrorCode::InvalidParams, format!("invalid parameters for `{method}`"));
        let value = match method {
            "textDocument/hover" => json(self.hover(&parameters::<lsp::HoverParams>(params).ok_or_else(invalid)?.text_document_position_params)),
            "textDocument/definition" => {
                json(self.definition(&parameters::<lsp::GotoDefinitionParams>(params).ok_or_else(invalid)?.text_document_position_params))
            }
            "textDocument/references" => json(self.references(&parameters::<lsp::ReferenceParams>(params).ok_or_else(invalid)?)),
            "textDocument/rename" => {
                let request = parameters::<lsp::RenameParams>(params).ok_or_else(invalid)?;
                json(self.rename(&request).map_err(|message| (ErrorCode::InvalidParams, message))?)
            }
            "textDocument/documentSymbol" => json(self.outline(&parameters::<lsp::DocumentSymbolParams>(params).ok_or_else(invalid)?.text_document.uri)),
            "textDocument/completion" => {
                json(self.completion(&parameters::<lsp::CompletionParams>(params).ok_or_else(invalid)?.text_document_position.text_document.uri))
            }
            "textDocument/semanticTokens/full" => json(self.semantic_tokens(&parameters::<lsp::SemanticTokensParams>(params).ok_or_else(invalid)?.text_document.uri)),
            _ => return Err((ErrorCode::MethodNotFound, format!("unhandled method `{method}`"))),
        };

        Ok(value)
    }

    // The analysis that holds a file, preferring the one rooted at it, and the file's index in its source map.
    fn locate(&self, uri: &lsp::Uri) -> Option<(&Analysis, usize)> {
        let path = path_of(uri)?;
        let find = |analysis: &Analysis| analysis.map.files.iter().position(|f| normalize(&f.path) == path);
        self.analyses
            .iter()
            .filter(|a| a.root == path)
            .chain(self.analyses.iter())
            .find_map(|a| find(a).map(|file| (a, file)))
    }

    fn occurrence_at(&self, position: &lsp::TextDocumentPositionParams) -> Option<(&Analysis, &Index, usize)> {
        let (analysis, file) = self.locate(&position.text_document.uri)?;
        let index = analysis.index.as_ref()?;
        let offset = analysis.map.offset(file, position.position.line, position.position.character);
        let occurrence = index.at(offset)?;
        Some((analysis, index, occurrence.symbol))
    }

    fn hover(&self, position: &lsp::TextDocumentPositionParams) -> Option<lsp::Hover> {
        let (analysis, index, symbol) = self.occurrence_at(position)?;
        let declared = &index.symbols[symbol];
        let file = analysis.map.file_of(declared.span.start)?;
        let source = &analysis.map.files[file];
        let local = declared.span.start - source.base;
        let start = source.text[..local].rfind('\n').map_or(0, |i| i + 1);
        let end = source.text[local..].find('\n').map_or(source.text.len(), |i| local + i);
        let line = source.text[start..end].trim();
        let value = format!("```tapestry\n{line}\n```\n{} `{}`", declared.kind.word(), declared.name);
        Some(lsp::Hover { contents: lsp::HoverContents::Markup(lsp::MarkupContent { kind: lsp::MarkupKind::Markdown, value }), range: None })
    }

    fn definition(&self, position: &lsp::TextDocumentPositionParams) -> Option<lsp::GotoDefinitionResponse> {
        let (analysis, index, symbol) = self.occurrence_at(position)?;
        Some(lsp::GotoDefinitionResponse::Scalar(location(&analysis.map, &index.symbols[symbol].span)))
    }

    fn references(&self, request: &lsp::ReferenceParams) -> Option<Vec<lsp::Location>> {
        let (analysis, index, symbol) = self.occurrence_at(&request.text_document_position)?;
        let include_declaration = request.context.include_declaration;
        Some(index.uses_of(symbol).filter(|o| include_declaration || !o.declaration).map(|o| location(&analysis.map, &o.span)).collect())
    }

    // `lsp_types::Uri` hashes only its text, so clippy's mutable-key warning is a false positive; WorkspaceEdit needs this map.
    #[allow(clippy::mutable_key_type)]
    fn rename(&self, request: &lsp::RenameParams) -> Result<lsp::WorkspaceEdit, String> {
        let single_word = matches!(lexer::tokenize(&request.new_name, 0).as_deref(), Ok([word, end]) if word.kind == TokenKind::Word(request.new_name.clone()) && end.kind == TokenKind::End);
        if !single_word || request.new_name == STAGE {
            return Err(format!("`{}` is not a valid name", request.new_name));
        }

        let Some((analysis, index, symbol)) = self.occurrence_at(&request.text_document_position) else {
            return Err("no name here".to_string());
        };

        let mut changes: HashMap<lsp::Uri, Vec<lsp::TextEdit>> = HashMap::new();
        for occurrence in index.uses_of(symbol) {
            let place = location(&analysis.map, &occurrence.span);
            changes.entry(place.uri).or_default().push(lsp::TextEdit { range: place.range, new_text: request.new_name.clone() });
        }

        Ok(lsp::WorkspaceEdit { changes: Some(changes), ..Default::default() })
    }

    fn outline(&self, uri: &lsp::Uri) -> Option<lsp::DocumentSymbolResponse> {
        let (analysis, file) = self.locate(uri)?;
        let index = analysis.index.as_ref()?;
        let in_file = |span: &Span| analysis.map.file_of(span.start) == Some(file);
        #[allow(deprecated)]
        let entry = |symbol: usize, children: Option<Vec<lsp::DocumentSymbol>>| {
            let declared = &index.symbols[symbol];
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

        let mut out = Vec::new();
        for (i, declared) in index.symbols.iter().enumerate() {
            if !in_file(&declared.span) || matches!(declared.kind, SymbolKind::Parameter | SymbolKind::Rule | SymbolKind::Constant) {
                continue;
            }

            let owned = |kind: SymbolKind, owner: &dyn Fn(usize) -> bool| -> Vec<lsp::DocumentSymbol> {
                (0..index.symbols.len()).filter(|&s| index.symbols[s].kind == kind && owner(s)).map(|s| entry(s, None)).collect()
            };

            let children = match declared.kind {
                SymbolKind::Stage => Some(owned(SymbolKind::Rule, &|s| index.symbols[s].container == Some(i))),
                // Constants follow their type directly in declaration order.
                SymbolKind::Enum => Some(owned(SymbolKind::Constant, &|s| {
                    s > i && (i + 1..s).all(|between| index.symbols[between].kind == SymbolKind::Constant)
                })),
                _ => None,
            };

            out.push(entry(i, children));
        }

        Some(lsp::DocumentSymbolResponse::Nested(out))
    }

    fn completion(&self, uri: &lsp::Uri) -> lsp::CompletionResponse {
        let mut items: Vec<lsp::CompletionItem> = KEYWORDS
            .iter()
            .map(|k| lsp::CompletionItem { label: k.to_string(), kind: Some(lsp::CompletionItemKind::KEYWORD), ..Default::default() })
            .collect();

        if let Some((analysis, _)) = self.locate(uri)
            && let Some(index) = &analysis.index
        {
            let mut seen = HashSet::new();
            for declared in index.symbols.iter().filter(|s| s.kind != SymbolKind::Parameter) {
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

    fn semantic_tokens(&self, uri: &lsp::Uri) -> Option<lsp::SemanticTokensResult> {
        let (analysis, file) = self.locate(uri)?;
        let index = analysis.index.as_ref()?;
        let mut spans: Vec<(Span, u32, u32)> = index.keywords.iter().map(|span| (span.clone(), 0, 0)).collect();
        spans.extend(index.occurrences.iter().map(|o| {
            let (token, modifiers) = token_type(index.symbols[o.symbol].kind);
            (o.span.clone(), token, modifiers | u32::from(o.declaration))
        }));
        spans.retain(|(span, ..)| analysis.map.file_of(span.start) == Some(file));
        spans.sort_by_key(|(span, ..)| span.start);
        spans.dedup_by_key(|(span, ..)| span.start);

        let mut data = Vec::new();
        let (mut previous_line, mut previous_column) = (0, 0);
        for (span, token_type, modifiers) in spans {
            let Some((_, line, column)) = analysis.map.position(span.start) else {
                continue;
            };

            let source = &analysis.map.files[file];
            let length = source.text[span.start - source.base..span.end - source.base].encode_utf16().count() as u32;
            let delta_line = line - previous_line;
            let delta_start = if delta_line == 0 { column - previous_column } else { column };
            data.push(lsp::SemanticToken { delta_line, delta_start, length, token_type, token_modifiers_bitset: modifiers });
            (previous_line, previous_column) = (line, column);
        }

        Some(lsp::SemanticTokensResult::Tokens(lsp::SemanticTokens { result_id: None, data }))
    }
}

fn range_of(map: &SourceMap, span: &Span) -> lsp::Range {
    let position = |offset: usize| map.position(offset).map_or(lsp::Position::default(), |(_, line, character)| lsp::Position { line, character });
    lsp::Range { start: position(span.start), end: position(span.end) }
}

fn location(map: &SourceMap, span: &Span) -> lsp::Location {
    let path = map.file_of(span.start).map_or_else(PathBuf::new, |file| normalize(&map.files[file].path));
    lsp::Location { uri: uri_of(&path), range: range_of(map, span) }
}

// Every `.tap` file under a folder. A link can lead back up, so each folder is read once.
fn collect_tap_files(folder: &Path, out: &mut Vec<PathBuf>) {
    let mut seen = HashSet::new();
    let mut folders = vec![folder.to_path_buf()];
    while let Some(folder) = folders.pop() {
        if !seen.insert(normalize(&folder)) {
            continue;
        }

        let Ok(entries) = std::fs::read_dir(&folder) else {
            continue;
        };

        for entry in entries.flatten() {
            let path = entry.path();
            let name = entry.file_name().to_string_lossy().to_string();
            if path.is_dir() {
                if !name.starts_with('.') && name != "target" && name != "node_modules" {
                    folders.push(path);
                }

                continue;
            }

            if path.extension().is_some_and(|e| e == "tap") {
                out.push(normalize(&path));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lsp_server::RequestId;
    use serde_json::json;

    struct Client {
        connection: Connection,
        next_id: i32,
    }

    impl Client {
        fn request(&mut self, method: &str, params: Value) -> Response {
            self.next_id += 1;
            let id = RequestId::from(self.next_id);
            self.connection.sender.send(Message::Request(Request::new(id.clone(), method.to_string(), params))).unwrap();
            loop {
                match self.connection.receiver.recv().unwrap() {
                    Message::Response(response) if response.id == id => return response,
                    _ => {}
                }
            }
        }

        fn notify(&self, method: &str, params: Value) {
            self.connection.sender.send(Message::Notification(Notification::new(method.to_string(), params))).unwrap();
        }

        // Diagnostics published for one file, skipping notifications for other files.
        fn diagnostics_for(&self, uri: &lsp::Uri) -> Vec<lsp::Diagnostic> {
            loop {
                if let Message::Notification(n) = self.connection.receiver.recv().unwrap()
                    && n.method == "textDocument/publishDiagnostics"
                {
                    let p: lsp::PublishDiagnosticsParams = serde_json::from_value(n.params).unwrap();
                    if p.uri == *uri {
                        return p.diagnostics;
                    }
                }
            }
        }
    }

    fn position(uri: &lsp::Uri, line: u32, character: u32) -> Value {
        json!({ "textDocument": { "uri": uri }, "position": { "line": line, "character": character } })
    }

    #[test]
    fn server_answers_over_a_connection() {
        let directory = std::env::temp_dir().join(format!("tapestry-lsp-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(directory.join("flags.tap"), "bool 텐페니_사망 = false;\nbool 타워_완료 = false;\nbool 계약_완료 = false;\n").unwrap();
        let main = "import \"flags.tap\";\nstart 텐페니_타워;\nstage 텐페니_타워 {\n    rule 구울_입주_협상 requires !텐페니_사망 && !타워_완료 { 타워_완료 = true; }\n    rule 텐페니_처형 requires !텐페니_사망 && !계약_완료 { 텐페니_사망 = true; 계약_완료 = true; }\n}\nending 둘_다_완료 requires 타워_완료 && 계약_완료;\n";
        std::fs::write(directory.join("main.tap"), main).unwrap();
        let folder = uri_of(&normalize(&directory));
        let main_uri = uri_of(&normalize(&directory.join("main.tap")));

        let (server_side, client_side) = Connection::memory();
        let server = std::thread::spawn(move || run(&server_side).unwrap());
        let mut client = Client { connection: client_side, next_id: 0 };
        client.request("initialize", json!({ "capabilities": {}, "workspaceFolders": [{ "uri": folder, "name": "test" }] }));
        client.notify("initialized", json!({}));

        // The full search runs at startup and finds Holloway's Tenpenny dead end.
        let diagnostics = client.diagnostics_for(&main_uri);
        assert!(diagnostics.iter().any(|d| d.message.starts_with("dead end")), "{diagnostics:?}");

        // `텐페니_사망` on line 4, column 30, is declared in the included file.
        let hover = client.request("textDocument/hover", position(&main_uri, 3, 30));
        assert!(hover.response_result.unwrap().to_string().contains("bool `텐페니_사망`"));
        let definition: lsp::Location = serde_json::from_value(client.request("textDocument/definition", position(&main_uri, 3, 30)).response_result.unwrap()).unwrap();
        assert!(definition.uri.as_str().ends_with("flags.tap"), "{}", definition.uri.as_str());
        assert_eq!(definition.range.start, lsp::Position { line: 0, character: 5 });

        let references: Vec<lsp::Location> = serde_json::from_value(
            client.request("textDocument/references", json!({ "textDocument": { "uri": main_uri }, "position": { "line": 3, "character": 30 }, "context": { "includeDeclaration": true } })).response_result.unwrap(),
        )
        .unwrap();
        assert_eq!(references.len(), 4);

        let tokens: lsp::SemanticTokens = serde_json::from_value(client.request("textDocument/semanticTokens/full", json!({ "textDocument": { "uri": main_uri } })).response_result.unwrap()).unwrap();
        let first = &tokens.data[0];
        assert_eq!((first.delta_line, first.delta_start, first.length, first.token_type), (0, 0, 6, 0));

        let refused = client.request("textDocument/rename", json!({ "textDocument": { "uri": main_uri }, "position": { "line": 3, "character": 30 }, "newName": "stage" }));
        assert!(refused.response_result.is_err(), "{refused:?}");
        let refused = client.request("textDocument/rename", json!({ "textDocument": { "uri": main_uri }, "position": { "line": 3, "character": 30 }, "newName": "두 단어" }));
        assert!(refused.response_result.is_err());

        // Typing an unknown name shows up before saving.
        let broken = main.replace("!타워_완료 {", "!모름 {");
        client.notify("textDocument/didChange", json!({ "textDocument": { "uri": main_uri, "version": 2 }, "contentChanges": [{ "text": broken }] }));
        let diagnostics = client.diagnostics_for(&main_uri);
        assert!(diagnostics.iter().any(|d| d.message == "unknown name `모름`"), "{diagnostics:?}");

        client.request("shutdown", Value::Null);
        client.notify("exit", Value::Null);
        server.join().unwrap();
    }
}