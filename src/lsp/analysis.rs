use super::*;

// One root file with every file it uses, as last analyzed.
pub(super) struct Analysis {
    // Tells it from the analyses before it.
    pub(super) number: u64,
    pub(super) root: PathBuf,
    pub(super) map: SourceMap,
    // None when the root file could not be read.
    pub(super) index: Option<Arc<Index>>,
    // Whether every file could be read and parsed.
    pub(super) whole: bool,
    // Whether a file could not be read, so that it may be there by now.
    pub(super) unread: bool,
    pub(super) diagnostics: Vec<Diagnostic>,
    // What is left to ground, until a thread takes it.
    pub(super) loaded: Option<Loaded>,
    pub(super) grounding: Option<Work>,
    // None until it is grounded, when there are errors or no `start`, and once it was searched.
    pub(super) model: Option<Arc<Model>>,
    // Whether its search ran short of memory beside others, and gets all of it next.
    pub(super) alone: bool,
}

// The files a story was read from, with their text.
pub(super) type Sources = Vec<(PathBuf, String)>;

impl Analysis {
    pub(super) fn new(number: u64, root: PathBuf, files: &Files) -> Self {
        let mut map = SourceMap::default();
        let (index, diagnostics, loaded, unread) = match load::load(&root, &mut map, files) {
            Err(diagnostic) => (None, vec![diagnostic], None, true),
            Ok(mut loaded) => {
                let (index, errors) = (
                    Some(Arc::new(Index::new(&loaded))),
                    std::mem::take(&mut loaded.errors),
                );
                let (whole, unread) = (errors.is_empty(), loaded.unread);
                (index, errors, whole.then_some(loaded), unread)
            }
        };

        Analysis {
            number,
            root,
            map,
            index,
            whole: loaded.is_some(),
            unread,
            diagnostics,
            loaded,
            grounding: None,
            model: None,
            alone: false,
        }
    }

    // Whether all its mistakes are known.
    pub(super) fn is_grounded(&self) -> bool {
        self.loaded.is_none() && self.grounding.is_none()
    }

    pub(super) fn sources(&self) -> Sources {
        self.map
            .files
            .iter()
            .map(|f| (f.path.clone(), f.text.clone()))
            .collect()
    }

    pub(super) fn is_from(&self, sources: &Sources) -> bool {
        self.map.files.len() == sources.len()
            && self
                .map
                .files
                .iter()
                .zip(sources)
                .all(|(f, (path, text))| f.path == *path && f.text == *text)
    }

    // Whether another analysis would find the same; a file that was missing could be there by now.
    pub(super) fn is_current(&self, files: &Files) -> bool {
        !self.unread
            && self.map.files.iter().all(|f| {
                files
                    .with(&f.path, |text| load::without_mark(text) == f.text)
                    .unwrap_or(false)
            })
    }
}

impl Server {
    // Analyzes the stories whose files are not as they were.
    // With a wanted file, only the story `locate` would answer from is analyzed; the others keep what they had and wait.
    pub(super) fn analyze(&mut self, wanted: Option<&Path>) {
        let files = self.files();
        let mut before = std::mem::take(&mut self.outlines);
        for file in &files {
            let known = before.remove(file);
            let read = self.files.with(file, |text| match known {
                Some((same, outline)) if same == text => (same, outline),
                _ => (text.to_string(), load::outline(text)),
            });
            if let Ok(read) = read {
                self.outlines.insert(file.clone(), read);
            }
        }

        // A story begins in each file with a `start`; the files that no story uses are looked at on their own.
        // Those nearest the top come first, because the ones below may be written to be used from there.
        let starts = |file: &PathBuf| {
            self.outlines
                .get(file)
                .is_some_and(|(_, outline)| outline.starts)
        };
        let (mut roots, mut rest): (Vec<PathBuf>, Vec<PathBuf>) =
            files.into_iter().partition(starts);
        rest.sort_by_key(|file| file.components().count());
        let stories = roots.len();
        let mut reached = HashSet::new();
        // For each folder, the first story from there that holds each file.
        // The files a story before it holds hold all they use from that folder too, so each file is walked once for each folder.
        let mut first_from: HashMap<PathBuf, HashMap<PathBuf, usize>> = HashMap::new();
        for (i, root) in std::mem::take(&mut roots)
            .into_iter()
            .chain(rest)
            .enumerate()
        {
            if i >= stories && reached.contains(&root) {
                continue;
            }

            let folder = load::folder_of(&root);
            let first = first_from.entry(folder.to_path_buf()).or_default();
            let mut left = vec![root.clone()];
            while let Some(file) = left.pop() {
                if let std::collections::hash_map::Entry::Vacant(entry) = first.entry(file.clone())
                {
                    entry.insert(roots.len());
                    left.extend(
                        self.outlines
                            .get(&file)
                            .iter()
                            .flat_map(|(_, outline)| &outline.uses)
                            .map(|path| self.files.canonical(&folder.join(path))),
                    );
                    reached.insert(file);
                }
            }

            roots.push(root);
        }

        // As `locate` picks: the story rooted at the file, otherwise the first one that holds it.
        let wanted = wanted.map(|file| self.files.canonical(file));
        let answering = wanted.and_then(|file| {
            roots.iter().position(|root| *root == file).or_else(|| {
                first_from
                    .values()
                    .filter_map(|first| first.get(&file))
                    .min()
                    .copied()
            })
        });
        let mut waiting = false;

        let mut before: HashMap<PathBuf, Analysis> = std::mem::take(&mut self.analyses)
            .into_iter()
            .map(|a| (a.root.clone(), a))
            .collect();
        let mut stories: Vec<(PathBuf, Option<Analysis>, bool)> = roots
            .into_iter()
            .enumerate()
            .map(|(i, root)| {
                let old = before.remove(&root);
                let current = old
                    .as_ref()
                    .is_some_and(|analysis| analysis.is_current(&self.files));
                let now = current || answering.is_none_or(|answering| answering == i);
                waiting |= !now;
                // A story that waits keeps what it had, and one that had nothing waits with nothing.
                (
                    root,
                    if current || !now { old } else { None },
                    now && !current,
                )
            })
            .collect();
        let mut changed: Vec<&mut (PathBuf, Option<Analysis>, bool)> = stories
            .iter_mut()
            .filter(|(_, _, changed)| *changed)
            .collect();
        let each = changed.len().div_ceil(search::default_threads()).max(1);
        let mut shares: Vec<&mut [&mut (PathBuf, Option<Analysis>, bool)]> =
            changed.chunks_mut(each).collect();
        search::on_threads(&mut shares, |_, share| {
            for (root, analysis, _) in share.iter_mut().map(|story| &mut **story) {
                *analysis = Some(Analysis::new(0, root.clone(), &self.files));
            }
        });
        for analysis in changed
            .into_iter()
            .filter_map(|(_, analysis, _)| analysis.as_mut())
        {
            self.analyzed += 1;
            analysis.number = self.analyzed;
        }

        self.analyses = stories
            .into_iter()
            .filter_map(|(_, analysis, _)| analysis)
            .collect();
        if waiting {
            self.pending.analysis = true;
            self.pending.publish = true;
        }
    }

    // Grounds the changed stories on other threads, because a large one takes longer than an answer may.
    pub(super) fn ground_changed(&mut self) {
        let mut work = Vec::new();
        for analysis in &mut self.analyses {
            if let (Some(loaded), Some(index)) = (analysis.loaded.take(), &analysis.index) {
                let stop = Arc::new(AtomicBool::new(false));
                analysis.grounding = Some(Work(stop.clone()));
                work.push((analysis.number, loaded, index.clone(), stop));
            }
        }

        if work.is_empty() {
            return;
        }

        let events = self.events.clone();
        let count = work.len().min(search::default_threads());
        let left = Mutex::new(work.into_iter());
        let ground = Arc::new(move || {
            let mut threads = vec![(); count];
            // The search needs the other half of the memory.
            let room = memory::available() / 2 / count;
            let next = || lock(&left).next();
            search::on_threads(&mut threads, |_, _| {
                while let Some((number, loaded, index, stop)) = next() {
                    let grounded = catch_unwind(AssertUnwindSafe(|| {
                        ground::ground(&loaded, &index, room, &stop)
                    }));
                    // Nobody listens any more once the server ends.
                    let _ = events.send(Event::Grounded(
                        number,
                        grounded
                            .unwrap_or_else(|_| Err(vec![crashed("reading the story")]))
                            .map(|model| model.map(Arc::new)),
                    ));
                }
            });
        });

        // Without a thread to spare, the mistakes are still found.
        let elsewhere = ground.clone();
        if std::thread::Builder::new()
            .spawn(move || elsewhere())
            .is_err()
        {
            ground();
        }
    }

    // Marks the stories whose files are not as they were at their last search.
    pub(super) fn plan_searches(&mut self) {
        self.checked
            .retain(|root, _| self.analyses.iter().any(|a| a.root == *root));
        let is_checked = |a: &Analysis| {
            self.checked
                .get(&a.root)
                .is_some_and(|(sources, _)| a.is_from(sources))
        };
        // Only a story whose every file is as it is on disk was saved; one with an edit not saved yet waits for its own save.
        let is_saved = |a: &Analysis| {
            a.sources()
                .iter()
                .all(|(path, text)| std::fs::read_to_string(path).is_ok_and(|disk| disk == *text))
        };
        self.unsearched = self
            .analyses
            .iter()
            .filter(|a| !is_checked(a) && is_saved(a))
            .map(|a| (a.root.clone(), a.sources()))
            .collect();
        self.running.retain(|running| {
            self.analyses
                .iter()
                .any(|a| a.root == running.root && a.is_from(&running.sources))
        });
    }

    // Starts every search that waits; those that need all the memory go one by one, after the others.
    pub(super) fn search_next(&mut self) {
        let is_saved = |a: &Analysis| {
            self.unsearched
                .get(&a.root)
                .is_some_and(|sources| a.is_from(sources))
        };
        let waiting = |a: &&Analysis| {
            a.model.is_some()
                && is_saved(a)
                && !self.running.iter().any(|running| running.root == a.root)
        };
        let mut next: Vec<&Analysis> = self
            .analyses
            .iter()
            .filter(waiting)
            .filter(|a| !a.alone)
            .collect();
        if next.is_empty() && self.running.is_empty() {
            next.extend(self.analyses.iter().find(waiting));
        }

        // One that was called off holds its memory until its thread ends, and each thread holds the turns.
        let beside = next.len() > 1 || Arc::strong_count(&self.turns) > 1;

        if !next.is_empty() {
            self.running
                .iter_mut()
                .for_each(|running| running.beside = true);
        }

        for analysis in next {
            let Some(model) = analysis.model.clone() else {
                continue;
            };

            self.searched += 1;
            let number = self.searched;
            let stop = Arc::new(AtomicBool::new(false));
            let work = Work(stop.clone());
            let (events, turns) = (self.events.clone(), self.turns.clone());
            let search = move || {
                let pass = |_| {
                    turns.give();
                    turns.take();
                    stop.load(Ordering::Relaxed)
                };
                turns.take();
                let found = catch_unwind(AssertUnwindSafe(|| {
                    check::check_until(
                        &model,
                        search::default_threads(),
                        search::STATE_LIMIT,
                        false,
                        &pass,
                    )
                }));
                turns.give();
                drop(turns);
                let found = found.map(|found| {
                    found.map(|(diagnostics, summary)| (diagnostics, summary.complete))
                });
                let _ = events.send(Event::Searched(
                    number,
                    found.unwrap_or_else(|_| Some((vec![crashed("the search")], true))),
                ));
            };

            if std::thread::Builder::new().spawn(search).is_ok() {
                self.running.push(Running {
                    number,
                    root: analysis.root.clone(),
                    sources: analysis.sources(),
                    beside,
                    _work: work,
                });
            }
        }
    }

    // Takes over what another thread did.
    pub(super) fn finish(&mut self, event: Event) {
        match event {
            Event::Grounded(number, grounded) => {
                if let Some(analysis) = self.analyses.iter_mut().find(|a| a.number == number) {
                    analysis.grounding = None;
                    match grounded {
                        Ok(model) => analysis.model = model,
                        Err(diagnostics) => analysis.diagnostics = diagnostics,
                    }
                }
            }
            Event::Searched(number, found) => {
                let running = self
                    .running
                    .iter()
                    .position(|running| running.number == number)
                    .map(|at| self.running.remove(at));
                if let (Some(running), Some((diagnostics, complete))) = (running, found) {
                    let again = !complete && running.beside;
                    if let Some(analysis) = self
                        .analyses
                        .iter_mut()
                        .find(|a| a.root == running.root && a.is_from(&running.sources))
                    {
                        analysis.alone = again;
                        if !again {
                            analysis.model = None;
                        }
                    }

                    if !again {
                        self.unsearched.remove(&running.root);
                        self.checked
                            .insert(running.root.clone(), (running.sources.clone(), diagnostics));
                    }
                }
            }
        }

        self.pending.publish = true;
    }

    pub(super) fn call_off(&mut self) {
        self.analyses.clear();
        self.running.clear();
    }

    pub(super) fn publish(
        &mut self,
        connection: &Connection,
    ) -> Result<(), Box<dyn Error + Sync + Send>> {
        let mut by_file: HashMap<PathBuf, Vec<lsp::Diagnostic>> = HashMap::new();
        for file in self.files() {
            by_file.entry(file).or_default();
        }

        let mut seen = HashSet::new();
        for analysis in &self.analyses {
            // Results of an older version would point at the wrong places.
            let checked = self
                .checked
                .get(&analysis.root)
                .filter(|(sources, _)| analysis.is_from(sources));
            for diagnostic in analysis
                .diagnostics
                .iter()
                .chain(checked.iter().flat_map(|(_, found)| found))
            {
                let (path, range) = match analysis.map.file_of(diagnostic.span.start) {
                    Some(file) if !analysis.map.files.is_empty() => (
                        self.files.canonical(&analysis.map.files[file].path),
                        range_of(&analysis.map, &diagnostic.span),
                    ),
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

                let place = [range.start, range.end].map(|p| (p.line, p.character));
                if seen.insert((path.clone(), place, message.clone())) {
                    by_file.entry(path).or_default().push(lsp::Diagnostic {
                        range,
                        severity: Some(severity),
                        source: Some("tapestry".to_string()),
                        message,
                        ..Default::default()
                    });
                }
            }
        }

        // A file that is gone has nothing to report any more.
        let files: HashSet<PathBuf> = self.files().into_iter().collect();
        for path in self.published.keys().filter(|path| !files.contains(*path)) {
            by_file.entry(path.clone()).or_default();
        }

        // Until its story is grounded, a file keeps what was said about it, instead of losing it for a moment.
        for file in self
            .analyses
            .iter()
            .filter(|a| !a.is_grounded())
            .flat_map(|a| &a.map.files)
        {
            by_file.remove(&self.files.canonical(&file.path));
        }

        for (path, diagnostics) in by_file {
            if self.published.get(&path) == Some(&diagnostics) {
                continue;
            }

            self.published.insert(path.clone(), diagnostics.clone());
            let parameters = lsp::PublishDiagnosticsParams {
                uri: uri_of(&path),
                diagnostics,
                version: None,
            };
            connection
                .sender
                .send(Message::Notification(Notification::new(
                    "textDocument/publishDiagnostics".to_string(),
                    parameters,
                )))?;
        }

        Ok(())
    }
}
