use super::*;

// None for a file without `start`: its names and types are checked, but there is no story to search.
// `room` is about how many bytes the story may take.
// Once `stop` is set the rest is skipped, and what comes back means nothing.
pub fn ground(
    loaded: &Loaded,
    index: &Index,
    room: usize,
    stop: &AtomicBool,
) -> Result<Option<Model>, Vec<Diagnostic>> {
    // A rule or function with parameters is grounded once per instance, so one mistake can be found many times.
    build(loaded, index, room, stop).map_err(|mut errors| {
        let mut seen = HashSet::new();
        errors.retain(|e| seen.insert((e.message.clone(), e.span.clone())));
        errors
    })
}

pub(super) fn build(
    loaded: &Loaded,
    index: &Index,
    room: usize,
    stop: &AtomicBool,
) -> Result<Option<Model>, Vec<Diagnostic>> {
    let names = &index.names;
    let mut g = Grounder {
        tree: &loaded.tree,
        names,
        index,
        functions: HashMap::new(),
        function_reads: HashMap::new(),
        function_costs: HashMap::new(),
        visited: HashSet::new(),
        declaring: true,
        enumerations: Vec::new(),
        enumeration_index: HashMap::new(),
        constants: Vec::new(),
        constant_index: HashMap::new(),
        declarations: HashMap::new(),
        definitions: HashMap::new(),
        tables: HashMap::new(),
        constant_values: HashMap::new(),
        variables: Vec::new(),
        locals: Vec::new(),
        function_bounds: HashMap::new(),
        entries: HashMap::new(),
        slices: HashMap::new(),
        slice_bounds: HashMap::new(),
        parameter_bounds: Vec::new(),
        stages: Vec::new(),
        stage_index: HashMap::new(),
        schemas: Vec::new(),
        schema_index: HashMap::new(),
        checking: false,
        fixed: None,
        errors: names.errors.clone(),
        at: 0..0,
        bytes: 0,
        room,
        stop,
        ending_index: HashMap::new(),
        claims: Interned::default(),
        nested: Interned::default(),
        picks: Vec::new(),
        too_large: None,
        found: None,
        unchecked: Vec::new(),
        checking_arguments: false,
        checked_calls: HashMap::new(),
        binary: Rc::default(),
        kept: 0,
    };

    for item in loaded.items() {
        if let ItemKind::Enum(name, constants) = &item.kind {
            g.declare_enum(name, constants);
        }
    }

    for item in loaded.items() {
        if let Some(definition) = Definition::of(&item.kind)
            && let Some(symbol) = names.declared(definition.name())
        {
            g.definitions.insert(symbol, definition);
        }
    }

    for item in loaded.items() {
        if let ItemKind::Const(declaration) = &item.kind
            && !declaration.indices.is_empty()
        {
            g.declare_table(declaration);
        }
    }

    g.drop_circles(loaded, index);
    // The stages come first: the value of a variable can call a function that compares the stage.
    for item in loaded.items() {
        if let ItemKind::Stage(name, _) = &item.kind
            && let Some(symbol) = names.declared(name)
        {
            g.stage_index.insert(symbol, g.stages.len());
            g.stages.push(Stage {
                name: names.label(symbol),
                span: name.span.clone(),
                rules: Vec::new(),
                fallback: Vec::new(),
            });
        }
    }

    for item in loaded.items() {
        if let ItemKind::Variable(declaration) = &item.kind {
            g.declare_variable(declaration);
        }
    }

    // Every function the rest can call, callees first.
    g.declaring = false;
    let definitions: Vec<usize> = loaded
        .items()
        .filter_map(|item| Definition::of(&item.kind))
        .filter_map(|definition| names.declared(definition.name()))
        .collect();
    g.compile_definitions(definitions);

    let mut start = None;
    for (module, item) in loaded
        .modules
        .iter()
        .enumerate()
        .flat_map(|(i, module)| module.items.iter().map(move |item| (i, item)))
    {
        if let ItemKind::Start(path) = &item.kind {
            if module != 0 {
                g.errors.push(
                    Diagnostic::error(
                        "`start` is only allowed in the file that is checked",
                        path.span(),
                        "in a used file",
                    )
                    .note("move it to the file that uses this one"),
                );
            } else if start.is_some() {
                g.errors.push(Diagnostic::error(
                    "`start` is declared twice",
                    path.span(),
                    "second `start`",
                ));
            } else {
                start = Some(g.stage(path));
            }
        }
    }

    let schemas = g.declare_schemas(loaded);
    g.check_definitions(loaded);
    let rules = g.ground_rules();
    let endings = g.endings(loaded);
    let mut assertions = Assertions::default();
    for item in loaded.items() {
        if let ItemKind::Assert(name, claim) = &item.kind
            && let Some(symbol) = names.declared(name)
        {
            g.at = name.span.clone();
            let checks = g.checks(*claim, &mut assertions);
            assertions.asserts.push(Assert {
                name: names.label(symbol),
                span: name.span.clone(),
                checks,
            });
        }
    }

    let mut checkpoint_changes = Vec::new();
    for item in loaded.items() {
        if let ItemKind::Checkpoint(name, statements) = &item.kind
            && let Some(symbol) = names.declared(name)
        {
            g.at = name.span.clone();
            let label = names.label(symbol);
            if label == "start" {
                g.errors.push(duplicate("checkpoint", name));
            }

            let changes = g.statements(statements, &Bindings::default(), false);
            checkpoint_changes.push((label, changes));
        }
    }

    // Whatever is missing because of it would only show up as more errors.
    if let Some(error) = g.too_large {
        return Err(vec![error]);
    }

    if !g.errors.is_empty() {
        return Err(g.errors);
    }

    let Some(Some(start)) = start else {
        return Ok(None);
    };

    let mut state: State = vec![start as i64];
    state.extend(g.variables.iter().map(|v| v.initial));
    let enums = g
        .enumerations
        .iter()
        .map(|e| {
            e.constants
                .iter()
                .map(|&c| g.constants[c].name.clone())
                .collect()
        })
        .collect();
    let mut model = Model {
        enums,
        variables: g.variables,
        stages: g.stages,
        schemas,
        rules,
        endings,
        asserts: assertions.asserts,
        invariably: assertions.invariably,
        possibly: assertions.possibly,
        claims: g.claims.items,
        nested: g.nested.items,
        picks: g.picks,
        checkpoints: vec![Checkpoint {
            name: "start".to_string(),
            state: state.clone(),
            printed: Vec::new(),
        }],
    };

    // A checkpoint starts from the `start` state and applies its effects once.
    let mut errors = Vec::new();
    for (name, changes) in checkpoint_changes {
        let mut next = state.clone();
        match model.apply_into(&changes, &mut next, &mut |_, _, _| Ok(())) {
            Ok(()) => model.checkpoints.push(Checkpoint {
                name,
                state: next,
                printed: model.printed(&changes, &state),
            }),
            Err(fault) => errors.push(fault.diagnostic(Some(&model))),
        }
    }

    if !errors.is_empty() {
        return Err(errors);
    }

    Ok(Some(model))
}
