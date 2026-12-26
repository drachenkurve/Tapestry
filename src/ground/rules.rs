use super::*;

impl<'a> Grounder<'a> {
    pub(super) fn declare_schemas(&mut self, loaded: &'a Loaded) -> Vec<Schema> {
        let mut schemas = Vec::new();
        for item in loaded.items() {
            let ItemKind::Stage(stage_name, rules) = &item.kind else {
                continue;
            };

            // A second stage with the same name was already reported.
            let Some(&stage) = self
                .names
                .declared(stage_name)
                .and_then(|symbol| self.stage_index.get(&symbol))
            else {
                continue;
            };

            let stage_label = self.stages[stage].name.clone();
            for written in rules {
                self.at = written.name.span.clone();
                let Some(symbol) = self.names.declared(&written.name) else {
                    continue;
                };

                let limit = self.limit(written.limit, "limit");
                let total = self.limit(written.total, "total").map(|total| {
                    self.hidden(
                        format!("total({stage_label}.{})", written.name.text),
                        i64::from(total),
                        &written.name.span,
                    )
                });
                let types = self.enum_types(&written.parameters).unwrap_or_default();
                let (mut counters, mut decided) = (HashMap::new(), HashMap::new());
                for arguments in self.combinations(&types) {
                    let instance = format!(
                        "{stage_label}.{}",
                        self.instance_name(&written.name.text, &arguments, "[]")
                    );
                    if let Some(limit) = limit {
                        counters.insert(
                            arguments.clone(),
                            self.hidden(
                                format!("limit({instance})"),
                                i64::from(limit),
                                &written.name.span,
                            ),
                        );
                    }

                    if written.optional {
                        decided.insert(
                            arguments.clone(),
                            self.hidden(format!("decided({instance})"), 1, &written.name.span),
                        );
                    }
                }

                schemas.push(Schema {
                    name: format!("{stage_label}.{}", written.name.text),
                    span: written.name.span.clone(),
                });
                self.schema_index.insert(symbol, self.schemas.len());
                self.schemas.push(SchemaEntry {
                    stage,
                    written,
                    types,
                    counters,
                    decided,
                    total,
                    instances: HashMap::new(),
                });
            }
        }

        schemas
    }

    pub(super) fn ground_rules(&mut self) -> Vec<Rule> {
        let mut rules = Vec::new();
        for schema in 0..self.schemas.len() {
            let (stage, written, types) = (
                self.schemas[schema].stage,
                self.schemas[schema].written,
                self.schemas[schema].types.clone(),
            );
            // A parameter with an unknown type was reported.
            if types.len() != written.parameters.len() {
                continue;
            }

            self.at = written.name.span.clone();
            for arguments in self.combinations(&types) {
                let bindings = Bindings::constants(&written.parameters, &arguments);
                let mut condition = written.condition.map_or_else(
                    || Code::new(vec![Op::Constant(true)]),
                    |c| self.condition(c, &bindings),
                );
                let mut changes = self.statements(&written.statements, &bindings, false);
                let mut limit = None;
                if let Some(&counter) = self.schemas[schema].counters.get(&arguments) {
                    limit = Some((counter, self.variables[counter].max));
                    changes.push(Change::Update {
                        variable: counter,
                        arithmetic: Arithmetic::Add,
                        amount: Code::new(vec![Op::AddConstant(1)]),
                        span: written.name.span.clone(),
                    });
                }

                // The shared counter is read by every instance, so it is a condition of each, not a `limit` of its own.
                if let Some(total) = self.schemas[schema].total {
                    let most = self.variables[total].max;
                    put_first(
                        &mut condition,
                        [Op::TestVariable(total as u32, Operator::Less, most)],
                    );
                    changes.push(Change::Update {
                        variable: total,
                        arithmetic: Arithmetic::Add,
                        amount: Code::new(vec![Op::AddConstant(1)]),
                        span: written.name.span.clone(),
                    });
                }

                let name = self.instance_name(&written.name.text, &arguments, "[]");
                if let Some(&decided) = self.schemas[schema].decided.get(&arguments) {
                    let decide = Change::Set {
                        variable: decided,
                        value: Code::new(vec![Op::AddConstant(1)]),
                        span: written.name.span.clone(),
                    };
                    // The test comes first, so that a decided one never fails in its condition.
                    put_first(
                        &mut condition,
                        [Op::TestVariable(decided as u32, Operator::Equal, 0)],
                    );
                    changes.push(decide.clone());

                    // Declining has the same condition and only marks the rule as decided.
                    let declined = Rule {
                        name: format!("{name}, declined"),
                        schema,
                        stage,
                        condition: condition.clone(),
                        limit: None,
                        changes: vec![decide],
                        declines: true,
                    };
                    let list = if written.fallback {
                        &mut self.stages[stage].fallback
                    } else {
                        &mut self.stages[stage].rules
                    };
                    list.push(rules.len());
                    rules.push(declined);
                }

                let index = rules.len();
                if written.fallback {
                    self.stages[stage].fallback.push(index);
                } else {
                    self.stages[stage].rules.push(index);
                }

                self.schemas[schema].instances.insert(arguments, index);
                rules.push(Rule {
                    name,
                    schema,
                    stage,
                    condition,
                    limit,
                    changes,
                    declines: false,
                });
            }
        }

        rules
    }

    // The endings of every loaded file, and the place of each by its symbol.
    pub(super) fn endings(&mut self, loaded: &'a Loaded) -> Vec<Ending> {
        let items: Vec<(usize, &'a Item)> = loaded
            .items()
            .filter_map(|item| {
                if let ItemKind::Ending(name, ..) = &item.kind {
                    self.names.declared(name).map(|symbol| (symbol, item))
                } else {
                    None
                }
            })
            .collect();
        let fallbacks: Vec<&Name> = items
            .iter()
            .filter_map(|(_, item)| {
                if let ItemKind::Ending(name, .., true) = &item.kind {
                    Some(name)
                } else {
                    None
                }
            })
            .collect();
        for name in fallbacks.iter().skip(1) {
            let error = Diagnostic::error(
                "a story has one fallback ending",
                name.span.clone(),
                "another one",
            );
            self.errors.push(error.note(format!(
                "`{}` is the fallback ending already",
                fallbacks[0].text
            )));
        }

        let mut out = Vec::new();
        for (symbol, item) in items {
            if let Some(ending) = self.ending(symbol, item) {
                self.ending_index.insert(symbol, out.len());
                out.push(ending);
            }
        }

        out
    }

    pub(super) fn ending(&mut self, symbol: usize, item: &'a Item) -> Option<Ending> {
        let ItemKind::Ending(name, expression, block, fallback) = &item.kind else {
            return None;
        };

        self.at = name.span.clone();
        let (tree, nothing) = (self.tree, Bindings::default());
        let condition = expression.map_or_else(
            || Code::new(vec![Op::Constant(true)]),
            |e| self.condition(e, &nothing),
        );
        let parts = match expression.map(|e| &tree.expressions[e].kind) {
            Some(ExpressionKind::And(parts)) => parts
                .iter()
                .map(|&part| {
                    (
                        tree.expressions[part].span.clone(),
                        self.condition(part, &nothing),
                    )
                })
                .collect(),
            _ => Vec::new(),
        };
        let report = self.statements(block, &nothing, true);
        Some(Ending {
            name: self.names.label(symbol),
            span: name.span.clone(),
            condition,
            parts,
            fallback: *fallback,
            report,
        })
    }
}
