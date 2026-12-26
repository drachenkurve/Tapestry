use super::*;

// Random steps that a grounded expression could have: skips only lead forward, inside the number they are in.
fn random_steps(random: &mut run::Random, depth: usize, steps: &mut Vec<model::Op>) {
    use model::Op;
    use syntax::Operator;

    let (mut skips, mut places) = (Vec::new(), Vec::new());
    for _ in 0..random.below(9) {
        places.push(steps.len());
        let (variable, n) = (random.below(3) as u32, random.below(3) as i64);
        match random.below(12) {
            0 | 1 => steps.push(Op::Constant(n > 0)),
            2 => steps.push(Op::Flip),
            3 | 4 => steps.push(Op::TestVariable(variable, Operator::Less, n)),
            5 => steps.push(Op::Stage(variable, n > 0)),
            6 => steps.extend([
                Op::Add(n, variable),
                Op::AddConstant(1),
                Op::Test(Operator::Greater, n),
            ]),
            7 if depth > 0 => {
                steps.push(Op::Save);
                random_steps(random, depth - 1, steps);
                steps.push(if n > 0 { Op::Count(n) } else { Op::Join(2) });
            }
            _ => {
                skips.push(steps.len());
                steps.push(Op::SkipIf(n > 0, 0));
            }
        }
    }

    places.push(steps.len());
    for skip in skips {
        let later: Vec<usize> = places
            .iter()
            .copied()
            .filter(|&place| place > skip)
            .collect();
        if let Op::SkipIf(_, to) = &mut steps[skip] {
            *to = later[random.below(later.len() as u64) as usize] as u32;
        }
    }
}

#[test]
fn simplified_steps_end_the_same() {
    let mut random = run::Random::new(7);
    let mut shorter = 0;
    for _ in 0..20_000 {
        let mut steps = Vec::new();
        random_steps(&mut random, 2, &mut steps);
        let simple = slim::simplified(steps.clone());
        assert!(simple.len() <= steps.len());
        shorter += usize::from(simple.len() < steps.len());
        let known = slim::answers(&steps)[steps.len()];
        for state in (0..27).map(|i| [i % 2, i % 3, i / 3 % 3, i / 9]) {
            let end = model::run::<i64>(
                &steps,
                model::Links {
                    calls: &[],
                    tables: &[],
                },
                0,
                &state,
            )
            .ok()
            .unwrap();
            assert_eq!(
                end,
                model::run::<i64>(
                    &simple,
                    model::Links {
                        calls: &[],
                        tables: &[]
                    },
                    0,
                    &state
                )
                .ok()
                .unwrap(),
                "{steps:?} became {simple:?} in {state:?}"
            );
            assert!(
                known.unwrap().is_none_or(|on| on == end.1),
                "{steps:?} is not always {known:?}"
            );
        }
    }

    assert!(shorter > 10_000);
}

#[test]
fn what_is_settled_is_left_out_of_the_search_only() {
    let source = "enum 상점 { 고물상, 술집, 병원 }
        bool 폐업[상점] = false; bool 다리_끊김 = false; bool 소문 = false; int[0, 5] 캡 = 0; int[0, 9] 물값 = 3;
        bool 단골임(상점 x) { return x == 술집; }
        start 메가톤;
        stage 메가톤 {
            rule 끊기 when(1 == 2) { 다리_끊김 = true; }
            rule 닫기[상점 x] when(다리_끊김) { 폐업[x] = true; }
            rule 거래[상점 x] when(캡 < 5 && !폐업[x]) { 캡 += 1; if (단골임(x) && 다리_끊김) { 캡 = 0; } else { 소문 = true; } }
            fallback rule 떠나기 { stage = 끝; }
        }
        stage 끝 { }
        ending 부자 when(캡 == 5);
        assert 헛소문 invariably(물값 == 3 || !소문);
        assert 가난 invariably(캡 < 4);";
    let model = model(source).1.unwrap();
    let slimmed = slim::slim(&model);
    let names: Vec<&str> = slimmed
        .variables
        .iter()
        .map(|variable| variable.name.as_str())
        .collect();
    assert_eq!(names, ["소문", "캡"]);
    // Only the three trades are left, and they do the same.
    assert_eq!(slimmed.stages[0].rules.len(), 3);
    assert!(
        slimmed.stages[0]
            .rules
            .windows(2)
            .all(|two| slimmed.rules[two[0]].changes == slimmed.rules[two[1]].changes)
    );

    let (diagnostics, _) = run(source);
    let messages: Vec<&str> = diagnostics.iter().map(|d| d.message.as_str()).collect();
    assert_eq!(
        messages,
        [
            "assert `가난` failed",
            "rule `메가톤.끊기` never fires",
            "rule `메가톤.닫기` never fires"
        ]
    );
    assert_eq!(
        diagnostics[0].notes.last().unwrap(),
        "state: stage `메가톤`, 소문 = true, 캡 = 4 (the rest as at the start)"
    );
}

// A variable a rule always sets before it reads it needs no value kept between states.
#[test]
fn a_variable_set_before_it_is_read_is_not_kept() {
    let (_, summary) = run(
        "int[0, 9] 캡 = 0;\nint[0, 9] 잔돈 = 0;\nstart 메가톤;\nstage 메가톤 {\n    rule 벌기 when(캡 < 9) { 잔돈 = 캡; 캡 = 잔돈 + 1; }\n    rule 세기 when(캡 < 9) { 잔돈 = 9 - 캡; }\n}\nending 끝 when(캡 == 9);",
    );
    assert_eq!(summary.unwrap().states, 10);
}

// How many states each story needs, where something used to keep values that mean nothing more.
#[test]
fn states_keep_only_what_can_still_matter() {
    let states = |source: &str| run(source).1.unwrap().states;
    // An assert reads the caps only in the town.
    assert_eq!(
        states(
            "int[0, 9] 캡 = 0;\nbool 쉼 = false;\nstart 메가톤;\nstage 메가톤 {\n    rule 벌기 when(캡 < 9) { 캡 += 1; }\n    rule 떠나기 { stage = 길; }\n}\nstage 길 {\n    rule 쉬기 when(!쉼) { 쉼 = true; }\n}\nending 끝 when(쉼);\nassert 가득 invariably(stage != 메가톤 || 캡 <= 9);"
        ),
        12
    );
    // The way to the vault sets the flag again before anything reads it.
    assert_eq!(
        states(
            "bool 소문 = false;\nstart 가;\nstage 가 {\n    rule 듣기 { 소문 = true; stage = 나; }\n    rule 지나기 { 소문 = false; stage = 나; }\n}\nstage 나 {\n    rule 잊기 { 소문 = false; stage = 다; }\n}\nstage 다 {\n    rule 끝내기 when(!소문) { stage = 라; }\n}\nstage 라 { }\nending 끝;"
        ),
        4
    );
    // A rule that only passes through a stage on its way does not stop there.
    assert_eq!(
        states(
            "bool 소문 = false;\nstart 가;\nstage 가 {\n    rule 듣기 { 소문 = true; }\n    rule 떠나기 {\n        stage = 나;\n        stage = 다;\n    }\n}\nstage 나 {\n    rule 확인 when(소문) { stage = 다; }\n}\nstage 다 { }\nending 끝;"
        ),
        2
    );
    // Nothing leads to the vault, so its rule never opens the door.
    assert_eq!(
        states(
            "bool 문 = false;\nbool 소문 = false;\nstart 방;\nstage 방 {\n    rule 듣기 { 소문 = true; }\n    rule 못감 when(문 && 소문) { stage = 밖; }\n    rule 나가기 { stage = 밖; }\n}\nstage 볼트 {\n    rule 열기 { 문 = true; }\n}\nstage 밖 { }\nending 끝;"
        ),
        2
    );
    // Only the rule a real state could not take gets its counter back, not every limited rule there.
    assert_eq!(
        states(
            "enum 물건 { 가, 나, 다 }\nint[0, 2] 걸음 = 0;\nstart 방;\nstage 방 {\n    rule 걷기 limit(1) when(걸음 < 2) { 걸음 += 1; }\n    rule 뒤지기[물건 x] limit(1) { }\n    rule 나가기 { stage = 밖; }\n}\nstage 밖 { }\nending 끝;"
        ),
        3
    );
}

#[test]
fn what_nothing_reads_any_more_is_forgotten() {
    let source = |last: &str| {
        format!(
            "
        int[0, 9] 캡 = 0;
        bool 들름 = false;
        start 메가톤;
        stage 메가톤 {{
            rule 약탈 when(캡 < 9) {{ 캡 += 1; }}
            rule 떠나기 {{ stage = 황무지; }}
        }}

        stage 황무지 {{ rule 쉬기 when(!들름) {{ 들름 = true; }} }}
        ending 끝 when(들름);
        {last}
    "
        )
    };

    // Only in 메가톤 do the caps matter: 10 states there, and 2 after it instead of 20.
    let (diagnostics, summary) = run(&source(""));
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let summary = summary.unwrap();
    assert_eq!((summary.states, summary.end_states), (12, vec![1]));

    // An assert can look at any state, so it keeps what it reads, and the count of end states stays the same.
    let summary = run(&source("assert 부자가_아님 invariably(캡 <= 9);"))
        .1
        .unwrap();
    assert_eq!((summary.states, summary.end_states), (30, vec![1]));

    // A report shows the values the play really has.
    let (diagnostics, _) = run(&source("assert 안_들름 invariably(!들름);"));
    let source = source("assert 안_들름 invariably(!들름);")
        .replace("rule 떠나기 {", "rule 떠나기 when(캡 >= 2) {");
    let state = |list: &[Diagnostic]| {
        list.iter()
            .flat_map(|d| d.notes.clone())
            .find(|n| n.starts_with("state:"))
            .unwrap()
    };
    assert!(!state(&diagnostics).contains("캡"));
    assert!(
        state(&run(&source).0).contains("캡 = 2"),
        "{}",
        state(&run(&source).0)
    );
}

#[test]
fn stored_states_come_back_unchanged() {
    // Odd widths, so values cross from one word into the next, a constant that needs no bits, and the widest range.
    let (low, high) = (i64::from(i32::MIN), i64::from(i32::MAX));
    let ranges = [
        (0, 3),
        (-10, 20),
        (7, 7),
        (-300, 300),
        (low, high),
        (0, 100_000),
        (0, 1),
    ];
    // Any number of shards finds every state in its own table.
    for shards in [1, 2, 64, 1024] {
        let mut states = store::States::with_ranges(ranges.into_iter()).sharded(shards);
        let state = |i: i64| {
            vec![
                i % 4,
                i % 31 - 10,
                7,
                i % 601 - 300,
                if i % 2 == 0 { low + i } else { high - i },
                i * 20,
                i % 2,
            ]
        };

        let mut packed = Vec::new();
        // Enough states to grow the table several times.
        for i in 0..5000 {
            states.pack(&state(i), &mut packed);
            assert_eq!(states.find(store::hash(&packed), &packed), None);
            states.add(&packed);
        }

        assert_eq!(states.len(), 5000);
        for i in 0..5000 {
            assert_eq!(states.get(i as usize), state(i));
            states.pack(&state(i), &mut packed);
            states.add(&packed);
            assert_eq!(states.find(store::hash(&packed), &packed), Some(i as usize));
        }
    }
}

#[test]
fn a_value_of_no_bits_fits_after_a_full_word() {
    let mut states = store::States::with_ranges((0..32).map(|_| (0, 1)).chain([(7, 7)]));
    let state: Vec<i64> = (0..32).map(|i| i % 2).chain([7]).collect();
    let mut packed = Vec::new();
    states.pack(&state, &mut packed);
    states.add(&packed);
    assert_eq!(states.get(0), state);
}

#[test]
fn what_a_later_stage_reads_is_kept_around_loops_too() {
    let source = "bool 열쇠 = false; start 메가톤;
        stage 메가톤 { rule 줍기 when(!열쇠) { 열쇠 = true; } rule 나가기 { stage = 황무지; } }
        stage 황무지 { rule 돌아가기 { stage = 메가톤; } rule 들어가기 { stage = 볼트; } }
        stage 볼트 { rule 열기 when(열쇠) { stage = 안; } fallback rule 포기 { stage = 황무지; } }
        stage 안 { }
        ending 끝 when(stage == 안);";
    assert_eq!(messages(source), Vec::<String>::new());
}

// What the fifth review found: kept values, retries, threads, picked instances, endings, labels and refinement.
#[test]
fn kept_values_and_claims_hold_up() {
    // A value kept for an argument leaves the sum around the call alone, and one past 64 bits fails.
    assert_eq!(
        messages(
            "int 두_배(int x) { return x + x; } start 곳; stage 곳 {} ending 끝; assert 가 invariably(10 + 두_배(2 * 3) == 22);"
        ),
        Vec::<String>::new()
    );
    assert!(messages("int 크게() { int x = 2000000000 * 2000000000; x += x; x += x; return 0; } start 곳; stage 곳 {} ending 끝 when(크게() == 0);").contains(&"number does not fit in 64 bits".to_string()));

    // An argument worked out between rounds gives its places back, so the next round finds it.
    assert_eq!(
        messages(
            "enum T { 가, 나 } bool 됨[T] = true; T 열쇠() { T t = 가; return t; } bool 확인() { int n = 0; return 됨[열쇠()]; } start 곳; stage 곳 {} ending 끝 when(확인());"
        ),
        Vec::<String>::new()
    );

    // The faults of a nested condition are the same with any number of threads.
    let faults = "int[0, 1] n = 0; start 곳; stage 곳 { rule 가기 when(n == 0) { n = 1; } } ending 끝; assert 가 inevitably(1 / n > 0 && 1 / (1 - n) > 0);";
    let threaded = model(faults).1.unwrap();
    let found = |threads: usize| {
        check::check(&threaded, threads, search::STATE_LIMIT, false)
            .0
            .iter()
            .map(|d| (d.message.clone(), d.span.clone()))
            .collect::<Vec<_>>()
    };
    assert_eq!(found(1), found(4));

    // An instance picked by the state is the only one looked at.
    let picked = "enum T { 가, 나 } T 고름 = 가; int[0, 1] n = 1; start 곳; stage 곳 { rule 가기[T x] { if (x == 나) { n = 0; } stage = 끝_곳; } } stage 끝_곳 {} ending 끝; assert 가 possibly(fires(가기[고름], 1 / n > 0));";
    assert_eq!(messages(picked), Vec::<String>::new());
    assert!(
        messages(&picked.replace("T 고름 = 가;", "T 고름 = 나;"))
            .contains(&"division by zero".to_string())
    );

    // Every ending is worked out: a fault after two that match is found too.
    let endings = "int[0, 1] n = 0; start 곳; stage 곳 {} ending 가 when(true); ending 나 when(true); ending 다 when(1 / n > 0);";
    let found = messages(endings);
    assert!(
        found.contains(&"endings `가` and `나` both match".to_string())
            && found.contains(&"division by zero".to_string()),
        "{found:?}"
    );

    // Same names of one kind in modules of one name in other folders are told apart by their paths.
    let main = "import 동.상태;\nimport 서.상태;\nstart 곳;\nstage 곳 {}\nending 끝;\nassert 가 invariably(동.상태.x || 서.상태.x == 0);";
    let (_, loaded) = load_files(&[
        ("main.tap", main),
        (
            "동/상태.tap",
            "export bool x = false;\nassert 바뀜 invariably(!x);",
        ),
        (
            "서/상태.tap",
            "export int[0, 1] x = 0;\nassert 바뀜 invariably(x == 0);",
        ),
    ]);
    let names: Vec<String> = loaded
        .unwrap()
        .unwrap()
        .asserts
        .iter()
        .map(|assert| assert.name.clone())
        .collect();
    assert_eq!(names, ["동.상태.바뀜", "서.상태.바뀜", "가"]);
    assert!(
        crate::parse::is_reserved("print")
            && crate::parse::is_reserved("int")
            && crate::parse::is_reserved("stage")
            && !crate::parse::is_reserved("abs")
    );

    // A claim about one rule brings back only the counter of that rule.
    let rules: String = (0..30)
        .map(|i| format!("rule r{i} limit(1) {{ }} "))
        .collect();
    // With every counter the story has 2^30 states, so it is checked only the usual way.
    let counted = model(&format!("start 곳; stage 곳 {{ {rules}rule 떠나기 {{ stage = 끝_곳; }} }} stage 끝_곳 {{ }} ending 끝; assert 가 possibly(fires(r0));")).1.unwrap();
    let (diagnostics, summary) = check::check(&counted, 4, search::STATE_LIMIT, false);
    assert!(
        diagnostics.is_empty() && summary.states < 10,
        "{diagnostics:?} {}",
        summary.states
    );

    // Nested calls that pick a constant by the state work each argument out once.
    let nested = format!(
        "enum T {{ 가, 나, 다 }} T 고름 = 가; T 다음(T x) {{ if (x == 가) {{ return 나; }} return 다; }} bool 켜짐[T] = true; start 곳; stage 곳 {{ rule 가기 limit(1) {{ 고름 = 나; }} }} ending 끝 when(켜짐[{}고름{}]); fallback ending 그_외;",
        "다음(".repeat(40),
        ")".repeat(40)
    );
    assert_eq!(
        messages(&nested),
        [
            "ending `그_외` is unreachable",
            "every play from `start` that ends matches another ending"
        ]
    );
}

// Steps with kept values, positions, calls and nested sums, made from a list of the sums that are open, with skips that stay inside the sum they start in.
fn random_kept_steps(random: &mut run::Random, calls: bool) -> Vec<model::Op> {
    use model::Op;
    use syntax::Operator;

    let mut steps = Vec::new();
    // The skips and the places they can go to, for each sum that is open.
    let mut open: Vec<(Vec<usize>, Vec<usize>)> = vec![(Vec::new(), Vec::new())];
    let close = |steps: &mut Vec<Op>,
                 random: &mut run::Random,
                 (skips, mut places): (Vec<usize>, Vec<usize>)| {
        places.push(steps.len());
        for skip in skips {
            let later: Vec<usize> = places
                .iter()
                .copied()
                .filter(|&place| place > skip)
                .collect();
            if let Op::SkipIf(_, to) = &mut steps[skip] {
                *to = later[random.below(later.len() as u64) as usize] as u32;
            }
        }
    };
    for _ in 0..random.below(24) {
        let level = open.last_mut().unwrap();
        level.1.push(steps.len());
        let (variable, n) = (random.below(3) as u32, random.below(3) as i64);
        let value = if n > 0 {
            Op::AddConstant(n)
        } else {
            Op::Add(1, variable)
        };
        match random.below(19) {
            0 => steps.push(Op::Constant(n > 0)),
            1 => steps.push(Op::Flip),
            2 => steps.push(Op::TestVariable(variable, Operator::Less, n)),
            3 => steps.extend([
                Op::Add(n, variable),
                Op::AddConstant(1),
                Op::Test(Operator::Greater, n),
            ]),
            4 => steps.push(Op::AddConstant(n - 1)),
            5 => steps.push(Op::Add(1, variable)),
            6 => steps.extend([
                Op::Save,
                value,
                Op::Store(random.below(3) as u32),
                Op::Join(0),
            ]),
            7 => steps.push(Op::Load(n - 1, random.below(3) as u32)),
            8 => steps.extend([Op::Save, value, Op::Index(0, 3), Op::Join(1)]),
            9 if calls => steps.extend([
                Op::Save,
                value,
                Op::Store(3),
                Op::Join(0),
                Op::Save,
                Op::Call(random.below(4) as u32, 3, 1),
                if n > 0 { Op::Count(0) } else { Op::Join(1) },
            ]),
            10 => steps.push(Op::Test(Operator::Equal, n)),
            // Numbers at the edge of 64 bits, and a table read by a position.
            15 => steps.push(Op::AddConstant(if n > 0 { i64::MAX } else { i64::MIN + 1 })),
            16 => steps.extend([Op::Save, value, Op::Table(0), Op::Join(1)]),
            11 | 12 if open.len() < 3 => {
                steps.push(Op::Save);
                open.push((Vec::new(), Vec::new()));
            }
            13 | 14 if open.len() > 1 => {
                let level = open.pop().unwrap();
                close(&mut steps, random, level);
                steps.push(
                    [Op::Count(0), Op::Count(2), Op::Join(1), Op::Join(2)]
                        [random.below(4) as usize],
                );
            }
            _ => {
                open.last_mut().unwrap().0.push(steps.len());
                steps.push(Op::SkipIf(n > 0, 0));
            }
        }
    }

    while let Some(level) = open.pop() {
        let nested = !open.is_empty();
        close(&mut steps, random, level);
        if nested {
            steps.push(Op::Join(1));
        }
    }

    steps
}

#[test]
fn what_is_known_put_in_ends_the_same() {
    use model::{Code, Op};
    use std::sync::Arc;

    let pure = Arc::new(Code::new(vec![Op::Load(1, 0), Op::AddConstant(1)]));
    let reading = Arc::new(Code::new(vec![
        Op::Load(1, 0),
        Op::Add(1, 1),
        Op::Test(syntax::Operator::Greater, 1),
    ]));
    let reads = |code: &Arc<Code>| {
        code.steps.iter().any(|op| {
            matches!(
                op,
                Op::Add(..) | Op::TestVariable(..) | Op::Stage(..) | Op::Index(..) | Op::Claim(_)
            )
        })
    };
    let cost = |code: &Arc<Code>| code.steps.len();
    let fits = |_: &Arc<Code>| false;
    let functions = crate::propagate::Functions {
        reads: &reads,
        cost: &cost,
        fits: &fits,
    };
    let table: Arc<[i64]> = Arc::from([5, -3, 7]);
    let mut random = run::Random::new(11);
    let mut changed = 0;
    for _ in 0..100_000 {
        // Two more functions made at random, with skips, kept values and sums of their own, which read their value from place 0.
        let made: Vec<Arc<Code>> = (0..2)
            .map(|_| {
                let mut made = Code::new(random_kept_steps(&mut random, false));
                made.tables = vec![table.clone()];
                Arc::new(made)
            })
            .collect();
        let steps = random_kept_steps(&mut random, true);
        let mut code = Code::new(steps.clone());
        code.calls = vec![
            pure.clone(),
            reading.clone(),
            made[0].clone(),
            made[1].clone(),
        ];
        code.tables = vec![table.clone()];
        let (mut calls, mut tables) = (code.calls.clone(), code.tables.clone());
        let Some((known, _)) =
            crate::propagate::propagate(&code, &mut calls, &mut tables, &functions)
        else {
            continue;
        };

        changed += 1;
        for state in (0..27).map(|i| [0, i % 2, i % 3, i / 3 % 3, i / 9]) {
            // What fails fails for the same reason, though at another step of the steps.
            let before =
                model::run::<i128>(&steps, code.links(), 0, &state).map_err(|(reason, _)| reason);
            let after = model::run::<i128>(
                &known,
                model::Links {
                    calls: &calls,
                    tables: &tables,
                },
                0,
                &state,
            )
            .map_err(|(reason, _)| reason);
            assert_eq!(
                before, after,
                "{steps:?} became {known:?} in {state:?}, calling {:?} and {:?}",
                made[0].steps, made[1].steps
            );
        }
    }

    assert!(changed > 10_000, "{changed}");
}
