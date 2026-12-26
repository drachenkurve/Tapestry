use super::*;

// Where only a masked way leads out, only the counter of that way comes back, not the one of a rule that never loops.
#[test]
fn an_undecided_end_brings_back_only_the_counters_in_its_way() {
    let (_, summary) = run(
        "int[0, 2000] 걸음 = 0;\nstart 길;\nstage 길 {\n    rule 걷기 when(걸음 < 2000) { 걸음 += 1; }\n    rule 뛰기 limit(3) when(걸음 < 1000) { 걸음 += 1; }\n    rule 나가기 limit(1) when(걸음 == 2000) { stage = 밖; }\n    rule 서성이기 when(걸음 == 2000) { }\n}\nstage 밖 { }\nending 끝 when(stage == 밖);",
    );
    assert_eq!(summary.unwrap().states, 2002);
}

#[test]
fn a_repeated_or_late_limit_is_named() {
    let story = |head: &str| {
        messages(&format!(
            "bool 떠남 = false; start 메가톤; stage 메가톤 {{ rule 이별 {head} {{ 떠남 = true; }} }} ending 끝 when(떠남);"
        ))
    };
    assert_eq!(story("limit(1) limit(2)"), ["`limit` is given twice"]);
    assert_eq!(
        story("when(!떠남) limit(1)"),
        ["`limit` stands before `total` and `when`"]
    );
    assert_eq!(
        story("total(1) limit(1)"),
        ["`limit` stands before `total` and `when`"]
    );
}

#[test]
fn end_states_ignore_rule_counters() {
    let source = "
        bool 떠남 = false;
        start 메가톤;
        stage 메가톤 {
            rule 정문 limit(1) when(!떠남) { 떠남 = true; }
            rule 하수구 limit(1) when(!떠남) { 떠남 = true; }
        }

        ending 떠났다 when(떠남);
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let summary = summary.unwrap();
    assert_eq!(summary.states, 3);
    assert_eq!(summary.end_states, vec![1]);
}

#[test]
fn costly_rule_counters_get_a_hint() {
    let source = "
        enum 상점 { a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q }
        start 메가톤;
        stage 메가톤 {
            rule 거래[상점 x] limit(1) { }
        }

        ending 끝;
    ";
    let (diagnostics, summary) = run(source);
    assert_eq!(summary.unwrap().states, 1 << 17);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0].level, Level::Hint);
    assert!(
        diagnostics[0]
            .message
            .starts_with("rule counters multiply the states by 131072.0x"),
        "{}",
        diagnostics[0].message
    );
}

// A story of `water * caps` declared states, with or without a counter that splits each in two.
fn counted_story(water: usize, caps: usize, limited: bool) -> String {
    let trade = if limited {
        "rule 거래 limit(1) { }"
    } else {
        ""
    };
    format!(
        "int[1, {water}] 물 = 1; int[1, {caps}] 캡 = 1; start 메가톤; stage 메가톤 {{ {trade} rule 뜨기 when(물 < {water}) {{ 물 += 1; }} rule 줍기 when(캡 < {caps}) {{ 캡 += 1; }} }} ending 끝;"
    )
}

// What counts is how many states the counters add, not how many times they multiply them.
#[test]
fn counters_get_a_hint_for_the_states_they_add() {
    let messages = |source: &str| {
        let (diagnostics, _) =
            check::check(&model(source).1.unwrap(), 4, search::STATE_LIMIT, false);
        diagnostics
            .into_iter()
            .map(|d| d.message)
            .collect::<Vec<_>>()
    };
    assert_eq!(messages(&counted_story(27, 37, true)), Vec::<String>::new());
    assert_eq!(
        messages(&counted_story(25, 40, true)),
        ["rule counters multiply the states by 2.0x (1000 declared states, 2000 in all)"]
    );
    assert_eq!(
        messages(&counted_story(50, 40, false)),
        Vec::<String>::new()
    );
}

// The total gives away each counter from the others, so no rule splits anything alone.
#[test]
fn counters_that_only_split_together_get_a_hint_too() {
    let stages = 10;
    let rules = |i: usize| {
        format!(
            "rule 일{i} limit(1) when(합계 < 3) {{ 합계 += 1; }} rule 걷기{i} {{ stage = s{}; }} rule 떠나기{i} when(합계 == 3) {{ stage = 밖; }}",
            (i + 1) % stages
        )
    };
    let source = (0..stages).fold(
        "int[0, 3] 합계 = 0; start s0; stage 밖 { } ending 끝 when(stage == 밖);".to_string(),
        |all, i| all + &format!(" stage s{i} {{ {} }}", rules(i)),
    );
    let model = model(&source).1.unwrap();
    let hints: Vec<_> = [1, 4]
        .iter()
        .map(|&threads| check::check(&model, threads, search::STATE_LIMIT, false).0)
        .collect();
    assert_eq!(hints[0].len(), 1, "{:?}", hints[0]);
    assert!(
        hints[0][0].message.contains("(41 declared states, "),
        "{}",
        hints[0][0].message
    );
    assert!(
        hints[0][0].notes[0].ends_with("alone: x1.0"),
        "{:?}",
        hints[0][0].notes
    );
    assert_eq!(hints[0][0].notes, hints[1][0].notes);
}

// Counters that come from `optional` and not from a `limit` are named for what they are.
#[test]
fn a_hint_names_what_adds_the_counters() {
    let rules: String = (0..11)
        .map(|i| format!(" optional rule 제안{i} {{ }}"))
        .collect();
    let (diagnostics, _) = run(&format!(
        "start 메가톤; stage 메가톤 {{{rules} }} ending 끝;"
    ));
    let hint = diagnostics
        .iter()
        .find(|d| d.message.starts_with("rule counters multiply"))
        .expect("no hint");
    assert_eq!(hint.label, "its `optional` splits the states the most");
    assert!(hint.notes.iter().any(|note| note == "6 more rules with counters are left out: by an estimate, each splits the states less"), "{:?}", hint.notes);
    assert!(
        hint.notes.last().unwrap().ends_with("drop its `optional`"),
        "{:?}",
        hint.notes
    );
}

#[test]
fn abstraction_drops_counters_that_change_nothing() {
    let source = "
        enum 상점 { a, b, c, d, e }
        int[0, 3] 시간 = 0;
        start 낮;
        stage 낮 {
            rule 고물 when(시간 < 3) { 시간 += 1; }
            rule 거래[상점 x] limit(1) when(시간 < 3) { 시간 += 1; }
            fallback rule 저녁 { stage = 밤; }
        }

        stage 밤 { }
        ending 끝;
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().states, 5);
    assert!(check::check_unmasked(&model(source).1.unwrap()).1.states > 5);
}

#[test]
fn abstraction_keeps_a_limit_that_bounds_a_value() {
    let source = "
        int[0, 10] 캡 = 0;
        start 메가톤;
        stage 메가톤 {
            rule 약탈 limit(3) { 캡 += 1; }
            rule 떠나기 { stage = 끝; }
        }

        stage 끝 { }
        ending 부자 when(캡 == 3);
        fallback ending 그_외;
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let summary = summary.unwrap();
    assert_eq!(summary.reached, vec!["부자", "그_외"]);
    assert_eq!(
        summary.states,
        check::check_unmasked(&model(source).1.unwrap()).1.states
    );
}

// Run with `cargo test --release -- --ignored` after changing the abstraction; `TAPESTRY_SEED` picks other stories.
#[test]
#[ignore]
fn abstraction_matches_the_plain_search_on_random_stories() {
    let mut seed: u64 = std::env::var("TAPESTRY_SEED")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(0x9E37_79B9_7F4A_7C15);
    let mut random = |n: u64| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed % n
    };

    let (mut checked, mut smaller) = (0, 0);
    for case in 0..3000 {
        let source = random_story(&mut random);
        let Ok(model) = model(&source).1 else {
            continue;
        };

        let (diagnostics, summary) = check::check(&model, 4, search::STATE_LIMIT, false);
        let (plain, plain_summary) = check::check_unmasked(&model);
        // The state count hint differs by design: the abstraction searches fewer states.
        let headline = |list: &[Diagnostic]| {
            list.iter()
                .filter(|d| !d.message.starts_with("rule counters multiply"))
                .map(|d| (d.level, d.message.clone()))
                .collect::<Vec<_>>()
        };
        assert_eq!(
            headline(&diagnostics),
            headline(&plain),
            "case {case}:\n{source}"
        );
        assert_eq!(
            (&summary.reached, &summary.prints),
            (&plain_summary.reached, &plain_summary.prints),
            "case {case}:\n{source}"
        );
        assert_eq!(
            summary.end_states, plain_summary.end_states,
            "case {case}:\n{source}"
        );
        checked += 1;
        smaller += usize::from(summary.states < plain_summary.states);
    }

    println!("{checked} stories checked, {smaller} searched fewer states");
    assert!(checked > 1000, "only {checked} stories were valid");
    assert!(
        smaller > 50,
        "the abstraction helped in only {smaller} stories"
    );
}

// Each stage needs its own counter back.
#[test]
fn many_needed_counters_come_back_in_few_searches() {
    let stages = 300;
    let source = (0..stages).fold("start s0;".to_string(), |all, i| {
        all + &format!(
            " stage s{i} {{ rule 전진 limit(1) {{ stage = s{}; }} }}",
            i + 1
        )
    });
    assert_eq!(
        messages(&format!(
            "{source} stage s{stages} {{ }} ending 끝 when(stage == s{stages});"
        )),
        Vec::<String>::new()
    );
}

// More rules than a hint names: the estimate still has to find the ones that split the states the most.
#[test]
fn the_costliest_of_many_counters_are_found() {
    let offers: String = (0..18)
        .map(|i| format!(" optional rule 제안{i} when(단계 == {i}) {{ 단계 += 1; }}"))
        .collect();
    let source = format!("int[0, 18] 단계 = 0; int[0, 15] 물 = 0; start 메가톤; stage 메가톤 {{
        optional rule 큰_제안[상점 x] {{ }} rule 마시기 {{ 물 = 0; }} rule 뜨기 when(물 < 15) {{ 물 += 1; }} {offers}
        }} enum 상점 {{ {} }} ending 끝 when(물 == 0);", (0..5).map(|i| format!("상점{i}")).collect::<Vec<_>>().join(", "));
    let (_, result) = model(&source);
    let (diagnostics, _) = check::check(&result.unwrap(), 4, search::STATE_LIMIT, false);
    let hint = diagnostics
        .iter()
        .find(|d| d.message.starts_with("rule counters multiply"))
        .unwrap();
    assert!(
        hint.notes[0].starts_with("`메가톤.큰_제안` alone: x32.0"),
        "{:?}",
        hint.notes
    );
}
