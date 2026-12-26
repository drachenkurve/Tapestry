use super::*;

#[test]
fn a_profile_names_rules_and_asserts_and_changes_nothing() {
    let source = "int[0, 3] caps = 0;\nstart town;\nstage town {\n    rule work limit(3) { caps += 1; }\n    fallback rule rest { stage = end; }\n}\nstage end { }\nending done when(stage == end);\nassert poor invariably(caps <= 3);";
    let model = model(source).1.unwrap();
    let (plain, plain_summary) = check::check(&model, 4, search::STATE_LIMIT, false);
    let (profiled, summary) = check::check(&model, 4, search::STATE_LIMIT, true);
    let messages = |list: &[Diagnostic]| list.iter().map(|d| d.message.clone()).collect::<Vec<_>>();
    assert_eq!(
        (messages(&plain), plain_summary.states),
        (messages(&profiled), summary.states)
    );
    assert!(plain_summary.profile.is_none());
    let profile = summary.profile.unwrap();
    for part in [
        &format!("{} states", summary.states),
        "rule `town.work`",
        "rule `town.rest`",
        "assert `poor`",
    ] {
        assert!(profile.contains(part), "{part} is not in\n{profile}");
    }

    let arguments = |words: &[&str]| {
        parse_arguments(
            &words
                .iter()
                .map(|word| word.to_string())
                .collect::<Vec<_>>(),
        )
    };
    let parsed = arguments(&["story.tap", "--profile", "--threads", "2"])
        .unwrap_or_else(|error| panic!("{error}"));
    assert!(parsed.profile && parsed.threads == 2);
}

#[test]
fn a_profile_of_a_search_cut_at_the_limit_reads_only_numbered_states() {
    let model = model("int[0, 1] 캡 = 0;\nstart 메가톤;\nstage 메가톤 {\n    rule 벌기 when(캡 == 0) { 캡 = 1; }\n}\nending 끝;").1.unwrap();
    let (_, summary) = check::check(&model, 1, 1, true);
    assert_eq!(summary.states, 1);
    assert!(summary.profile.is_some());
}

#[test]
fn every_place_a_rule_fails_at_is_reported() {
    let found = messages(
        "int[0, 2] 캡 = 0;\nint[0, 1] 빚 = 0;\nstart 메가톤;\nstage 메가톤 {\n    rule 벌기 when(캡 < 2) { 캡 += 1; }\n    rule 빌리기 {\n        if (캡 == 0) {\n            빚 = 2;\n        }\n\n        if (캡 == 1) {\n            빚 = 1 / (캡 - 1);\n        }\n    }\n}\nending 끝;",
    );
    assert!(
        has(&found, "`빚` goes out of range [0, 1]") && has(&found, "division by zero"),
        "{found:?}"
    );
}

#[test]
fn valid_story_has_no_diagnostics() {
    let source = "
        int[0, 2] 남은_도선 = 2;
        start 메가톤;
        stage 메가톤 {
            rule 도선_절단 when(남은_도선 > 0) { 남은_도선 -= 1; }
        }

        ending 폭탄_해체 when(남은_도선 == 0);
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, vec!["폭탄_해체"]);
}

// Holloway (2016), section 6.3: the stash quest cannot be finished if Three Dog dies before you ask him.
#[test]
fn three_dog_stash_dead_end_is_found() {
    let source = "
        bool 메모_획득 = false;
        bool 쓰리_독_사망 = false;
        bool 질문함 = false;
        bool 은닉처_발견 = false;
        start 황무지;
        stage 황무지 {
            rule 메모_줍기 when(!메모_획득) { 메모_획득 = true; }
            rule 쓰리_독_살해 when(!쓰리_독_사망) { 쓰리_독_사망 = true; }
            rule 쓰리_독에게_질문 when(메모_획득 && !쓰리_독_사망 && !질문함) { 질문함 = true; }
            rule 은닉처_찾기 when(질문함 && !은닉처_발견) { 은닉처_발견 = true; }
        }

        ending 은닉처_완료 when(은닉처_발견);
    ";
    let trace = dead_end_trace(source);
    assert!(trace.contains("황무지.쓰리_독_살해"), "{trace}");
}

// Holloway (2016), section 6.1: Tenpenny Tower and You Gotta Shoot 'em in the Head share Allistair Tenpenny.
#[test]
fn tenpenny_shared_character_dead_end_is_found() {
    let source = "
        bool 텐페니_사망 = false;
        bool 타워_완료 = false;
        bool 계약_완료 = false;
        start 수도_황무지;
        stage 수도_황무지 {
            rule 구울_입주_협상 when(!텐페니_사망 && !타워_완료) { 타워_완료 = true; }
            rule 텐페니_처형 when(!텐페니_사망 && !계약_완료) {
                텐페니_사망 = true;
                계약_완료 = true;
            }
        }

        ending 둘_다_완료 when(타워_완료 && 계약_완료);
    ";
    let trace = dead_end_trace(source);
    assert_eq!(
        trace,
        "trace: start `수도_황무지` -> 수도_황무지.텐페니_처형"
    );
}

#[test]
fn unreachable_ending_is_reported() {
    let source = "
        int[0, 5] 캡 = 0;
        start 메가톤;
        stage 메가톤 {
            rule 약탈 when(캡 < 2) { 캡 += 1; }
        }

        ending 부자 when(캡 >= 5);
        ending 평범 when(캡 < 5);
    ";
    assert!(has(&messages(source), "ending `부자` is unreachable"));
}

#[test]
fn never_firing_rule_is_a_warning() {
    let source = "
        int[0, 3] 캡 = 0;
        start 황무지;
        stage 황무지 {
            rule 불가능 when(캡 > 3) { 캡 = 0; }
        }

        ending 끝 when(캡 == 0);
    ";
    let (diagnostics, _) = run(source);
    assert!(diagnostics.iter().all(|d| !d.is_error()), "{diagnostics:?}");
    assert!(
        diagnostics
            .iter()
            .any(|d| d.message == "rule `황무지.불가능` never fires")
    );
}

#[test]
fn the_hint_for_a_variable_nobody_reads_is_valid() {
    let source = "bool 떠남 = false; start 메가톤; stage 메가톤 { rule 이별 limit(1) { 떠남 = true; } } ending 끝;";
    let (diagnostics, _) = run(source);
    let note = &diagnostics
        .iter()
        .find(|d| d.message == "`떠남` is never read")
        .expect("no warning")
        .notes[0];
    let example = note.split('`').nth(3).expect(note);
    assert!(
        messages(&format!("{source} {example};")).is_empty(),
        "{example}"
    );
}

// Whichever thread a visit panics on, the search ends with a panic and no thread is left waiting.
#[test]
fn a_panic_on_a_search_thread_ends_the_search() {
    struct Fails(usize);

    impl search::Visit for Fails {
        fn visit(&mut self, at: usize, _: &model::State, _: &search::Choices, _: bool, _: bool) {
            assert!(at != self.0, "as the test wants");
        }

        fn join(&mut self, _: Self) {}

        fn kept_bytes(&self) -> usize {
            0
        }
    }

    let source = "int[0, 9] 캡 = 0; int[0, 9] 물 = 0; int[0, 9] 약 = 0; start 메가톤; stage 메가톤 { rule 줍기 when(캡 < 9) { 캡 += 1; } rule 긷기 when(물 < 9) { 물 += 1; } rule 사기 when(약 < 9) { 약 += 1; } } ending 끝;";
    let model = model(source).1.unwrap();
    let (mask, forgotten) = (
        vec![false; model.variables.len()],
        vec![store::Bits::default(); model.stages.len()],
    );
    for at in [0, 1, 500, 999] {
        let search = search::Search {
            mask: &mask,
            forgotten: &forgotten,
            limit: search::STATE_LIMIT,
            threads: 4,
            profile: false,
            stop: &|_| false,
        };
        let found = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            search::explore(&model, &search, || Fails(at))
                .0
                .states
                .len()
        }));
        assert!(found.is_err(), "state {at}: {found:?}");
    }

    let search = search::Search {
        mask: &mask,
        forgotten: &forgotten,
        limit: search::STATE_LIMIT,
        threads: 4,
        profile: false,
        stop: &|_| false,
    };
    assert_eq!(
        search::explore(&model, &search, || Fails(usize::MAX))
            .0
            .states
            .len(),
        1000
    );
}

#[test]
fn stuck_on_range_is_not_an_endless_loop() {
    let source = "
        int[0, 3] 방사능 = 2;
        start 메가톤;
        stage 메가톤 {
            rule 노출 { 방사능 += 2; }
        }

        ending 끝 when(방사능 == 3);
    ";
    let found = messages(source);
    assert!(
        has(&found, "`방사능` goes out of range [0, 3]"),
        "{found:?}"
    );
    assert!(
        !found.iter().any(|m| m.starts_with("endless loop")),
        "{found:?}"
    );
}

#[test]
fn endless_loop_is_reported() {
    let source = "
        bool 방송_중 = false;
        start 갤럭시_뉴스;
        stage 갤럭시_뉴스 {
            rule 켜기 when(!방송_중) { 방송_중 = true; }
            rule 끄기 when(방송_중) { 방송_중 = false; }
        }

        ending 끝 when(방송_중);
    ";
    let (diagnostics, _) = run(source);
    let endless = diagnostics
        .iter()
        .find(|d| d.message.starts_with("endless loop"))
        .expect("endless loop not reported");
    assert!(
        endless.notes[0].starts_with("trace: start `갤럭시_뉴스`"),
        "{:?}",
        endless.notes
    );
}

#[test]
fn loop_with_an_exit_is_fine() {
    let source = "
        bool 방송_중 = false;
        bool 떠남 = false;
        start 갤럭시_뉴스;
        stage 갤럭시_뉴스 {
            rule 켜기 when(!방송_중 && !떠남) { 방송_중 = true; }
            rule 끄기 when(방송_중 && !떠남) { 방송_중 = false; }
            rule 떠나기 when(!떠남) { 떠남 = true; }
        }

        ending 끝 when(떠남);
    ";
    let (diagnostics, _) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn checkpoint_dead_end_names_the_checkpoint() {
    let source = "
        int[0, 9] 캡 = 0;
        start 메가톤;
        stage 메가톤 {
            rule 약탈 when(캡 < 3) { 캡 += 1; }
        }

        checkpoint 부자로_시작 { 캡 = 9; }
        ending 끝 when(캡 == 3);
    ";
    assert!(dead_end_trace(source).starts_with("trace: checkpoint `부자로_시작`"));
}

#[test]
fn unreachable_ending_parts_are_explained() {
    let source = "
        int[0, 9] 캡 = 0;
        bool 방사능 = false;
        start 메가톤;
        stage 메가톤 {
            rule 약탈 limit(2) { 캡 += 3; }
        }

        ending 부자 when(캡 >= 9 && !방사능);
        fallback ending 평범;
    ";
    let (diagnostics, _) = run(source);
    let information = diagnostics
        .iter()
        .find(|d| d.level == Level::Information)
        .expect("no explanation");
    assert_eq!(
        information.message,
        "this part never holds when a play from `start` ends"
    );
    let (map, _) = model(source);
    assert!(
        information
            .render(&map)
            .contains("ending 부자 when(캡 >= 9"),
        "{}",
        information.render(&map)
    );
}

#[test]
fn state_nobody_reads_is_a_warning() {
    let source = "
        enum 동료 { 도그미트, 파우크스 }
        bool 그림자_손 = false;
        bool 결정함 = false;
        int[0, 3] 호감[동료] = 0;
        start 볼트101;
        stage 볼트101 {
            rule 시작 when(!결정함) {
                결정함 = true;
                그림자_손 = true;
                foreach (동료 x) { 호감[x] += 1; }
            }
        }

        ending 끝 when(결정함);
    ";
    let found = messages(source);
    assert_eq!(
        found,
        vec!["`그림자_손` is never read", "`호감` is never read"]
    );

    // Reading a marker bool in an assert also checks that it can be set.
    let quiet = source.replace("ending 끝 when(결정함);", "ending 끝 when(결정함);\nassert 그림자를_본다 possibly(그림자_손) && possibly(호감[도그미트] == 1);");
    assert!(messages(&quiet).is_empty(), "{:?}", messages(&quiet));

    let (diagnostics, _) = run(source);
    assert!(
        diagnostics[1].notes[0].contains("possibly(호감[도그미트] != 0)"),
        "{:?}",
        diagnostics[1].notes
    );
}

#[test]
fn end_states_are_counted_per_ending() {
    let source = "
        int[0, 2] 캡 = 0;
        start 메가톤;
        stage 메가톤 {
            rule 약탈 when(캡 < 2) { 캡 += 1; }
            rule 떠나기 { stage = 끝; }
        }

        stage 끝 { }
        ending 부자 when(캡 == 2);
        fallback ending 그_외;
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let summary = summary.unwrap();
    assert_eq!(summary.reached, vec!["부자", "그_외"]);
    assert_eq!(summary.end_states, vec![1, 2]);
}

// A state with many choices keeps its next states in the order first met, so the trace is the same as with few.
#[test]
fn a_trace_does_not_change_with_how_many_choices_lead_the_same_way() {
    let trace = |stays: usize| {
        let rules: String = (0..stays)
            .map(|i| format!(" rule 머물기{i} {{ }}"))
            .collect();
        let source = format!(
            "start 거리; stage 거리 {{ rule 가게로 {{ stage = 가게; }} rule 집으로 {{ stage = 집; }} }} stage 가게 {{ rule 집에 {{ stage = 집; }}{rules} }} stage 집 {{ rule 쉬기 {{ }} }} stage 마지막 {{ }} ending 끝 when(stage == 마지막); assert 끝남 inevitably(ends);"
        );
        let (diagnostics, _) = run(&source);
        let broken = diagnostics
            .iter()
            .find(|d| d.message == "assert `끝남` failed")
            .expect("the assert holds");
        broken
            .notes
            .iter()
            .find(|note| note.starts_with("trace:"))
            .cloned()
            .expect("no trace")
    };
    assert_eq!(trace(40), trace(1));
}

#[test]
fn a_search_stops_at_its_limit() {
    let source = "int[0, 1000] 캡 = 0; start 메가톤; stage 메가톤 { rule 줍기 when(캡 < 1000) { 캡 += 1; } } ending 끝 when(캡 == 1000);";
    let (diagnostics, _) = check::check(&model(source).1.unwrap(), 4, 100, false);
    assert_eq!(
        diagnostics
            .iter()
            .map(|d| d.message.as_str())
            .collect::<Vec<_>>(),
        ["state space is larger than 100 states"]
    );
    // The limit itself still fits.
    assert_eq!(
        check::check(&model(source).1.unwrap(), 4, 1001, false)
            .0
            .len(),
        0
    );
    assert_eq!(
        check::check(&model(source).1.unwrap(), 4, 1000, false)
            .0
            .len(),
        1
    );
    let source =
        format!("{source} checkpoint 다른 {{ 캡 = 5; }}").replace("캡 += 1;", "캡 = 1000;");
    assert_eq!(
        check::check(&model(&source).1.unwrap(), 4, 3, false)
            .0
            .iter()
            .filter(|d| d.message.starts_with("state space"))
            .count(),
        0
    );
    assert_eq!(
        check::check(&model(&source).1.unwrap(), 4, 2, false).0[0].message,
        "state space is larger than 2 states"
    );
}

#[test]
fn a_long_trace_is_shown_whole() {
    let source = "int[0, 500] 걸음 = 0; start 황무지; stage 황무지 { rule 걷기 when(걸음 < 500) { 걸음 += 1; } }";
    let trace = dead_end_trace(source);
    assert_eq!(trace, "trace: start `황무지` -> 황무지.걷기 x500");
}

#[test]
fn what_can_fail_in_play_is_found_with_a_trace() {
    let source = |body: &str| {
        format!(
            "int[0, 3] 사람 = 2; int[0, 100] 몫 = 0; start 메가톤; stage 메가톤 {{ rule 떠나기 when(사람 > 0) {{ 사람 -= 1; }} {body} }} ending 끝 when(몫 >= 0);"
        )
    };
    let (diagnostics, _) = run(&source("rule 나누기 limit(1) { 몫 = 100 / 사람; }"));
    assert_eq!(
        diagnostics
            .iter()
            .map(|d| d.message.as_str())
            .collect::<Vec<_>>(),
        ["division by zero"]
    );
    assert_eq!(
        diagnostics[0].notes[0],
        "trace: start `메가톤` -> 메가톤.떠나기 x2 -> 메가톤.나누기"
    );

    // A condition fails as a statement does.
    assert_eq!(
        messages(&source(
            "rule 나누기 limit(1) when(100 / 사람 > 60) { 몫 = 1; }"
        )),
        ["division by zero"]
    );
    assert_eq!(
        messages(&source(
            "rule 나누기 limit(1) when(사람 != 0 && 100 / 사람 > 60) { 몫 = 1; }"
        )),
        Vec::<String>::new()
    );
    assert_eq!(
        messages(&source("rule 나누기 limit(1) { 몫 = 1; 몫 /= 사람; }")),
        ["division by zero"]
    );
    // A condition that fails at the end is not said to never hold there.
    assert_eq!(
        messages(&source("").replace("몫 >= 0", "몫 / 사람 >= 0")),
        ["division by zero"]
    );
    assert_eq!(
        messages(&(source("") + " assert 나눔 invariably(6 / 사람 > 1);")),
        ["division by zero"]
    );
}

#[test]
fn two_endings_that_match_together_are_an_error() {
    let source = "bool 고름 = false; start 메가톤; stage 메가톤 { optional rule 고르기 { 고름 = true; } } ending 예 when(고름); ending 아니오 when(!고름); fallback ending 그_밖;";
    let (diagnostics, _) = run(source);
    let found: Vec<&str> = diagnostics.iter().map(|d| d.message.as_str()).collect();
    assert_eq!(
        found,
        [
            "ending `그_밖` is unreachable",
            "every play from `start` that ends matches another ending"
        ]
    );
    let (diagnostics, _) =
        run(&source.replace("ending 아니오 when(!고름);", "ending 아니오 when(true);"));
    let overlap = diagnostics
        .iter()
        .find(|d| d.message == "endings `예` and `아니오` both match")
        .expect("no overlap");
    assert!(
        overlap.notes[0].starts_with("trace: start `메가톤` -> 메가톤.고르기"),
        "{:?}",
        overlap.notes
    );
    assert_eq!(
        messages(&source.replace(
            "fallback ending 그_밖;",
            "fallback ending 그_밖 when(true);"
        )),
        ["a fallback ending takes no condition"]
    );
    // Each pair is reported, also two that share their second ending.
    let three = "bool 고름 = false; start 메가톤; stage 메가톤 { optional rule 고르기 { 고름 = true; } } ending 예 when(고름); ending 늘 when(!고름); ending 또 when(true);";
    assert_eq!(
        messages(three),
        [
            "endings `예` and `또` both match",
            "endings `늘` and `또` both match"
        ]
    );
    assert_eq!(
        messages(&format!("{source} fallback ending 또;"))[0],
        "a story has one fallback ending"
    );
}

// Of the instances of a rule that fail the same way, the one met first gives the shortest trace.
#[test]
fn a_fault_shows_its_shortest_trace() {
    let source = "enum 동료 { 도그미트, 파우더 } 동료 곁 = 파우더; int[0, 1] 캡 = 0;
        start 메가톤; stage 메가톤 { rule 쓰기[동료 x] when(곁 == x) { 캡 -= 1; } rule 바꾸기 when(곁 == 파우더) { 곁 = 도그미트; } } ending 끝;";
    let (diagnostics, _) = run(source);
    assert!(
        diagnostics.iter().any(|d| d
            .notes
            .iter()
            .any(|note| note == "trace: start `메가톤` -> 메가톤.쓰기[파우더]")),
        "{diagnostics:?}"
    );
}

// An earlier ending that could not be worked out is reported, and the later one is not said to lose to itself.
#[test]
fn an_ending_does_not_win_over_itself() {
    let source = "int[0, 1] 캡 = 0; start 메가톤; stage 메가톤 {} ending 고장 when(1 / 캡 > 0); fallback ending 끝;";
    let (diagnostics, _) = run(source);
    assert!(
        !diagnostics
            .iter()
            .any(|d| d.message.contains("matches first")),
        "{diagnostics:?}"
    );
}
