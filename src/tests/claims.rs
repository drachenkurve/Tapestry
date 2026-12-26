use super::*;

#[test]
fn a_missed_inevitably_is_traced_through_a_play_that_surely_misses_it() {
    let (diagnostics, _) = run(
        "int[0, 2] 캡 = 0;\nstart 메가톤;\nstage 메가톤 {\n    rule 나눔 when(캡 == 0) { 캡 = 1; }\n    rule 놓침 when(캡 == 0) { 캡 = 2; }\n}\nending 끝;\nassert 확인 inevitably(캡 != 0 && 1 / (캡 - 1) > 1);",
    );
    let broken = diagnostics
        .iter()
        .find(|d| d.message == "assert `확인` failed")
        .expect("the assert holds");
    assert!(
        broken
            .notes
            .iter()
            .any(|note| note == "trace: start `메가톤` -> 메가톤.놓침"),
        "{:?}",
        broken.notes
    );
}

#[test]
fn only_an_inevitably_that_breaks_invariably_gets_its_play() {
    let source = "bool 준비 = false;\nbool 끝남 = false;\nstart 메가톤;\nstage 메가톤 {\n    rule 준비하기 when(!끝남) { 준비 = true; }\n    rule 마치기 when(준비) { 끝남 = true; 준비 = false; }\n}\nending 멈춤;\nassert 가 invariably(준비 || inevitably(끝남));\nassert 나 invariably(!준비 || inevitably(끝남) && 끝남);";
    let (diagnostics, _) = run(source);
    let notes = |name: &str| {
        diagnostics
            .iter()
            .find(|d| d.message == format!("assert `{name}` failed"))
            .expect("the assert holds")
            .notes
            .clone()
    };
    let played = |notes: &[String]| {
        notes
            .iter()
            .any(|note| note.starts_with("and then, without the condition of `inevitably`"))
    };
    assert!(played(&notes("가")), "{:?}", notes("가"));
    assert!(!played(&notes("나")), "{:?}", notes("나"));
}

#[test]
fn faults_of_eventual_claims_come_out_the_same_every_time() {
    let source = "int[0, 2] 캡 = 2;\n\nint 나눔(int 값)\n{\n    return 1 / 값;\n}\n\nstart 메가톤;\nstage 메가톤 {\n    rule 비움 when(캡 == 2) { 캡 = 0; }\n    rule 하나 when(캡 == 2) { 캡 = 1; }\n}\nending 끝;\nassert 가 inevitably(캡 != 2 && (캡 == 1 || 나눔(캡) > 0));\nassert 나 inevitably(캡 != 2 && (캡 == 0 || 나눔(캡 - 1) > 0));";
    let shown = || {
        run(source)
            .0
            .iter()
            .map(|d| (d.message.clone(), d.notes.clone()))
            .collect::<Vec<_>>()
    };
    let first = shown();
    assert!(
        first
            .iter()
            .any(|(message, _)| message == "division by zero"),
        "{first:?}"
    );
    for _ in 0..8 {
        assert_eq!(shown(), first);
    }
}

#[test]
fn broken_always_has_a_trace() {
    let source = "
        int[0, 5] 캡 = 0;
        bool 노예상_협력 = false;
        start 파라다이스_폴스;
        stage 파라다이스_폴스 {
            rule 노예상과_거래 when(!노예상_협력) {
                노예상_협력 = true;
                캡 += 3;
            }
        }

        assert 노예상이면_가난 invariably(!노예상_협력 || 캡 < 3);
        ending 끝 when(노예상_협력);
    ";
    let (diagnostics, _) = run(source);
    let violated = diagnostics
        .iter()
        .find(|d| d.message == "assert `노예상이면_가난` failed")
        .expect("not reported");
    assert_eq!(violated.notes[0], "`invariably` is broken");
    assert!(
        violated.notes[1].contains("파라다이스_폴스.노예상과_거래"),
        "{:?}",
        violated.notes
    );
}

#[test]
fn asserts_combine_search_results() {
    let source = "
        int[0, 9] 캡 = 0;
        bool 텐페니_사망 = false;
        start 텐페니_타워;
        stage 텐페니_타워 {
            rule 텐페니_처형 when(!텐페니_사망) { 텐페니_사망 = true; }
            fallback rule 체납 limit(1) when(캡 > 5) { 캡 = 0; }
        }

        ending 처형 when(텐페니_사망);
        ending 숨겨진_엔딩 when(캡 > 100);
        assert 처형할_수_있다 possibly(ends(처형)) && possibly(텐페니_사망);
        assert 체납은_미정 !possibly(fires(체납));
        assert 숨겨진_엔딩은_막힘 !possibly(ends(숨겨진_엔딩));
        assert 둘_중_하나 possibly(ends(숨겨진_엔딩)) || possibly(fires(텐페니_처형));
    ";

    // The asserts hold; the unreachable ending and the rule that never fires are reported all the same.
    let (diagnostics, summary) = run(source);
    let found: Vec<&str> = diagnostics.iter().map(|d| d.message.as_str()).collect();
    assert_eq!(
        found,
        [
            "ending `숨겨진_엔딩` is unreachable",
            "its condition never holds when a play from `start` ends",
            "rule `텐페니_타워.체납` never fires"
        ]
    );
    assert_eq!(summary.unwrap().reached, vec!["처형"]);
}

#[test]
fn failing_assert_reports_each_part() {
    let source = "
        bool 텐페니_사망 = false;
        start 텐페니_타워;
        stage 텐페니_타워 {
            rule 텐페니_처형 when(!텐페니_사망) { 텐페니_사망 = true; }
        }

        ending 처형 when(텐페니_사망);
        assert 처형하지_않는다 !possibly(fires(텐페니_처형));
    ";
    let (diagnostics, _) = run(source);
    let failed = diagnostics
        .iter()
        .find(|d| d.message == "assert `처형하지_않는다` failed")
        .expect("not reported");
    assert_eq!(failed.notes[0], "rule `텐페니_타워.텐페니_처형` fires");
    assert_eq!(
        failed.notes[1],
        "trace: start `텐페니_타워` -> 텐페니_타워.텐페니_처형"
    );
}

#[test]
fn claims_about_the_story_ignore_checkpoints() {
    let source = "
        int[0, 5] 캡 = 0;
        start 메가톤;
        stage 메가톤 {
            rule 떠나기 { stage = 끝; }
            rule 매수 when(캡 >= 5) { stage = 끝; }
        }

        stage 끝 { }
        checkpoint 부자 { 캡 = 5; }
        ending 끝남;
        assert 늘_가난함 invariably(캡 < 5);
        assert 부자가_아님 !possibly(캡 >= 5);
    ";
    assert_eq!(messages(source), ["rule `메가톤.매수` never fires"]);

    // What breaks a play is still reported from a checkpoint.
    let source = "
        int[0, 5] 캡 = 0;
        start 메가톤;
        stage 메가톤 { rule 약탈 when(캡 >= 5) { 캡 += 1; } }
        checkpoint 부자 { 캡 = 5; }
        ending 끝남;
        assert 약탈_없음 !possibly(fires(약탈));
    ";
    assert_eq!(
        messages(source),
        [
            "`캡` goes out of range [0, 5]",
            "rule `메가톤.약탈` never fires"
        ]
    );
}

#[test]
fn declining_an_offer_is_not_firing_it() {
    // Accepting always goes out of range, so the deal can only be declined.
    let source = "
        int[0, 1] 캡 = 1;
        start 메가톤;
        stage 메가톤 { optional rule 거래 { 캡 += 1; } }
        ending 끝 when(캡 == 1);
        assert 거래는_없다 !possibly(fires(거래)) && invariably(캡 == 1);
    ";
    assert_eq!(messages(source), ["`캡` goes out of range [0, 1]"]);
}

#[test]
fn a_claim_cannot_pick_the_instance_of_fires() {
    let story = |selector: &str| {
        format!(
            "enum 동료 {{ 도그미트, 포크스 }} 동료 고름(bool x) {{ if (x) {{ return 도그미트; }} return 포크스; }} start 메가톤; stage 메가톤 {{ rule 영입[동료 x] limit(1) {{ }} }} ending 끝; assert 확인 possibly(fires(영입[{selector}]));"
        )
    };
    assert_eq!(
        messages(&story("고름(ends)")),
        ["a claim cannot pick the instance of `fires`"]
    );
    assert_eq!(
        messages(&story("고름(fires(영입[고름(ends)]))")),
        ["a claim cannot pick the instance of `fires`"]
    );
}

#[test]
fn a_pick_that_fails_is_reported_where_its_claim_is_read() {
    let story = |claim: &str| {
        format!(
            "enum 동료 {{ 도그미트, 포크스 }} int[0, 1] 캡 = 0; 동료 고름(int x) {{ if (x == 0) {{ return 도그미트; }} return 포크스; }} start 메가톤; stage 메가톤 {{ rule 영입[동료 x] limit(1) {{ 캡 = 1; }} }} ending 끝; assert 안전 invariably({claim});"
        )
    };
    assert_eq!(
        messages(&story("true || fires(영입[고름(1 / 캡)])")),
        Vec::<String>::new()
    );
    assert_eq!(
        messages(&story("fires(영입[고름(1 / 캡)]) || 캡 == 1")),
        ["division by zero"]
    );
}

#[test]
fn a_claim_that_fails_is_traced_to_where_its_condition_fails() {
    let source = "int[0, 2] 캡 = 0; start 메가톤; stage 메가톤 { rule 모으기 when(캡 < 2) { 캡 += 1; } } ending 끝; assert 확인 invariably(캡 != 2 || possibly((캡 == 0 && 1 / 캡 > 0) || (캡 == 2 && 1 / (캡 - 2) > 0)));";
    let (diagnostics, _) = run(source);
    assert_eq!(
        diagnostics
            .iter()
            .map(|d| d.message.as_str())
            .collect::<Vec<_>>(),
        ["division by zero"]
    );
    assert!(
        diagnostics[0]
            .notes
            .iter()
            .any(|note| note.contains("모으기 x2")),
        "{:?}",
        diagnostics[0].notes
    );
}

// The last 1024 states are searched by several threads, and the failed pick is in a later share.
#[test]
fn a_pick_that_fails_in_any_thread_is_reported() {
    let source = "enum 동료 { 도그미트, 포크스 } int[1, 2047] 캡 = 1; 동료 고름(int n) { if (n == 0) { return 도그미트; } return 포크스; } start 메가톤; stage 메가톤 { rule 왼쪽[동료 i] when(캡 < 1024) { 캡 = 캡 * 2; } rule 오른쪽 when(캡 < 1024) { 캡 = 캡 * 2 + 1; } } ending 끝; assert 안전 invariably(캡 != 2047 || !fires(왼쪽[고름(1 / (캡 - 2047))]));";
    assert_eq!(messages(source), ["division by zero"]);
}

// A play stops where `inevitably` holds, so a failure behind that does not explain the claim.
#[test]
fn an_inevitable_claim_is_traced_to_a_play_before_it_holds() {
    let source = "int[0, 3] 캡 = 0; start 메가톤; stage 메가톤 { rule 좋음 when(캡 == 0) { 캡 = 1; } rule 나쁨 when(캡 == 0) { 캡 = 2; } rule 나중 when(캡 == 1) { 캡 = 3; } } ending 끝; assert 확인 invariably(캡 != 0 || inevitably(캡 == 1 || (캡 == 2 && 1 / (캡 - 2) > 0) || (캡 == 3 && 1 / (캡 - 3) > 0)));";
    let (diagnostics, _) = run(source);
    assert_eq!(
        diagnostics
            .iter()
            .map(|d| d.message.as_str())
            .collect::<Vec<_>>(),
        ["division by zero"]
    );
    assert!(
        diagnostics[0]
            .notes
            .iter()
            .any(|note| note.contains("나쁨"))
            && !diagnostics[0]
                .notes
                .iter()
                .any(|note| note.contains("나중")),
        "{:?}",
        diagnostics[0].notes
    );
    let (map, _) = model(source);
    let column = source[..source.find("1 / (캡 - 2)").unwrap()]
        .chars()
        .count()
        + 1;
    assert!(
        diagnostics[0]
            .render(&map)
            .contains(&format!(":1:{column}")),
        "{}",
        diagnostics[0].render(&map)
    );
}

#[test]
fn an_assert_is_a_name_and_a_claim() {
    let story = |claim: &str| {
        messages(&format!(
            "start 곳; stage 곳 {{ }} ending 끝; assert {claim};"
        ))
    };
    assert_eq!(story("하나 possibly(ends(끝))"), Vec::<String>::new());
    assert_eq!(
        story("하나 (possibly(ends(끝)) || !possibly(ends(끝))) && invariably(stage == 곳)"),
        Vec::<String>::new()
    );
    assert_eq!(
        story("invariably(stage == 곳)"),
        ["expected a name for the assert, found `invariably`"]
    );
    assert_eq!(
        story("하나: possibly(ends(끝))"),
        ["unexpected character `:`"]
    );
}

// What an assert reports does not depend on the threads: a state after the one that settles a condition is not judged.
#[test]
fn assert_faults_do_not_depend_on_threads() {
    let source = "int[0, 1] 물 = 1; start 메가톤; stage 메가톤 { rule 마시기 { 물 = 0; stage = 텐페니_타워; } } stage 텐페니_타워 {} ending 끝;
        assert 마실_수_있음 possibly(possibly(ends(끝)) && 1 / 물 > 0);";
    let model = model(source).1.unwrap();
    let found = |threads: usize| {
        check::check(&model, threads, search::STATE_LIMIT, false)
            .0
            .iter()
            .map(|d| d.message.clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(found(1), Vec::<String>::new());
    for threads in [2, 4, 8] {
        assert_eq!(found(threads), found(1), "{threads} threads");
    }
}

// An ending that an assert names is still reported when no play reaches it: naming it does not ask about it.
#[test]
fn an_ending_named_in_an_assert_is_still_reported() {
    let source = "start 메가톤; stage 메가톤 {} ending 불가능 when(false); fallback ending 보통; assert 금지 invariably(!ends(불가능) || false);";
    assert_eq!(
        messages(source),
        [
            "ending `불가능` is unreachable",
            "its condition never holds when a play from `start` ends"
        ]
    );
}

// Endings have no order: two that match one end state are an error with its trace, and a fallback ending that nothing needs is unreachable.
// `ends` asks how plays end, and `fires` with a claim what comes right after a rule fires; both need a claim around them.
#[test]
fn ends_and_fires_ask_about_the_state() {
    let story = |claim: &str| {
        format!(
            "int[0, 3] 캡 = 0; bool 처형 = false; start 메가톤; stage 메가톤 {{ rule 약탈 when(캡 < 3) {{ 캡 += 1; }} rule 쏘기 when(!처형) {{ 처형 = true; }} }} ending 끝 when(캡 == 3); assert 확인 {claim};"
        )
    };
    for claim in [
        "invariably(!ends(끝) || 캡 == 3)",
        "invariably(!ends || 캡 == 3)",
        "inevitably(ends(끝))",
        "!invariably(!ends(끝) || !처형) && possibly(!처형)",
        "possibly(fires(쏘기, possibly(ends(끝))))",
        "!possibly(fires(쏘기, !possibly(ends(끝))))",
        "invariably(possibly(캡 == 3))",
        "!possibly(fires(쏘기, !처형))",
    ] {
        let found = messages(&story(claim));
        assert!(found.is_empty(), "{claim}: {found:?}");
    }

    let failed = run(&story("invariably(!ends(끝) || !처형)")).0;
    let notes = &failed
        .iter()
        .find(|d| d.message == "assert `확인` failed")
        .expect("failed")
        .notes;
    assert_eq!(notes[0], "`invariably` is broken");
    assert!(notes[1].contains("메가톤.쏘기"), "{notes:?}");

    assert_eq!(
        messages(&story("ends(끝)")),
        ["this asks about the state it is asked in, so it needs a claim around it"]
    );
    assert_eq!(
        messages(&story("possibly(fires(쏘기)) && fires(쏘기, true)")),
        ["this asks about the state it is asked in, so it needs a claim around it"]
    );
    assert_eq!(
        messages(&story("possibly(fires(쏘기, true, true))")),
        ["`fires` takes 1 or 2 arguments, got 3"]
    );
    assert_eq!(
        messages(&story("possibly(fires(캡 + 1, true))")),
        ["expected the name of a rule"]
    );
    assert_eq!(
        messages(&story("possibly(fires(쏘기(), true))")),
        ["a rule is not called: one instance of it is written with `[ ]`"]
    );
    assert_eq!(
        messages(&story("possibly(ends(없음))")),
        ["unknown ending `없음`"]
    );
    assert_eq!(
        messages(&story(
            "possibly(ends(끝)) && invariably(처형 || !ends(끝[1]))"
        )),
        ["an ending takes no arguments"]
    );
}

// A claim inside a condition fails only where the condition reads it: `||` and `&&` that do not get to it leave it alone.
#[test]
fn a_failing_claim_shows_only_where_it_is_read() {
    let story = |claim: &str| {
        messages(&format!(
            "int[0, 1] n = 0; start 곳; stage 곳 {{ rule 가기 when(n == 0) {{ n = 1; }} }} ending 끝; assert 가 {claim};"
        ))
    };
    assert_eq!(
        story("invariably(true || possibly(1 / n > 0))"),
        Vec::<String>::new()
    );
    assert_eq!(
        story("invariably(stage != 곳 || n == 1 || possibly(1 / n > 0))"),
        Vec::<String>::new()
    );
    // Some play gets to where it holds, so where it fails does not matter.
    assert_eq!(story("possibly(possibly(1 / n > 0))"), Vec::<String>::new());
    // Read where it cannot be worked out, it shows the fault inside it, where that is written.
    let (diagnostics, _) = run(
        "int[0, 1] n = 0; start 곳; stage 곳 {} ending 끝; assert 가 invariably(false || possibly(1 / n > 0));",
    );
    let fault = diagnostics
        .iter()
        .find(|d| d.message == "division by zero")
        .expect("not shown");
    assert_eq!(
        fault.span.start,
        "int[0, 1] n = 0; start 곳; stage 곳 {} ending 끝; assert 가 invariably(false || possibly("
            .len()
    );
}

// `inevitably` holds only if no play ends, or goes around forever, before the condition; a limit that ends the loop counts.
#[test]
fn inevitably_asks_every_play() {
    let notes = |rules: &str, claim: &str| {
        let source = format!(
            "bool 밖 = false; bool 빚 = false; start 방; stage 방 {{ {rules} fallback rule 나가기 {{ 밖 = true; stage = 바깥; }} }} stage 바깥 {{}} ending 탈출; assert 확인 {claim};"
        );
        let (diagnostics, _) = run(&source);
        diagnostics
            .into_iter()
            .find(|d| d.message == "assert `확인` failed")
            .map(|d| d.notes)
    };
    assert_eq!(notes("rule 기다리기 limit(3) {}", "inevitably(밖)"), None);
    assert_eq!(
        notes(
            "",
            "invariably(!밖 || inevitably(stage == 바깥)) && inevitably(밖)"
        ),
        None
    );
    let around = notes("rule 기다리기 {}", "inevitably(밖)").unwrap();
    assert_eq!(
        around[..2],
        [
            "`inevitably` is broken: this play comes back to a state it was in, in everything the story still reads, so it can go around forever without it",
            "trace: start `방` -> 방.기다리기"
        ]
    );
    let ends = notes("rule 멈추기 { stage = 바깥; }", "inevitably(밖)").unwrap();
    assert_eq!(
        ends[..2],
        [
            "`inevitably` is broken: this play ends without it",
            "trace: start `방` -> 방.멈추기"
        ]
    );
    assert_eq!(
        messages(
            "bool 밖 = false; start 방; stage 방 {} ending 끝; assert 확인 invariably(inevitably(possibly(밖)));"
        ),
        ["assert `확인` failed"]
    );

    // Inside `invariably`, the trace goes to where it breaks, and a note shows how a play goes on from there without the condition.
    let inside = notes(
        "rule 빚지기 when(!빚) { 빚 = true; } rule 놀기 when(빚) { }",
        "invariably(!빚 || inevitably(밖))",
    )
    .unwrap();
    assert!(
        inside.iter().any(|note| note
            == "and then, without the condition of `inevitably`, around forever: 방.놀기"),
        "{inside:?}"
    );
}
