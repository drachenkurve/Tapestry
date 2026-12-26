use super::*;

#[test]
fn out_of_range_effect_is_reported() {
    let source = "
        int[0, 3] 방사능 = 0;
        start 메가톤;
        stage 메가톤 {
            rule 오염수_마시기 when(방사능 >= 0) { 방사능 += 2; }
        }

        ending 끝 when(방사능 >= 0);
    ";
    assert!(has(&messages(source), "`방사능` goes out of range [0, 3]"));
}

#[test]
fn a_condition_asks_what_is_still_ahead() {
    let story = |claim: &str| {
        format!(
            "enum 동료 {{ 도그미트, 포크스 }} bool 텐페니_사망 = false; bool 떠남[동료] = false; int[0, 9] 캡 = 0;
            start 텐페니_타워;
            stage 텐페니_타워 {{
                rule 처형 when(!텐페니_사망) {{ 텐페니_사망 = true; }}
                rule 약탈 limit(2) {{ 캡 += 1; }}
                rule 이별[동료 x] limit(1) when(x == 도그미트 || 떠남[도그미트]) {{ 떠남[x] = true; }}
                rule 협상 {{ stage = 결말; }}
            }}
            stage 결말 {{ }}
            ending 평화 when(stage == 결말 && !텐페니_사망);
            ending 유혈 when(stage == 결말 && 텐페니_사망 && 캡 >= 0 && !(떠남[도그미트] && 떠남[포크스] && 캡 > 9));
            assert 확인 {claim};"
        )
    };
    for claim in [
        "possibly(ends(평화)) && possibly(!possibly(ends(평화)))",
        "invariably(텐페니_사망 || stage == 결말 || possibly(ends(평화)))",
        "invariably(stage != 텐페니_타워 || possibly(ends(유혈)))",
        "invariably(!텐페니_사망 || !possibly(ends(평화)) && !possibly(fires(처형)))",
        "invariably(stage != 텐페니_타워 || 캡 == 2 || possibly(fires(약탈))) && invariably(캡 < 2 || !possibly(fires(약탈)))",
        "invariably(fold.all(동료 x, stage == 결말 || 떠남[x] || possibly(fires(이별[x]))))",
        "possibly(떠남[도그미트] && !possibly(fires(이별[도그미트])) && possibly(fires(이별[포크스])))",
        "invariably(fold.count(동료 x, possibly(fires(이별[x]))) <= 2) && possibly(fires(이별[도그미트])) && !invariably(possibly(fires(이별[도그미트])))",
        "invariably((possibly(ends(평화)) == true) == (!텐페니_사망 && (stage == 결말 || possibly(ends(평화)))))",
        "possibly(fires(처형, possibly(ends(유혈)))) && !possibly(fires(처형, possibly(ends(평화))))",
        "invariably(possibly(stage == 결말)) && possibly(fires(약탈, 캡 == 2))",
    ] {
        for threads in [1, 4] {
            let model = model(&story(claim))
                .1
                .unwrap_or_else(|errors| panic!("{claim}: {errors:?}"));
            let found = check::check(&model, threads, search::STATE_LIMIT, true).0;
            assert!(found.is_empty(), "{claim}: {found:?}");
            assert!(check::check_unmasked(&model).0.is_empty(), "{claim}");
        }
    }

    let (diagnostics, _) = run(&story("invariably(stage == 결말 || possibly(ends(평화)))"));
    assert_eq!(
        diagnostics[0].notes,
        [
            "`invariably` is broken",
            "trace: start `텐페니_타워` -> 텐페니_타워.처형",
            "state: stage `텐페니_타워`, 텐페니_사망 = true (the rest as at the start)"
        ]
    );
    assert_eq!(
        messages(&story("invariably(possibly(fires(이별[동행])))")),
        ["unknown name `동행`"]
    );
    assert_eq!(
        messages(&story("invariably(possibly(ends(없음)))")),
        ["unknown ending `없음`"]
    );
    // Once the play is over with nothing taken, there is no way back to it.
    assert_eq!(
        messages(&story("invariably(possibly(캡 > 0))")),
        ["assert `확인` failed"]
    );
    // Two claims about one instance both see it fire.
    assert_eq!(
        messages(
            &(story("possibly(fires(이별[도그미트]))")
                + " assert 또 possibly(fires(이별[도그미트]));")
        ),
        Vec::<String>::new()
    );
}

#[test]
fn a_claim_names_one_instance_of_a_rule() {
    let story = |condition: &str, claim: &str| {
        format!(
            "enum 동료 {{ 도그미트, 포크스 }}
            bool 떠남[동료] = false;
            동료 동행 = 도그미트;
            start 메가톤;
            stage 메가톤 {{ rule 이별[동료 x] limit(2) when({condition}) {{ 떠남[x] = true; }} }}
            ending 끝 when(동행 == 도그미트 && fold.all(동료 x, 떠남[x] || !떠남[x]));
            assert 확인 {claim};"
        )
    };
    let both = "x == 도그미트 || 떠남[도그미트]";
    let found = messages(&story(
        both,
        "possibly(fires(이별[도그미트])) && possibly(fires(메가톤.이별[포크스])) && possibly(fires(이별))",
    ));
    assert!(found.is_empty(), "{found:?}");

    let (diagnostics, _) = run(&story(
        "x == 도그미트",
        "possibly(fires(이별[도그미트])) && possibly(fires(이별[포크스]))",
    ));
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0].message, "assert `확인` failed");
    assert!(
        diagnostics[0]
            .notes
            .iter()
            .any(|note| note == "rule `메가톤.이별[포크스]` never fires in a play from `start`"),
        "{:?}",
        diagnostics[0].notes
    );
    assert!(
        diagnostics[0]
            .notes
            .iter()
            .any(|note| note.ends_with("-> 메가톤.이별[도그미트]")),
        "{:?}",
        diagnostics[0].notes
    );
    // An index that follows the state picks, in each state, the instance it names there.
    let by_state = "possibly(fires(이별[동행])) && possibly(fires(이별[동행], 떠남[도그미트])) && invariably(fires(이별[동행]) == fold.any(동료 x, x == 동행 && fires(이별[x])))";
    assert_eq!(messages(&story(both, by_state)), Vec::<String>::new());
    let model = model(&story(both, by_state)).1.unwrap();
    assert!(check::check_unmasked(&model).0.is_empty());
    assert_eq!(
        messages(&story(both, "fires(이별(도그미트))")),
        ["a rule is not called: one instance of it is written with `[ ]`"]
    );
    assert_eq!(
        messages(&story(both, "possibly(fires(이별[도그미트, 포크스]))")),
        ["`이별` takes 1 argument(s), got 2"]
    );
}

#[test]
fn print_shows_the_stage() {
    let source = "bool 떠남 = false; start 메가톤;
        stage 메가톤 { rule 이별 limit(1) { print($\"{stage}에서\"); 떠남 = true; stage = 황무지; } rule 남기 limit(1) { 떠남 = false; } }
        stage 황무지 { }
        ending 끝 when(떠남 == 떠남) { print($\"{stage}\"); }";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().prints, [["황무지"]]);
    let (diagnostics, _) = run(&format!("{source} assert 남음 invariably(!떠남);"));
    assert!(
        diagnostics[0]
            .notes
            .iter()
            .any(|note| note.ends_with("메가톤.이별 (\"메가톤에서\")")),
        "{:?}",
        diagnostics[0].notes
    );
    assert_eq!(
        messages(&source.replace("{stage}에서", "{stage == 메가톤}")),
        Vec::<String>::new()
    );
}

#[test]
fn grounded_instances_share_one_range_report() {
    let source = "
        enum 동료 { 도그미트, 파우크스 }
        int[0, 1] 호감[동료] = 0;
        start 메가톤;
        stage 메가톤 {
            rule 선물[동료 x] { 호감[x] += 2; }
        }

        ending 끝;
    ";
    let found = messages(source);
    assert_eq!(
        found
            .iter()
            .filter(|m| m.contains("goes out of range"))
            .count(),
        1,
        "{found:?}"
    );
}

#[test]
fn fallback_rule_moves_on_when_the_stage_is_done() {
    let source = "
        int[0, 2] 남은_문 = 2;
        start 볼트101;
        stage 볼트101 {
            rule 문_열기 when(남은_문 > 0) { 남은_문 -= 1; }
            fallback rule 탈출 { stage = 황무지; }
        }

        stage 황무지 {
        }

        ending 탈출_성공 when(남은_문 == 0);
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, vec!["탈출_성공"]);
}

#[test]
fn typed_rules_are_grounded_per_constant() {
    let source = "
        enum 동료 { 도그미트, 파우크스 }
        int[0, 2] 호감[동료] = 0;
        bool 떠남[동료] = false;
        int[0, 4] 남은_날 = 4;
        bool 친함(동료 x) { return 호감[x] >= 2; }
        start 황무지;
        stage 황무지 {
            rule 돕기[동료 x] when(남은_날 > 0 && 호감[x] < 2 && !떠남[x]) {
                남은_날 -= 1;
                호감[x] += 1;
            }

            rule 내보내기[동료 x, 동료 y] when(남은_날 > 0 && x != y && 친함(y) && !떠남[x]) {
                남은_날 -= 1;
                떠남[x] = true;
                foreach (동료 z) { 호감[z] = 0; }
            }
        }

        ending 모두_동행 when(fold.all(동료 x, 친함(x)));
        ending 누군가_떠남 when(fold.any(동료 x, 떠남[x]));
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, vec!["모두_동행", "누군가_떠남"]);
}

#[test]
fn limit_caps_a_rule() {
    let source = "
        int[0, 9] 캡 = 0;
        start 메가톤;
        stage 메가톤 {
            rule 퀘스트_보상 limit(2) { 캡 += 1; }
        }

        ending 끝 when(캡 == 2);
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, vec!["끝"]);
}

#[test]
fn flags_can_start_true() {
    let source = "
        bool 텐페니_생존 = true;
        bool 타워_완료 = false;
        start 텐페니_타워;
        stage 텐페니_타워 {
            rule 구울_입주_협상 when(텐페니_생존 && !타워_완료) { 타워_완료 = true; }
        }

        ending 평화 when(타워_완료);
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, vec!["평화"]);
}

#[test]
fn count_and_sum_aggregate_over_a_type() {
    let source = "
        enum 동료 { 도그미트, 파우크스, 찰리 }
        bool 떠남[동료] = false;
        int[0, 2] 호감[동료] = 0;
        start 황무지;
        stage 황무지 {
            rule 돕기[동료 x] when(!떠남[x] && 호감[x] < 2 && fold.sum(동료 y, 호감[y]) < 3) { 호감[x] += 1; }
            rule 다툼[동료 x] limit(1) when(fold.count(동료 y, 떠남[y]) < 2) { 떠남[x] = true; }
        }

        ending 둘이_떠남 when(fold.count(동료 x, 떠남[x]) == 2 && fold.sum(동료 x, 호감[x]) >= 3);
        fallback ending 그_외;
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.iter().all(|d| !d.is_error()), "{diagnostics:?}");
    assert!(summary.unwrap().reached.contains(&"둘이_떠남".to_string()));
}

#[test]
fn clamp_stops_at_the_bound() {
    let source = "
        clamp int[0, 3] 방사능 = 2;
        start 메가톤;
        stage 메가톤 {
            rule 노출 limit(1) { 방사능 += 5; }
        }

        ending 끝 when(방사능 == 3);
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, vec!["끝"]);
}

#[test]
fn stage_conditions_test_the_current_stage() {
    let source = "
        int[0, 9] 캡 = 0;
        start 볼트101;
        stage 볼트101 {
            fallback rule 탈출 { stage = 황무지; }
        }

        stage 황무지 {
            rule 약탈 limit(1) { 캡 += 3; }
        }

        assert 볼트에서는_빈손 invariably(stage != 볼트101 || 캡 == 0);
        assert 황무지에서는_부자 invariably(stage == 볼트101 || 캡 > 0);
        ending 끝 when(캡 == 3);
    ";
    let (diagnostics, _) = run(source);
    let found: Vec<&str> = diagnostics.iter().map(|d| d.message.as_str()).collect();
    assert_eq!(found, vec!["assert `황무지에서는_부자` failed"]);
}

#[test]
fn conditional_effects_pick_a_branch() {
    let source = "
        int[0, 9] 캡 = 0;
        bool 빚짐 = false;
        bool 정산 = false;
        start 메가톤;
        stage 메가톤 {
            optional rule 약탈 { 캡 += 5; }
            fallback rule 집세 when(!정산) {
                정산 = true;
                if (캡 >= 3) { 캡 -= 3; } else { 빚짐 = true; }
            }
        }

        ending 갚음 when(정산 && !빚짐 && 캡 == 2);
        ending 못갚음 when(정산 && 빚짐 && 캡 == 0);
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, vec!["갚음", "못갚음"]);
}

#[test]
fn offers_can_be_accepted_or_declined_once() {
    let source = "
        int[0, 9] 캡 = 0;
        start 파라다이스_폴스;
        stage 파라다이스_폴스 {
            optional rule 노예상과_거래 { 캡 += 5; }
        }

        ending 거래함 when(캡 == 5);
        ending 거절함 when(캡 == 0);
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, vec!["거래함", "거절함"]);
}

#[test]
fn stage_is_the_current_stage_everywhere() {
    let story = |rule: &str, ending: &str| {
        let source = format!(
            "int[0, 3] 캡 = 0; start 메가톤; stage 메가톤 {{ rule 떠나기 limit(1) {{ {rule} }} }} stage 볼트 {{ }} ending 맞음 when({ending}); fallback ending 틀림;"
        );
        run(&source)
            .1
            .map(|s| s.reached)
            .unwrap_or_else(|| messages(&source))
    };

    assert_eq!(
        story(
            "stage = 볼트;",
            "stage == 볼트 && 볼트 == stage && !(stage != 볼트) && 메가톤 != stage"
        ),
        ["맞음"]
    );
    // It is an assignment: later statements run, and read the new stage.
    assert_eq!(
        story("stage = 볼트; if (stage == 볼트) { 캡 += 2; }", "캡 == 2"),
        ["맞음"]
    );

    let misuse = "`stage` compares only with the name of a stage, by `==` or `!=`";
    for condition in [
        "stage == 볼트 + 1",
        "stage < 볼트",
        "stage == stage",
        "1 == stage",
    ] {
        assert_eq!(story("캡 = 1;", condition), [misuse], "{condition}");
    }

    assert_eq!(
        story("캡 = 1;", "stage"),
        ["`stage` is not a value of its own"]
    );
    assert_eq!(story("캡 = 1;", "stage == 캡"), ["unknown stage `캡`"]);
    assert_eq!(
        story("stage += 1;", "캡 == 0"),
        ["expected `=`, found `+=`"]
    );
}

#[test]
fn compound_assignments_work() {
    let source = "int[0, 100] 캡 = 7; int[0, 100] 물 = 50; clamp int[0, 10] 방사능 = 3; start 메가톤; stage 메가톤 { rule 거래 limit(1) { 캡 *= 6; 물 /= 캡 / 6; 캡 %= 5; 방사능 *= 9; } }
        ending 끝 when(캡 == 2 && 물 == 7 && 방사능 == 10);";
    assert_eq!(messages(source), Vec::<String>::new());
    assert_eq!(
        messages(&source.replace("캡 %= 5", "캡 %= 0"))[0],
        "division by zero"
    );
    assert_eq!(
        messages(&source.replace("캡 *= 6", "캡 *= 60"))[0],
        "`캡` goes out of range [0, 100]"
    );
}

#[test]
fn endings_print_ranges_and_rules_print_in_traces() {
    let source = "enum 동료 { 도그미트, 폭스 } 동료 친구 = 도그미트; int[0, 9] 캡 = 2; bool 끝남 = false; start 메가톤; stage 메가톤 {
            rule 줍기 when(!끝남 && 캡 < 5) { 캡 += 1; print($\"캡 {캡}\"); }
            rule 떠나기[동료 x] when(!끝남) { 친구 = x; 끝남 = true; }
        } ending 끝 when(끝남) { print($\"캡 {캡} {{둘}} {캡 * 2}, {친구}, {끝남}\"); if (캡 > 4) { print(\"부자\"); } foreach (동료 x) { print($\"{x}\"); } }";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(
        summary.unwrap().prints,
        [[
            "캡 [2, 5] {둘} [4, 10], {도그미트, 폭스}, true",
            "부자",
            "도그미트",
            "폭스"
        ]]
    );

    let trace =
        dead_end_trace(&source.replace("ending 끝 when(끝남)", "ending 끝 when(끝남 && 캡 != 4)"));
    assert_eq!(
        trace,
        "trace: start `메가톤` -> 메가톤.줍기 (\"캡 3\") -> 메가톤.줍기 (\"캡 4\") -> 메가톤.떠나기[도그미트]"
    );

    let model = model(source).1.unwrap();
    let report = run::random(&model, 0, 500, &mut run::Random::new(3)).unwrap();
    assert!(
        report.contains("ending `끝` prints (min / average / max):\n  캡 2 / "),
        "{report}"
    );
    let mut output = Vec::new();
    run::play(&model, 0, &mut "1\n3\n".as_bytes(), &mut output).unwrap();
    let output = String::from_utf8(output).unwrap();
    assert!(
        output.contains("> 캡 3\n")
            && output.ends_with("ending `끝`\n캡 3 {둘} 6, 폭스, true\n도그미트\n폭스\n"),
        "{output}"
    );

    for change in ["캡 = 1;", "stage = 메가톤;"] {
        assert_eq!(
            messages(&source.replace("print(\"부자\");", change))[0],
            "an ending cannot change the story"
        );
    }

    // What is only printed is still searched as if it were not there, and does not count as unread.
    let printed = "int[0, 9] 캡 = 0; start 메가톤; stage 메가톤 { rule 줍기 limit(9) { 캡 += 1; print($\"{캡}\"); } } ending 끝;";
    let (diagnostics, _) = run(printed);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

// What an ending prints is checked in plays from a checkpoint too.
#[test]
fn an_ending_print_is_checked_from_a_checkpoint() {
    let source = r#"int[0, 1] 캡 = 1; start 메가톤; stage 메가톤 {} checkpoint 빈손 { 캡 = 0; } ending 끝 { print($"{1 / 캡}"); }"#;
    assert_eq!(messages(source), ["division by zero"]);
}

// `limit` counts each instance on its own, `total` all of them together.
#[test]
fn total_counts_every_instance_together() {
    let story = |clauses: &str, claim: &str| {
        format!("enum 동료 {{ 도그미트, 포크스, 카론 }} int[0, 9] 고용[동료] = 0; start 메가톤;
            stage 메가톤 {{ rule 고용하기[동료 x] {clauses} {{ 고용[x] += 1; }} }} ending 끝; assert 고용_수 {claim};")
    };
    let holds = |clauses: &str, claim: &str| messages(&story(clauses, claim)).is_empty();
    assert!(holds(
        "total(1)",
        "invariably(fold.sum(동료 x, 고용[x]) <= 1) && possibly(fold.sum(동료 x, 고용[x]) == 1)"
    ));
    assert!(holds(
        "limit(1)",
        "possibly(fold.sum(동료 x, 고용[x]) == 3)"
    ));
    assert!(holds(
        "limit(2) total(3)",
        "invariably(fold.sum(동료 x, 고용[x]) <= 3) && possibly(고용[도그미트] == 2) && !possibly(고용[포크스] == 3)"
    ));
    assert!(!holds(
        "total(1)",
        "possibly(fold.sum(동료 x, 고용[x]) == 2)"
    ));
    assert!(
        messages(&story("when(true) total(1)", "invariably(true)"))
            .iter()
            .any(|m| m == "`total` stands before `when`")
    );
    let optional =
        story("total(1)", "invariably(true)").replace("rule 고용하기", "optional rule 고용하기");
    assert!(
        messages(&optional)
            .iter()
            .any(|m| m == "an `optional rule` is decided once and takes no `total`")
    );
}

// A `fallback optional rule` is offered only when no ordinary rule applies, and can be declined there.
#[test]
fn a_fallback_rule_can_be_optional() {
    let source = "bool 일함 = false; bool 받음 = false; start 메가톤;
        stage 메가톤 { rule 일하기 when(!일함) { 일함 = true; } fallback optional rule 제안 { 받음 = true; } }
        ending 받고_끝 when(받음); fallback ending 거절하고_끝;
        assert 먼저_일한다 invariably(!받음 || 일함) && possibly(ends(받고_끝)) && possibly(ends(거절하고_끝));";
    assert_eq!(messages(source), Vec::<String>::new());
    assert_eq!(
        messages(&source.replace("fallback optional rule", "optional fallback rule")),
        ["`fallback` stands before `optional`"]
    );
    assert_eq!(
        messages(&source.replace("rule 제안 {", "rule 제안 limit(1) {")),
        ["an `optional rule` is decided once and takes no `limit`"]
    );
}

// What a claim names is checked as it is read, and a `foreach` whose block returns is a return: every enum has a constant.
#[test]
fn claim_targets_and_foreach_returns() {
    let story = |more: &str| {
        messages(&format!(
            "enum 동료 {{ 도그미트 }} bool 떠남 = false; start 메가톤; stage 메가톤 {{ rule 이별[동료 x] when(!떠남) {{ 떠남 = true; }} }} ending 끝 when(떠남); {more}"
        ))
    };
    assert_eq!(
        story("assert 가 possibly(ends(끝[도그미트]));"),
        ["an ending takes no arguments"]
    );
    assert_eq!(
        story("assert 가 possibly(ends(끝(도그미트)));"),
        ["an ending takes no arguments"]
    );
    assert_eq!(
        story("assert 가 possibly(fires(이별(도그미트)));"),
        ["a rule is not called: one instance of it is written with `[ ]`"]
    );
    assert_eq!(
        story("assert 가 possibly(fires(이별[도그미트])) && possibly(fires(이별));"),
        Vec::<String>::new()
    );
    assert_eq!(
        story("int 첫째() { foreach (동료 x) { return 1; } } assert 가 invariably(첫째() == 1);"),
        Vec::<String>::new()
    );
    assert_eq!(
        story(
            "int 첫째() { foreach (동료 x) { if (떠남) { return 1; } } } assert 가 invariably(첫째() == 1);"
        ),
        ["function `첫째` can end without a `return`"]
    );
}
