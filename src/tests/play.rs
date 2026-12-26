use super::*;

#[test]
fn random_runs_are_reproducible() {
    let source = "
        bool 결정함 = false;
        start 메가톤;
        stage 메가톤 {
            rule 폭탄_해체 when(!결정함) {
                결정함 = true;
                stage = 메가톤_보존;
            }

            rule 폭탄_폭파 when(!결정함) {
                결정함 = true;
                stage = 텐페니_타워;
            }
        }

        stage 메가톤_보존 {
        }

        stage 텐페니_타워 {
        }

        ending 끝 when(결정함);
    ";
    let model = model(source).1.unwrap();
    let a = run::random(&model, 0, 200, &mut run::Random::new(7)).unwrap();
    let b = run::random(&model, 0, 200, &mut run::Random::new(7)).unwrap();
    assert_eq!(a, b);
    assert!(a.contains("100.00%  ending `끝` (200)"), "{a}");
}

#[test]
fn a_failure_shows_only_what_changed() {
    let source = "enum 동료 { 도그미트, 포크스, 카론 } bool 떠남[동료] = false; int[0, 9] 캡 = 0; int[0, 9] 물 = 3; start 메가톤;
        stage 메가톤 { rule 줍기 when(캡 < 3) { 캡 += 1; } fallback rule 이별 when(!떠남[카론]) { 떠남[도그미트] = true; 떠남[카론] = true; } }
        ending 끝 when(물 > 3);";
    let (diagnostics, _) = run(source);
    assert_eq!(
        diagnostics[0].notes,
        [
            "trace: start `메가톤` -> 메가톤.줍기 x3 -> 메가톤.이별",
            "state: stage `메가톤`, 떠남[{도그미트, 카론}] = true, 캡 = 3 (the rest as at the start)"
        ]
    );
}

#[test]
fn play_follows_typed_choices() {
    let source = "
        int[0, 2] 캡 = 0;
        start 메가톤;
        stage 메가톤 {
            rule 약탈 when(캡 < 2) { 캡 += 1; }
        }

        ending 끝 when(캡 == 2);
    ";
    let model = model(source).1.unwrap();
    let mut out = Vec::new();
    run::play(&model, 0, &mut "1\nu\n1\ns\n1\n".as_bytes(), &mut out).unwrap();
    let text = String::from_utf8(out).unwrap();
    let states: Vec<&str> = text
        .lines()
        .filter(|line| line.starts_with("stage "))
        .collect();
    assert_eq!(
        states,
        [
            "stage `메가톤`, 캡 = 0",
            "stage `메가톤`, 캡: 0 -> 1",
            "stage `메가톤`, 캡: 1 -> 0",
            "stage `메가톤`, 캡: 0 -> 1",
            "stage `메가톤`, 캡 = 1",
            "stage `메가톤`, 캡: 1 -> 2"
        ]
    );
    assert!(text.contains("ending `끝`"), "{text}");
}

#[test]
fn random_plays_pick_every_choice_equally_often() {
    let source = "
        bool 결정함 = false;
        start 메가톤;
        stage 메가톤 {
            rule 폭탄_해체 when(!결정함) {
                결정함 = true;
                stage = 메가톤_보존;
            }

            rule 폭탄_폭파 when(!결정함) {
                결정함 = true;
                stage = 텐페니_타워;
            }
        }

        stage 메가톤_보존 {
        }

        stage 텐페니_타워 {
        }

        ending 보존 when(stage == 메가톤_보존);
        ending 폭파 when(stage == 텐페니_타워);
    ";
    let model = model(source).1.unwrap();
    let report = run::random(&model, 0, 4000, &mut run::Random::new(11)).unwrap();
    let share = |name: &str| -> f64 {
        let line = report
            .lines()
            .find(|l| l.contains(&format!("`{name}`")))
            .unwrap();
        line.trim()
            .split('%')
            .next()
            .unwrap()
            .trim()
            .parse()
            .unwrap()
    };

    assert!((share("보존") - 50.0).abs() < 3.0, "{report}");
}

#[test]
fn random_plays_that_can_never_end_are_endless() {
    // Half the plays fall into a loop of 1000 states; the others end after one step.
    let source =
        "int[0, 999] 캡 = 0; bool 감금 = false; bool 자유 = false; start 볼트; stage 볼트 {
            rule 탈출 when(!감금 && !자유) { 자유 = true; }
            rule 갇힘 when(!감금 && !자유) { 감금 = true; }
            rule 세기 when(감금 && 캡 < 999) { 캡 += 1; }
            rule 다시 when(감금 && 캡 == 999) { 캡 = 0; }
        } ending 끝 when(자유);";
    let report = run::random(&model(source).1.unwrap(), 0, 100, &mut run::Random::new(1)).unwrap();
    assert!(
        report.contains("endless: no ending or dead end can be reached (")
            && report.contains("ending `끝` ("),
        "{report}"
    );
    // Endless plays count for neither the average length nor the final values.
    assert!(
        report.contains("average length: 1.0 steps\n") && report.contains("캡: 0 / 0.00 / 0\n"),
        "{report}"
    );

    let always = source
        .replace("자유 = false", "자유 = false; bool 문 = false")
        .replace("탈출 when(", "탈출 when(문 && ");
    let report = run::random(&model(&always).1.unwrap(), 0, 100, &mut run::Random::new(1)).unwrap();
    assert_eq!(
        report,
        "100 random plays from `start`\n  100.00%  endless: no ending or dead end can be reached (100)\n"
    );
}

#[test]
fn a_long_random_play_may_finish() {
    let source = "int[0, 150000] 캡 = 0; start 메가톤; stage 메가톤 { rule 줍기 when(캡 < 150000) { 캡 += 1; } } ending 끝 when(캡 == 150000);";
    let report = run::random(&model(source).1.unwrap(), 0, 2, &mut run::Random::new(1)).unwrap();
    assert!(
        report.contains("ending `끝` (2)") && report.contains("average length: 150000.0 steps"),
        "{report}"
    );

    // Every choice of the last state fails, which stops a play too.
    let stuck = source
        .replace(" when(캡 < 150000)", "")
        .replace("150000", "3000");
    let report = run::random(&model(&stuck).1.unwrap(), 0, 2, &mut run::Random::new(1)).unwrap();
    assert!(
        report.contains("stuck: every choice goes out of range or fails (2)"),
        "{report}"
    );
}

#[test]
fn command_line_arguments_parse() {
    let raw: Vec<String> = [
        "run",
        "a.tap",
        "--runs",
        "5",
        "--seed",
        "3",
        "--checkpoint",
        "c",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    let a = parse_arguments(&raw).unwrap();
    assert_eq!(
        (
            a.command.as_str(),
            a.file.as_str(),
            a.runs,
            a.seed,
            a.checkpoint.as_deref()
        ),
        ("run", "a.tap", 5, Some(3), Some("c"))
    );
    assert_eq!(
        parse_arguments(&["x.tap".to_string()]).unwrap().command,
        "check"
    );
    let threads =
        |n: &str| parse_arguments(&["x.tap", "--threads", n].map(String::from)).map(|a| a.threads);
    assert_eq!((threads("3"), threads("0").is_err()), (Ok(3), true));
    let command = |words: &[&str]| {
        parse_arguments(
            &words
                .iter()
                .map(|word| word.to_string())
                .collect::<Vec<_>>(),
        )
        .map(|a| a.command)
    };
    assert_eq!(command(&["--help"]), Ok("help".to_string()));
    assert_eq!(command(&["run", "a.tap", "-h"]), Ok("help".to_string()));
    assert_eq!(command(&["--version"]), Ok("version".to_string()));
}
