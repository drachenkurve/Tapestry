mod check;
mod diagnostic;
mod ground;
mod index;
mod lexer;
mod load;
mod lsp;
mod model;
mod parse;
mod run;

use std::path::Path;
use std::process::ExitCode;

use diagnostic::{Diagnostic, SourceMap};
use model::Model;

const USAGE: &str = "usage:
  tapestry [check] <file.tap>
  tapestry run <file.tap> [--runs N] [--seed SEED] [--scenario NAME]
  tapestry play <file.tap> [--scenario NAME]
  tapestry dot <file.tap> [--limit STATES]
  tapestry lsp";

struct Arguments {
    command: String,
    file: String,
    runs: usize,
    seed: Option<u64>,
    scenario: Option<String>,
    limit: usize,
}

fn parse_arguments(raw: &[String]) -> Result<Arguments, String> {
    let mut words = raw.iter();
    let first = words.next().ok_or(USAGE)?;
    if first == "lsp" {
        return Ok(Arguments { command: first.clone(), file: String::new(), runs: 0, seed: None, scenario: None, limit: 0 });
    }

    let (command, file) = if ["check", "run", "play", "dot"].contains(&first.as_str()) {
        (first.clone(), words.next().ok_or(USAGE)?.clone())
    } else {
        ("check".to_string(), first.clone())
    };

    let mut arguments = Arguments { command, file, runs: 1000, seed: None, scenario: None, limit: 5000 };
    while let Some(option) = words.next() {
        let value = words.next().ok_or_else(|| format!("`{option}` needs a value"))?;
        let number = || value.parse::<u64>().map_err(|_| format!("`{option}` needs a number, got `{value}`"));
        match option.as_str() {
            "--runs" => arguments.runs = number()? as usize,
            "--seed" => arguments.seed = Some(number()?),
            "--limit" => arguments.limit = number()? as usize,
            "--scenario" => arguments.scenario = Some(value.clone()),
            _ => return Err(format!("unknown option `{option}`\n{USAGE}")),
        }
    }

    Ok(arguments)
}

fn main() -> ExitCode {
    let raw: Vec<String> = std::env::args().skip(1).collect();
    let arguments = match parse_arguments(&raw) {
        Ok(a) => a,
        Err(message) => {
            eprintln!("{message}");
            return ExitCode::from(2);
        }
    };

    if arguments.command == "lsp" {
        if let Err(error) = lsp::serve() {
            eprintln!("error: {error}");
            return ExitCode::FAILURE;
        }

        return ExitCode::SUCCESS;
    }

    let mut map = SourceMap::default();
    let model = match load(Path::new(&arguments.file), &mut map) {
        Ok(model) => model,
        Err(diagnostics) => {
            report(&diagnostics, &map);
            return ExitCode::FAILURE;
        }
    };

    if arguments.command == "check" {
        let (diagnostics, summary) = check::check(&model);
        report(&diagnostics, &map);
        let reached = if summary.reached.is_empty() { "none".to_string() } else { summary.reached.join(", ") };
        println!("{} states, endings reached: {reached}", summary.states);
        return if diagnostics.iter().any(Diagnostic::is_error) { ExitCode::FAILURE } else { ExitCode::SUCCESS };
    }

    let scenario = match &arguments.scenario {
        Some(name) => match model.scenarios.iter().position(|s| s.name == *name) {
            Some(index) => index,
            None => {
                eprintln!("error: unknown scenario `{name}`");
                return ExitCode::from(2);
            }
        },
        None => 0,
    };

    match arguments.command.as_str() {
        "run" => {
            let seed = arguments
                .seed
                .unwrap_or_else(|| std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos() as u64));
            print!("{}", run::random(&model, scenario, arguments.runs, &mut run::Random::new(seed)));
            println!("seed: {seed}");
        }
        "play" => {
            if let Err(error) = run::play(&model, scenario, &mut std::io::stdin().lock(), &mut std::io::stdout()) {
                eprintln!("error: {error}");
                return ExitCode::FAILURE;
            }
        }
        _ => match run::dot(&model, arguments.limit) {
            Ok(text) => print!("{text}"),
            Err(message) => {
                eprintln!("error: {message}");
                return ExitCode::FAILURE;
            }
        },
    }

    ExitCode::SUCCESS
}

fn report(diagnostics: &[Diagnostic], map: &SourceMap) {
    for diagnostic in diagnostics {
        eprint!("{}", diagnostic.render(map));
    }
}

fn load(path: &Path, map: &mut SourceMap) -> Result<Model, Vec<Diagnostic>> {
    let loaded = load::load(path, map, &load::read_disk).map_err(|d| vec![d])?;
    ground::ground(&loaded.items)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::diagnostic::Level;

    fn model(source: &str) -> (SourceMap, Result<Model, Vec<Diagnostic>>) {
        let directory = std::env::temp_dir().join(format!("tapestry-test-{}-{:?}", std::process::id(), std::thread::current().id()));
        std::fs::create_dir_all(&directory).unwrap();
        let path = directory.join("main.tap");
        std::fs::write(&path, source).unwrap();
        let mut map = SourceMap::default();
        let model = load(&path, &mut map);
        (map, model)
    }

    fn run(source: &str) -> (Vec<Diagnostic>, Option<check::Summary>) {
        match model(source).1 {
            Ok(model) => {
                let (diagnostics, summary) = check::check(&model);
                (diagnostics, Some(summary))
            }
            Err(diagnostics) => (diagnostics, None),
        }
    }

    fn messages(source: &str) -> Vec<String> {
        run(source).0.iter().map(|d| d.message.clone()).collect()
    }

    fn has(messages: &[String], wanted: &str) -> bool {
        messages.iter().any(|m| m == wanted)
    }

    fn dead_end_trace(source: &str) -> String {
        let (diagnostics, _) = run(source);
        let dead = diagnostics.iter().find(|d| d.message.starts_with("dead end")).expect("dead end not reported");
        dead.notes[0].clone()
    }

    #[test]
    fn valid_story_has_no_diagnostics() {
        let source = "
            value 남은도선 0..2 = 2
            start 메가톤
            stage 메가톤 {
                rule 도선절단: 남은도선 > 0 -> 남은도선 -1
            }
            ending 폭탄해체: 남은도선 == 0
        ";
        let (diagnostics, summary) = run(source);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(summary.unwrap().reached, vec!["폭탄해체"]);
    }

    // Holloway (2016), section 6.3: the stash quest cannot be finished if Three Dog dies before you ask him.
    #[test]
    fn three_dog_stash_dead_end_is_found() {
        let source = "
            flag 메모획득 = false, 쓰리독사망 = false, 질문함 = false, 은닉처발견 = false
            start 황무지
            stage 황무지 {
                rule 메모줍기: not 메모획득 -> 메모획득
                rule 쓰리독살해: not 쓰리독사망 -> 쓰리독사망
                rule 쓰리독에게질문: 메모획득, not 쓰리독사망, not 질문함 -> 질문함
                rule 은닉처찾기: 질문함, not 은닉처발견 -> 은닉처발견
            }
            ending 은닉처완료: 은닉처발견
        ";
        let trace = dead_end_trace(source);
        assert!(trace.contains("황무지.쓰리독살해"), "{trace}");
    }

    // Holloway (2016), section 6.1: Tenpenny Tower and You Gotta Shoot 'em in the Head share Allistair Tenpenny.
    #[test]
    fn tenpenny_shared_character_dead_end_is_found() {
        let source = "
            flag 텐페니사망 = false, 타워완료 = false, 계약완료 = false
            start 수도황무지
            stage 수도황무지 {
                rule 구울입주협상: not 텐페니사망, not 타워완료 -> 타워완료
                rule 텐페니처형: not 텐페니사망, not 계약완료 -> 텐페니사망, 계약완료
            }
            ending 둘다완료: 타워완료, 계약완료
        ";
        let trace = dead_end_trace(source);
        assert_eq!(trace, "trace: start `수도황무지` -> 수도황무지.텐페니처형");
    }

    #[test]
    fn unreachable_ending_is_reported() {
        let source = "
            value 캡 0..5 = 0
            start 메가톤
            stage 메가톤 {
                rule 약탈: 캡 < 2 -> 캡 +1
            }
            ending 부자: 캡 >= 5
            ending 평범: 캡 < 5
        ";
        assert!(has(&messages(source), "ending `부자` is unreachable"));
    }

    #[test]
    fn out_of_range_effect_is_reported() {
        let source = "
            value 방사능 0..3 = 0
            start 메가톤
            stage 메가톤 {
                rule 오염수마시기: 방사능 >= 0 -> 방사능 +2
            }
            ending 끝: 방사능 >= 0
        ";
        assert!(has(&messages(source), "`방사능` goes out of range 0..3"));
    }

    #[test]
    fn never_firing_rule_is_a_warning() {
        let source = "
            value 캡 0..3 = 0
            start 황무지
            stage 황무지 {
                rule 불가능: 캡 > 3 -> 캡 = 0
            }
            ending 끝: 캡 == 0
        ";
        let (diagnostics, _) = run(source);
        assert!(diagnostics.iter().all(|d| !d.is_error()), "{diagnostics:?}");
        assert!(diagnostics.iter().any(|d| d.message == "rule `황무지.불가능` never fires"));
    }

    #[test]
    fn name_errors_are_collected() {
        let source = "
            flag 핍보이 = false
            start 없는장소
            stage 볼트101 {
                rule 가: 핍보이 >= 1 -> 모름 +1
            }
        ";
        let found = messages(source);
        assert!(has(&found, "`핍보이` is a flag and cannot be compared"), "{found:?}");
        assert!(has(&found, "unknown name `모름`"), "{found:?}");
        assert!(has(&found, "unknown stage `없는장소`"), "{found:?}");
    }

    #[test]
    fn parse_error_points_at_hangul_with_wide_carets() {
        let (map, model) = model("value 캡 0..3 = 0\nstage 메가톤 { 규칙 }");
        let diagnostics = model.unwrap_err();
        assert_eq!(diagnostics.len(), 1);
        let out = diagnostics[0].render(&map);
        assert!(out.contains("main.tap:2:13"), "{out}");
        assert!(out.contains(&format!("  | {}^^^^ here", " ".repeat(15))), "{out}");
    }

    #[test]
    fn keywords_are_contextual() {
        let source = "
            type value = stage, rule
            flag not = false, goto(value) = false
            value max 0..2 = 0
            value fired(value) 0..1 = 0
            define and: not not, max == 0
            start start
            stage start {
                rule rule max 1: and -> max +1, goto(stage), not not
                fallback rule fallback: fired(rule) == 0 -> goto end
            }
            stage end {
            }
            ending ending: max == 1, goto(stage)
            ending all:
            ending or: not
        ";

        // `ending all:` has no condition because the next line starts a declaration; both later endings are shadowed.
        let (diagnostics, summary) = run(source);
        let found: Vec<(Level, &str)> = diagnostics.iter().map(|d| (d.level, d.message.as_str())).collect();
        assert_eq!(
            found,
            vec![
                (Level::Error, "ending `all` is unreachable"),
                (Level::Hint, "ending `ending` always matches first"),
                (Level::Error, "ending `or` is unreachable"),
                (Level::Information, "its condition never holds when a play from `start` ends"),
            ]
        );
        assert_eq!(summary.unwrap().reached, vec!["ending"]);
    }

    #[test]
    fn stuck_on_range_is_not_an_endless_loop() {
        let source = "
            value 방사능 0..3 = 2
            start 메가톤
            stage 메가톤 {
                rule 노출: -> 방사능 +2
            }
            ending 끝: 방사능 == 3
        ";
        let found = messages(source);
        assert!(has(&found, "`방사능` goes out of range 0..3"), "{found:?}");
        assert!(!found.iter().any(|m| m.starts_with("endless loop")), "{found:?}");
    }

    #[test]
    fn grounded_instances_share_one_range_report() {
        let source = "
            type 동료 = 도그미트, 파우크스
            value 호감(동료) 0..1 = 0
            start 메가톤
            stage 메가톤 {
                rule 선물(x: 동료): -> 호감(x) +2
            }
            ending 끝:
        ";
        let found = messages(source);
        assert_eq!(found.iter().filter(|m| m.contains("goes out of range")).count(), 1, "{found:?}");
    }

    #[test]
    fn endless_loop_is_reported() {
        let source = "
            flag 방송중 = false
            start 갤럭시뉴스
            stage 갤럭시뉴스 {
                rule 켜기: not 방송중 -> 방송중
                rule 끄기: 방송중 -> not 방송중
            }
            ending 끝: 방송중
        ";
        let (diagnostics, _) = run(source);
        let endless = diagnostics.iter().find(|d| d.message.starts_with("endless loop")).expect("endless loop not reported");
        assert!(endless.notes[0].starts_with("trace: start `갤럭시뉴스`"), "{:?}", endless.notes);
    }

    #[test]
    fn loop_with_an_exit_is_fine() {
        let source = "
            flag 방송중 = false, 떠남 = false
            start 갤럭시뉴스
            stage 갤럭시뉴스 {
                rule 켜기: not 방송중, not 떠남 -> 방송중
                rule 끄기: 방송중, not 떠남 -> not 방송중
                rule 떠나기: not 떠남 -> 떠남
            }
            ending 끝: 떠남
        ";
        let (diagnostics, _) = run(source);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }

    #[test]
    fn invariant_violation_has_a_trace() {
        let source = "
            value 캡 0..5 = 0
            flag 노예상협력 = false
            start 파라다이스폴스
            stage 파라다이스폴스 {
                rule 노예상과거래: not 노예상협력 -> 노예상협력, 캡 +3
            }
            invariant 노예상이면_가난: not 노예상협력 or 캡 < 3
            ending 끝: 노예상협력
        ";
        let (diagnostics, _) = run(source);
        let violated = diagnostics.iter().find(|d| d.message == "invariant `노예상이면_가난` is violated").expect("not reported");
        assert!(violated.notes[0].contains("파라다이스폴스.노예상과거래"), "{:?}", violated.notes);
    }

    #[test]
    fn fallback_rule_moves_on_when_the_stage_is_done() {
        let source = "
            value 남은문 0..2 = 2
            start 볼트101
            stage 볼트101 {
                rule 문열기: 남은문 > 0 -> 남은문 -1
                fallback rule 탈출: -> goto 황무지
            }
            stage 황무지 {
            }
            ending 탈출성공: 남은문 == 0
        ";
        let (diagnostics, summary) = run(source);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(summary.unwrap().reached, vec!["탈출성공"]);
    }

    #[test]
    fn typed_rules_are_grounded_per_constant() {
        let source = "
            type 동료 = 도그미트, 파우크스
            value 호감(동료) 0..2 = 0
            flag 떠남(동료) = false
            value 남은날 0..4 = 4
            define 친함(x: 동료): 호감(x) >= 2
            start 황무지
            stage 황무지 {
                rule 돕기(x: 동료): 남은날 > 0, 호감(x) < 2, not 떠남(x) -> 남은날 -1, 호감(x) +1
                rule 내보내기(x: 동료, y: 동료): 남은날 > 0, x != y, 친함(y), not 떠남(x) -> 남은날 -1, 떠남(x), all(z: 동료) 호감(z) = 0
            }
            ending 모두동행: all(x: 동료) 친함(x)
            ending 누군가떠남: any(x: 동료) 떠남(x)
        ";
        let (diagnostics, summary) = run(source);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(summary.unwrap().reached, vec!["모두동행", "누군가떠남"]);
    }

    #[test]
    fn type_errors_are_reported() {
        let source = "
            type 동료 = 도그미트
            type 무기 = 누카런처
            flag 떠남(동료) = false
            start 황무지
            stage 황무지 {
                rule 가: not 떠남(누카런처) -> 떠남(도그미트, 도그미트)
            }
        ";
        let found = messages(source);
        assert!(has(&found, "`누카런처` is not a `동료`"), "{found:?}");
        assert!(has(&found, "`떠남` takes 1 argument(s), got 2"), "{found:?}");
    }

    #[test]
    fn recursive_definition_is_an_error() {
        let source = "
            define 선한카르마: 악한카르마
            define 악한카르마: 선한카르마
            start 황무지
            stage 황무지 {
            }
            ending 끝: 선한카르마
        ";
        assert!(has(&messages(source), "definition `선한카르마` refers to itself"));
    }

    #[test]
    fn max_limits_a_rule_and_fired_reads_it() {
        let source = "
            value 캡 0..9 = 0
            start 메가톤
            stage 메가톤 {
                rule 퀘스트보상 max 2: -> 캡 +1
            }
            ending 끝: fired(퀘스트보상) == 2, 캡 == 2
        ";
        let (diagnostics, summary) = run(source);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(summary.unwrap().reached, vec!["끝"]);
    }

    #[test]
    fn fired_needs_max() {
        let source = "
            start 메가톤
            stage 메가톤 {
                rule 퀘스트보상: -> goto 메가톤
            }
            ending 끝: fired(퀘스트보상) >= 1
        ";
        assert!(has(&messages(source), "rule `퀘스트보상` has no `max`, so `fired` cannot read it"));
    }

    #[test]
    fn scenario_dead_end_names_the_scenario() {
        let source = "
            value 캡 0..9 = 0
            start 메가톤
            stage 메가톤 {
                rule 약탈: 캡 < 3 -> 캡 +1
            }
            scenario 부자로시작: 캡 = 9
            ending 끝: 캡 == 3
        ";
        assert!(dead_end_trace(source).starts_with("trace: scenario `부자로시작`"));
    }

    #[test]
    fn include_splices_another_file() {
        let directory = std::env::temp_dir().join(format!("tapestry-include-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(directory.join("variables.tap"), "value 캡 0..3 = 0\n").unwrap();
        std::fs::write(directory.join("loop.tap"), "include \"loop.tap\"\n").unwrap();
        std::fs::write(directory.join("main.tap"), "include \"variables.tap\"\nstart 메가톤\nstage 메가톤 {\n rule 약탈: 캡 < 3 -> 캡 +1\n}\nending 끝: 캡 == 3\n").unwrap();
        let mut map = SourceMap::default();
        let model = load(&directory.join("main.tap"), &mut map).unwrap();
        assert!(check::check(&model).0.is_empty());

        let mut map = SourceMap::default();
        let errors = load(&directory.join("loop.tap"), &mut map).unwrap_err();
        assert!(errors[0].message.ends_with("includes itself"), "{}", errors[0].message);
    }

    #[test]
    fn a_file_included_twice_is_read_once() {
        let directory = std::env::temp_dir().join(format!("tapestry-diamond-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(directory.join("common.tap"), "value 캡 0..3 = 0\n").unwrap();
        std::fs::write(directory.join("a.tap"), "include \"common.tap\"\n").unwrap();
        std::fs::write(directory.join("b.tap"), "include \"common.tap\"\n").unwrap();
        std::fs::write(directory.join("main.tap"), "include \"a.tap\"\ninclude \"b.tap\"\nstart 메가톤\nstage 메가톤 {\n rule 약탈: 캡 < 3 -> 캡 +1\n}\nending 끝: 캡 == 3\n").unwrap();
        let mut map = SourceMap::default();
        let model = load(&directory.join("main.tap"), &mut map).unwrap();
        assert!(check::check(&model).0.is_empty());
    }

    #[test]
    fn missing_root_file_reports_without_panicking() {
        let mut map = SourceMap::default();
        let errors = load(Path::new("no-such-file.tap"), &mut map).unwrap_err();
        assert!(errors[0].render(&map).starts_with("error: cannot read `no-such-file.tap`"));
    }

    #[test]
    fn random_runs_are_reproducible() {
        let source = "
            flag 결정함 = false
            start 메가톤
            stage 메가톤 {
                rule 폭탄해체: not 결정함 -> 결정함, goto 메가톤보존
                rule 폭탄폭파: not 결정함 -> 결정함, goto 텐페니타워
            }
            stage 메가톤보존 {
            }
            stage 텐페니타워 {
            }
            ending 끝: 결정함
        ";
        let model = model(source).1.unwrap();
        let a = run::random(&model, 0, 200, &mut run::Random::new(7));
        let b = run::random(&model, 0, 200, &mut run::Random::new(7));
        assert_eq!(a, b);
        assert!(a.contains("100.00%  ending `끝` (200)"), "{a}");
    }

    #[test]
    fn play_follows_typed_choices() {
        let source = "
            value 캡 0..2 = 0
            start 메가톤
            stage 메가톤 {
                rule 약탈: 캡 < 2 -> 캡 +1
            }
            ending 끝: 캡 == 2
        ";
        let model = model(source).1.unwrap();
        let mut out = Vec::new();
        run::play(&model, 0, &mut "1\nu\n1\n1\n".as_bytes(), &mut out).unwrap();
        let text = String::from_utf8(out).unwrap();
        assert!(text.contains("ending `끝`"), "{text}");
    }

    #[test]
    fn dot_marks_endings() {
        let source = "
            start 볼트101
            stage 볼트101 {
            }
            ending 끝:
        ";
        let text = run::dot(&model(source).1.unwrap(), 100).unwrap();
        assert!(text.starts_with("digraph"), "{text}");
        assert!(text.contains("doublecircle"), "{text}");
    }

    #[test]
    fn declarations_need_a_start_value() {
        let found = messages("flag 핍보이\nstart 볼트101\nstage 볼트101 {\n}\n");
        assert!(has(&found, "start value of `핍보이` is required"), "{found:?}");
    }

    #[test]
    fn flags_can_start_true() {
        let source = "
            flag 텐페니생존 = true, 타워완료 = false
            start 텐페니타워
            stage 텐페니타워 {
                rule 구울입주협상: 텐페니생존, not 타워완료 -> 타워완료
            }
            ending 평화: 타워완료
        ";
        let (diagnostics, summary) = run(source);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(summary.unwrap().reached, vec!["평화"]);
    }

    #[test]
    fn values_compare_with_values_and_numbers() {
        let source = "
            number 월세 = 2
            number 최대 = 월세 * 0 + 9
            value 캡 0..9 = 5
            value 빚 0..9 = 1
            start 메가톤
            stage 메가톤 {
                rule 집세내기 max 1: 캡 >= 월세 + 빚 -> 캡 - 월세 - 빚, 빚 = 0
            }
            ending 끝: 캡 == 2, 빚 < 캡
        ";
        assert!(has(&messages(source), "expected a declaration, found `*`") || has(&messages(source), "unexpected character `*`"));

        let source = source.replace("number 최대 = 월세 * 0 + 9\n", "number 최대 = 월세 + 7\n").replace("value 캡 0..9 = 5", "value 캡 0..최대 = 5");
        let (diagnostics, summary) = run(&source);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(summary.unwrap().reached, vec!["끝"]);
    }

    #[test]
    fn count_and_sum_aggregate_over_a_type() {
        let source = "
            type 동료 = 도그미트, 파우크스, 찰리
            flag 떠남(동료) = false
            value 호감(동료) 0..2 = 0
            start 황무지
            stage 황무지 {
                rule 돕기(x: 동료): not 떠남(x), 호감(x) < 2, sum(y: 동료) 호감(y) < 3 -> 호감(x) + 1
                rule 다툼(x: 동료) max 1: count(y: 동료) 떠남(y) < 2 -> 떠남(x)
            }
            ending 둘이떠남: count(x: 동료) 떠남(x) == 2, sum(x: 동료) 호감(x) >= 3
            ending 그외: 1 == 1
        ";
        let (diagnostics, summary) = run(source);
        assert!(diagnostics.iter().all(|d| !d.is_error()), "{diagnostics:?}");
        assert!(summary.unwrap().reached.contains(&"둘이떠남".to_string()));
    }

    #[test]
    fn clamp_stops_at_the_bound() {
        let source = "
            value 방사능 0..3 = 2 clamp
            start 메가톤
            stage 메가톤 {
                rule 노출 max 1: -> 방사능 + 5
            }
            ending 끝: 방사능 == 3
        ";
        let (diagnostics, summary) = run(source);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(summary.unwrap().reached, vec!["끝"]);
    }

    #[test]
    fn stage_conditions_test_the_current_stage() {
        let source = "
            value 캡 0..9 = 0
            start 볼트101
            stage 볼트101 {
                fallback rule 탈출: -> goto 황무지
            }
            stage 황무지 {
                rule 약탈 max 1: -> 캡 + 3
            }
            invariant 볼트에서는_빈손: stage != 볼트101 or 캡 == 0
            invariant 황무지에서는_부자: stage == 볼트101 or 캡 > 0
            ending 끝: 캡 == 3
        ";
        let (diagnostics, _) = run(source);
        let found: Vec<&str> = diagnostics.iter().map(|d| d.message.as_str()).collect();
        assert_eq!(found, vec!["invariant `황무지에서는_부자` is violated"]);
    }

    #[test]
    fn conditional_effects_pick_a_branch() {
        let source = "
            value 캡 0..9 = 0
            flag 빚짐 = false, 정산 = false
            start 메가톤
            stage 메가톤 {
                offer rule 약탈: -> 캡 + 5
                fallback rule 집세: not 정산 -> 정산, if 캡 >= 3 { 캡 - 3 } else { 빚짐 }
            }
            ending 갚음: 정산, not 빚짐, 캡 == 2
            ending 못갚음: 정산, 빚짐, 캡 == 0
        ";
        let (diagnostics, summary) = run(source);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(summary.unwrap().reached, vec!["갚음", "못갚음"]);
    }

    #[test]
    fn offers_can_be_accepted_or_declined_once() {
        let source = "
            value 캡 0..9 = 0
            start 파라다이스폴스
            stage 파라다이스폴스 {
                offer rule 노예상과거래: -> 캡 + 5
            }
            ending 거래함: fired(노예상과거래) == 1, 캡 == 5
            ending 거절함: 캡 == 0
        ";
        let (diagnostics, summary) = run(source);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(summary.unwrap().reached, vec!["거래함", "거절함"]);
    }

    #[test]
    fn weights_bias_random_plays() {
        let source = "
            flag 결정함 = false
            start 메가톤
            stage 메가톤 {
                rule 폭탄해체 weight 3: not 결정함 -> 결정함, goto 메가톤보존
                rule 폭탄폭파: not 결정함 -> 결정함, goto 텐페니타워
            }
            stage 메가톤보존 {
            }
            stage 텐페니타워 {
            }
            ending 보존: stage == 메가톤보존
            ending 폭파: stage == 텐페니타워
        ";
        let model = model(source).1.unwrap();
        let report = run::random(&model, 0, 4000, &mut run::Random::new(11));
        let share = |name: &str| -> f64 {
            let line = report.lines().find(|l| l.contains(&format!("`{name}`"))).unwrap();
            line.trim().split('%').next().unwrap().trim().parse().unwrap()
        };

        assert!((share("보존") - 75.0).abs() < 3.0, "{report}");
    }

    #[test]
    fn unreachable_ending_parts_are_explained() {
        let source = "
            value 캡 0..9 = 0
            flag 방사능 = false
            start 메가톤
            stage 메가톤 {
                rule 약탈 max 2: -> 캡 + 3
            }
            ending 부자: 캡 >= 9, not 방사능
            ending 평범:
        ";
        let (diagnostics, _) = run(source);
        let information = diagnostics.iter().find(|d| d.level == Level::Information).expect("no explanation");
        assert_eq!(information.message, "this part never holds when a play from `start` ends");
        let (map, _) = model(source);
        assert!(information.render(&map).contains("ending 부자: 캡 >= 9"), "{}", information.render(&map));
    }

    #[test]
    fn command_line_arguments_parse() {
        let raw: Vec<String> = ["run", "a.tap", "--runs", "5", "--seed", "3", "--scenario", "c"].iter().map(|s| s.to_string()).collect();
        let a = parse_arguments(&raw).unwrap();
        assert_eq!((a.command.as_str(), a.file.as_str(), a.runs, a.seed, a.scenario.as_deref()), ("run", "a.tap", 5, Some(3), Some("c")));
        assert_eq!(parse_arguments(&["x.tap".to_string()]).unwrap().command, "check");
    }
}