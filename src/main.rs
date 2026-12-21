mod check;
mod diagnostic;
mod ground;
mod lexer;
mod model;
mod parse;
mod run;

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use diagnostic::{Diagnostic, SourceMap};
use model::Model;
use parse::{Item, Span};

const USAGE: &str = "usage:
  tapestry [check] <file.tap>
  tapestry run <file.tap> [--runs N] [--seed SEED] [--scenario NAME]
  tapestry play <file.tap> [--scenario NAME]
  tapestry dot <file.tap> [--limit STATES]";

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
    let mut items = Vec::new();
    load_file(path, None, map, &mut Vec::new(), &mut items).map_err(|d| vec![d])?;
    ground::ground(&items)
}

// Reads one file and splices its `include`s in place, so declaration order is kept.
fn load_file(path: &Path, from: Option<Span>, map: &mut SourceMap, stack: &mut Vec<PathBuf>, items: &mut Vec<Item>) -> Result<(), Diagnostic> {
    let at = from.unwrap_or(0..0);
    let raw = std::fs::read_to_string(path).map_err(|error| Diagnostic::error(format!("cannot read `{}`: {error}", path.display()), at.clone(), "here"))?;
    let canonical = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    if stack.contains(&canonical) {
        return Err(Diagnostic::error(format!("`{}` includes itself", path.display()), at, "include cycle"));
    }

    // Notepad saves UTF-8 with a byte order mark.
    let text = raw.strip_prefix('\u{feff}').unwrap_or(&raw).to_string();
    let base = map.add(path.display().to_string(), text.clone());
    let parsed = parse::parse(lexer::tokenize(&text, base)?)?;
    stack.push(canonical);
    for item in parsed {
        if let Item::Include(relative, span) = item {
            let next = path.parent().unwrap_or(Path::new(".")).join(relative);
            load_file(&next, Some(span), map, stack, items)?;
            continue;
        }

        items.push(item);
    }

    stack.pop();
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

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
            flag 메모획득, 쓰리독사망, 질문함, 은닉처발견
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
            flag 텐페니사망, 타워완료, 계약완료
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
            value 캡 0..5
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
            value 방사능 0..3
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
            value 캡 0..3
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
            flag 핍보이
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
        let (map, model) = model("value 캡 0..3\nstage 메가톤 { 규칙 }");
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
            flag not, goto(value)
            value max 0..2
            value fired(value) 0..1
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
        let found: Vec<&str> = diagnostics.iter().map(|d| d.message.as_str()).collect();
        assert_eq!(found, vec!["ending `all` is unreachable", "ending `or` is unreachable"]);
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
            value 호감(동료) 0..1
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
            flag 방송중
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
            flag 방송중, 떠남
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
            value 캡 0..5
            flag 노예상협력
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
            value 호감(동료) 0..2
            flag 떠남(동료)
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
            flag 떠남(동료)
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
            value 캡 0..9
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
            value 캡 0..9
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
        std::fs::write(directory.join("variables.tap"), "value 캡 0..3\n").unwrap();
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
    fn missing_root_file_reports_without_panicking() {
        let mut map = SourceMap::default();
        let errors = load(Path::new("no-such-file.tap"), &mut map).unwrap_err();
        assert!(errors[0].render(&map).starts_with("error: cannot read `no-such-file.tap`"));
    }

    #[test]
    fn random_runs_are_reproducible() {
        let source = "
            flag 결정함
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
            value 캡 0..2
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
    fn command_line_arguments_parse() {
        let raw: Vec<String> = ["run", "a.tap", "--runs", "5", "--seed", "3", "--scenario", "c"].iter().map(|s| s.to_string()).collect();
        let a = parse_arguments(&raw).unwrap();
        assert_eq!((a.command.as_str(), a.file.as_str(), a.runs, a.seed, a.scenario.as_deref()), ("run", "a.tap", 5, Some(3), Some("c")));
        assert_eq!(parse_arguments(&["x.tap".to_string()]).unwrap().command, "check");
    }
}