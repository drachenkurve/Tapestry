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
mod search;
mod store;
#[cfg(test)]
mod tests;

use std::io::Write;
use std::path::Path;
use std::process::ExitCode;

use diagnostic::{Diagnostic, SourceMap};
use model::Model;

const USAGE: &str = "usage:
  tapestry [check] <file.tap> [--threads N]
  tapestry run <file.tap> [--runs N] [--seed SEED] [--checkpoint NAME]
  tapestry play <file.tap> [--checkpoint NAME]
  tapestry dot <file.tap> [--limit STATES]
  tapestry lsp";

struct Arguments {
    command: String,
    file: String,
    runs: usize,
    seed: Option<u64>,
    checkpoint: Option<String>,
    limit: usize,
    threads: usize,
}

fn parse_arguments(raw: &[String]) -> Result<Arguments, String> {
    let mut words = raw.iter();
    let first = words.next().ok_or(USAGE)?;
    if first == "lsp" {
        return Ok(Arguments { command: first.clone(), file: String::new(), runs: 0, seed: None, checkpoint: None, limit: 0, threads: 0 });
    }

    let (command, file) = if ["check", "run", "play", "dot"].contains(&first.as_str()) {
        (first.clone(), words.next().ok_or(USAGE)?.clone())
    } else {
        ("check".to_string(), first.clone())
    };

    let mut arguments = Arguments { command, file, runs: 1000, seed: None, checkpoint: None, limit: 5000, threads: search::default_threads() };
    while let Some(option) = words.next() {
        let value = words.next().ok_or_else(|| format!("`{option}` needs a value"))?;
        let number = || value.parse::<u64>().map_err(|_| format!("`{option}` needs a number, got `{value}`"));
        match option.as_str() {
            "--runs" => arguments.runs = number()? as usize,
            "--seed" => arguments.seed = Some(number()?),
            "--limit" => arguments.limit = number()? as usize,
            "--threads" => match number()? as usize {
                0 => return Err("`--threads` must be at least 1".to_string()),
                threads => arguments.threads = threads,
            },
            "--checkpoint" => arguments.checkpoint = Some(value.clone()),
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
        let (diagnostics, summary) = check::check(&model, arguments.threads);
        report(&diagnostics, &map);
        let counted: Vec<String> = summary.reached.iter().zip(&summary.end_states).map(|(name, count)| format!("{name} ({count})")).collect();
        let reached = if counted.is_empty() { "none".to_string() } else { counted.join(", ") };
        println!("{} states, endings reached: {reached}", summary.states);
        return if diagnostics.iter().any(Diagnostic::is_error) { ExitCode::FAILURE } else { ExitCode::SUCCESS };
    }

    let checkpoint = match &arguments.checkpoint {
        Some(name) => match model.checkpoints.iter().position(|s| s.name == *name) {
            Some(index) => index,
            None => {
                eprintln!("error: unknown checkpoint `{name}`");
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
            let report = run::random(&model, checkpoint, arguments.runs, &mut run::Random::new(seed));
            return print(&format!("{report}seed: {seed}\n"));
        }
        "play" => {
            if let Err(error) = run::play(&model, checkpoint, &mut std::io::stdin().lock(), &mut std::io::stdout()) {
                eprintln!("error: {error}");
                return ExitCode::FAILURE;
            }
        }
        _ => match run::dot(&model, arguments.limit) {
            Ok(text) => return print(&text),
            Err(message) => {
                eprintln!("error: {message}");
                return ExitCode::FAILURE;
            }
        },
    }

    ExitCode::SUCCESS
}

// A reader that stops early, such as `| head`, is not an error; a full disk is.
fn print(text: &str) -> ExitCode {
    let mut out = std::io::stdout().lock();
    match out.write_all(text.as_bytes()).and_then(|()| out.flush()) {
        Err(error) if error.kind() != std::io::ErrorKind::BrokenPipe => {
            eprintln!("error: cannot write the output: {error}");
            ExitCode::FAILURE
        }
        _ => ExitCode::SUCCESS,
    }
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
