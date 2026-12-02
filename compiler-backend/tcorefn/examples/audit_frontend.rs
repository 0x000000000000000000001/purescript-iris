use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;
use std::time::Instant;

use building::{
    DiskObservation, FileLifecycle, LifecycleEvent, QueryEngine, SourceEvent, SourceUnitKey,
};
use files::FileId;
use iris_diagnostics::{DiagnosticsContext, Severity, ToDiagnostics, format_rich_with_path};
use itertools::Itertools;
use line_index::LineIndex;
use prim_constants::MODULE_MAP;
use rayon::prelude::*;
use sugar::OperatorChainError;
use tempfile::TempDir;
use url::Url;

fn collect_paths(args: &[String]) -> Result<Vec<PathBuf>, String> {
    let mut paths = Vec::new();
    for arg in args {
        if let Some(list_path) = arg.strip_prefix('@') {
            let content = fs::read_to_string(list_path)
                .map_err(|error| format!("failed to read {list_path}: {error}"))?;
            for line in content.lines() {
                let trimmed = line.trim();
                if !trimmed.is_empty() {
                    paths.push(PathBuf::from(trimmed));
                }
            }
        } else {
            paths.push(PathBuf::from(arg));
        }
    }
    Ok(paths)
}

fn file_url(path: &Path) -> Result<String, String> {
    let canonical = fs::canonicalize(path)
        .map_err(|error| format!("failed to canonicalize {}: {error}", path.display()))?;
    Url::from_file_path(&canonical)
        .map(|url| url.to_string())
        .map_err(|()| format!("failed to convert {} to URL", canonical.display()))
}

fn collect_frontend_diagnostics(
    engine: &QueryEngine,
    file_id: FileId,
) -> Result<(Arc<str>, Vec<iris_diagnostics::Diagnostic>), String> {
    let content = engine.content(file_id).map_err(|error| format!("{error:?}"))?;
    let (parsed, parse_errors) = engine.parsed(file_id).map_err(|error| format!("{error:?}"))?;
    let root = parsed.syntax_node();
    let stabilized = engine.stabilized(file_id).map_err(|error| format!("{error:?}"))?;
    let indexed = engine.indexed(file_id).map_err(|error| format!("{error:?}"))?;
    let resolved = engine.resolved(file_id).map_err(|error| format!("{error:?}"))?;
    let lowered = engine.lowered(file_id).map_err(|error| format!("{error:?}"))?;
    let grouped = engine.grouped(file_id).map_err(|error| format!("{error:?}"))?;
    let bracketed = engine.bracketed(file_id).map_err(|error| format!("{error:?}"))?;
    let checked = engine.checked(file_id).map_err(|error| format!("{error:?}"))?;

    let context = DiagnosticsContext::new(
        engine,
        &content,
        &root,
        &stabilized,
        &indexed,
        &lowered,
        &checked,
    );

    let mut diagnostics = Vec::new();
    for error in &indexed.errors {
        diagnostics.extend(error.to_diagnostics(&context).map_err(|error| format!("{error:?}"))?);
    }
    for error in parse_errors.iter() {
        diagnostics.extend(error.to_diagnostics(&context).map_err(|error| format!("{error:?}"))?);
    }
    for error in &lowered.errors {
        diagnostics.extend(error.to_diagnostics(&context).map_err(|error| format!("{error:?}"))?);
    }
    for error in &grouped.cycle_errors {
        diagnostics.extend(error.to_diagnostics(&context).map_err(|error| format!("{error:?}"))?);
    }
    let bracketing_errors = bracketed.errors().sorted_by_key(|error| match error {
        OperatorChainError::Term(error) => error.operator.id.into_raw(),
        OperatorChainError::Type(error) => error.operator.id.into_raw(),
    });
    for error in bracketing_errors {
        diagnostics.extend(error.to_diagnostics(&context).map_err(|error| format!("{error:?}"))?);
    }
    for error in &resolved.errors {
        diagnostics.extend(error.to_diagnostics(&context).map_err(|error| format!("{error:?}"))?);
    }
    for error in &checked.errors {
        diagnostics.extend(error.to_diagnostics(&context).map_err(|error| format!("{error:?}"))?);
    }

    Ok((content, diagnostics))
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        eprintln!("usage: audit_frontend [@file-list | file.purs ...]");
        return ExitCode::FAILURE;
    }

    let paths = match collect_paths(&args) {
        Ok(paths) => paths,
        Err(error) => {
            eprintln!("{error}");
            return ExitCode::FAILURE;
        }
    };

    let started = Instant::now();
    let prim_dir = TempDir::new().expect("failed to create temp dir for Prim");
    let engine = QueryEngine::default();
    let mut files = FileLifecycle::<(), ()>::default();

    for (name, content) in MODULE_MAP {
        let path = prim_dir.path().join(format!("{name}.purs"));
        fs::write(&path, content).expect("failed to materialize Prim module");
        let source = Url::from_file_path(&path).unwrap().to_string();
        let foreign = Url::from_file_path(path.with_extension("js")).unwrap().to_string();
        let event = LifecycleEvent::Source {
            unit: SourceUnitKey::new(source, foreign),
            event: SourceEvent::DiskObserved {
                disk: DiskObservation::Found(Arc::from(*content)),
                metadata: (),
            },
        };
        let change = files.apply(&engine, event);
        let id = change.changed_sources().next().unwrap();
        engine.insert_module_file(name, id);
    }

    let read_results: Result<Vec<(PathBuf, SourceUnitKey, Arc<str>)>, String> = paths
        .par_iter()
        .map(|path| {
            let source_url = file_url(path)?;
            let foreign_url = format!("{}.js", source_url.trim_end_matches(".purs"));
            let content = fs::read_to_string(path)
                .map_err(|error| format!("failed to read {}: {error}", path.display()))?;
            Ok((path.clone(), SourceUnitKey::new(source_url, foreign_url), Arc::from(content)))
        })
        .collect();

    let units = match read_results {
        Ok(units) => units,
        Err(error) => {
            eprintln!("{error}");
            return ExitCode::FAILURE;
        }
    };

    let events = units.iter().map(|(_, unit, content)| LifecycleEvent::Source {
        unit: SourceUnitKey::clone(unit),
        event: SourceEvent::DiskObserved {
            disk: DiskObservation::Found(Arc::clone(content)),
            metadata: (),
        },
    });
    files.apply_all(&engine, events);

    let mut file_entries: Vec<(FileId, PathBuf)> = Vec::with_capacity(units.len());
    for (path, unit, _) in &units {
        let file_id = files.source_id(unit.source()).expect("missing file_id");
        let snapshot = engine.snapshot();
        let content = snapshot.content(file_id).expect("missing content");
        let (parsed, _) = snapshot.parsed(file_id).expect("missing parsed");
        if let Some(module_name) = parsed.module_name(&content) {
            engine.insert_module_file(module_name.as_str(), file_id);
        }
        file_entries.push((file_id, path.clone()));
    }

    let load_elapsed = started.elapsed();
    let check_started = Instant::now();

    let results: Vec<(PathBuf, Result<checking::FrontendErrorCounts, String>, Option<(Arc<str>, Vec<iris_diagnostics::Diagnostic>)>)> =
        file_entries
            .par_iter()
            .map_init(
                || engine.snapshot(),
                |snapshot, (file_id, path)| {
                    let counts = checking::count_frontend_errors(snapshot, *file_id);
                    match counts {
                        Ok(counts) => {
                            if counts.has_errors() {
                                let rendered = collect_frontend_diagnostics(snapshot, *file_id).ok();
                                (path.clone(), Ok(counts), rendered)
                            } else {
                                (path.clone(), Ok(counts), None)
                            }
                        }
                        Err(error) => (path.clone(), Err(format!("{error:?}")), None),
                    }
                },
            )
            .collect();

    let check_elapsed = check_started.elapsed();
    let total_elapsed = started.elapsed();

    let mut error_files = 0usize;
    let mut total_errors = 0usize;
    let mut parse_errors = 0usize;
    let mut indexing_errors = 0usize;
    let mut resolving_errors = 0usize;
    let mut lowering_errors = 0usize;
    let mut cycle_errors = 0usize;
    let mut bracketing_errors = 0usize;
    let mut checking_errors = 0usize;
    let mut query_errors = 0usize;
    let mut printed = 0usize;

    for (path, counts, rendered) in &results {
        match counts {
            Ok(counts) => {
                if counts.has_errors() {
                    error_files += 1;
                    parse_errors += counts.source.parse;
                    indexing_errors += counts.source.indexing;
                    resolving_errors += counts.source.resolving;
                    lowering_errors += counts.source.lowering;
                    cycle_errors += counts.source.cycle;
                    bracketing_errors += counts.source.bracketing;
                    checking_errors += counts.checking;
                    let file_total = counts.source.parse
                        + counts.source.indexing
                        + counts.source.resolving
                        + counts.source.lowering
                        + counts.source.cycle
                        + counts.source.bracketing
                        + counts.checking;
                    total_errors += file_total;
                    if printed < 30 {
                        printed += 1;
                        eprintln!(
                            "--- ERROR FILE #{printed}: {} (parse={}, idx={}, res={}, low={}, cyc={}, brk={}, chk={}) ---",
                            path.display(),
                            counts.source.parse,
                            counts.source.indexing,
                            counts.source.resolving,
                            counts.source.lowering,
                            counts.source.cycle,
                            counts.source.bracketing,
                            counts.checking,
                        );
                        if let Some((content, diagnostics)) = rendered {
                            let errors: Vec<_> = diagnostics
                                .iter()
                                .filter(|diagnostic| diagnostic.severity == Severity::Error)
                                .cloned()
                                .collect();
                            let line_index = LineIndex::new(content);
                            eprint!(
                                "{}",
                                format_rich_with_path(
                                    &errors,
                                    content,
                                    &line_index,
                                    &path.to_string_lossy(),
                                    false,
                                )
                            );
                        }
                    }
                }
            }
            Err(error) => {
                error_files += 1;
                query_errors += 1;
                if printed < 30 {
                    printed += 1;
                    eprintln!("--- QUERY ERROR #{printed}: {}: {error} ---", path.display());
                }
            }
        }
    }

    println!(
        "SUMMARY: modules={} ok={} err_files={} total_errors={} (parse={}, idx={}, res={}, low={}, cyc={}, brk={}, chk={}, query={}) load={:.3}s check={:.3}s total={:.3}s",
        file_entries.len(),
        file_entries.len() - error_files,
        error_files,
        total_errors,
        parse_errors,
        indexing_errors,
        resolving_errors,
        lowering_errors,
        cycle_errors,
        bracketing_errors,
        checking_errors,
        query_errors,
        load_elapsed.as_secs_f64(),
        check_elapsed.as_secs_f64(),
        total_elapsed.as_secs_f64(),
    );

    if error_files == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
