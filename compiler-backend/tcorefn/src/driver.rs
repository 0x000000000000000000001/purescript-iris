use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ffi::OsString;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;
use std::time::UNIX_EPOCH;

use building::{
    DiskObservation, FileLifecycle, LifecycleEvent, QueryEngine, SourceEvent, SourceUnitKey,
};
use files::FileId;
use iris_diagnostics::{DiagnosticsContext, Severity, ToDiagnostics, format_rich_with_path};
use itertools::Itertools;
use line_index::LineIndex;
use prim_constants::MODULE_MAP;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use serde_json::json;
use sugar::OperatorChainError;
use tempfile::TempDir;
use url::Url;

use crate::convert::convert_module;
use crate::passes::optimize_and_annotate_module;
use crate::to_json::module_to_json_string;

const DEFAULT_BUILT_WITH: &str = "0.15.17";
const CACHE_SCHEMA_VERSION: u32 = 1;
const CACHE_FILE_NAME: &str = ".iris-tcorefn-cache.json";
const WORKER_STACK_BYTES: usize = 32 * 1024 * 1024;

#[derive(Debug, Clone)]
pub struct CompileOptions {
    pub output: PathBuf,
    pub inputs: Vec<String>,
    pub exclude_patterns: Vec<String>,
    pub json_errors: bool,
    pub built_with: String,
}

#[derive(Debug, Clone, Copy, Default)]
pub struct CompileStats {
    pub total_modules: usize,
    pub cached_modules: usize,
    pub compiled_modules: usize,
    pub written_modules: usize,
}

pub enum PursCommand {
    Version,
    Help,
    Compile(CompileOptions),
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
struct CacheDisk {
    schema: u32,
    fingerprint: String,
    entries: BTreeMap<String, CacheEntry>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct CacheEntry {
    module_name: String,
    content_hash: String,
    imports: Vec<String>,
    transitive_hash: String,
    output_len: u64,
    output_mtime_ns: u128,
}

struct SourceFile {
    display_path: String,
    canonical: PathBuf,
    content: Arc<str>,
    content_hash: String,
    module_name: Option<String>,
    imports: Vec<String>,
}

struct CompiledModule {
    source_index: usize,
    module_name: String,
    written: bool,
    output_len: u64,
    output_mtime_ns: u128,
}

struct ModuleFailure {
    path: String,
    rendered: String,
    json_entries: Vec<serde_json::Value>,
}

pub fn run_purs_compat_cli(args: &[OsString]) -> i32 {
    match parse_purs_args(args) {
        Ok(PursCommand::Version) => {
            println!("{DEFAULT_BUILT_WITH}");
            0
        }
        Ok(PursCommand::Help) => {
            println!("iris tcorefn --version");
            println!("iris tcorefn compile [-o|--output DIR] [--codegen TARGETS] [--exclude-files GLOB] [--json-errors] [FILES/GLOBS...]");
            0
        }
        Ok(PursCommand::Compile(options)) => match compile_tcorefn(&options) {
            Ok(_) => 0,
            Err(code) => code,
        },
        Err(message) => {
            eprintln!("iris tcorefn: {message}");
            2
        }
    }
}

pub fn parse_purs_args(args: &[OsString]) -> Result<PursCommand, String> {
    if args.is_empty() {
        return Ok(PursCommand::Help);
    }

    let mut strs = Vec::with_capacity(args.len());
    for arg in args {
        strs.push(arg.to_string_lossy().into_owned());
    }

    if strs.len() == 1 && (strs[0] == "--version" || strs[0] == "-V") {
        return Ok(PursCommand::Version);
    }
    if strs.len() == 1 && (strs[0] == "--help" || strs[0] == "-h") {
        return Ok(PursCommand::Help);
    }

    let mut idx = 0usize;
    if strs[0] == "compile" {
        idx = 1;
    }

    let mut output = PathBuf::from("output");
    let mut inputs = Vec::new();
    let mut exclude_patterns = Vec::new();
    let mut json_errors = false;

    while idx < strs.len() {
        let arg = &strs[idx];
        match arg.as_str() {
            "--version" | "-V" if idx == 0 => return Ok(PursCommand::Version),
            "--help" | "-h" => return Ok(PursCommand::Help),
            "-o" | "--output" => {
                idx += 1;
                let value = strs.get(idx).ok_or_else(|| format!("missing argument for {arg}"))?;
                output = PathBuf::from(value);
            }
            "-g" | "--codegen" => {
                idx += 1;
                if idx >= strs.len() {
                    return Err(format!("missing argument for {arg}"));
                }
            }
            "--exclude-files" => {
                idx += 1;
                let value = strs.get(idx).ok_or_else(|| format!("missing argument for {arg}"))?;
                exclude_patterns.push(value.clone());
            }
            "--censor-codes" | "--stat-verbosity" | "--source-maps" => {
                idx += 1;
                if idx >= strs.len() {
                    return Err(format!("missing argument for {arg}"));
                }
            }
            "--json-errors" => {
                json_errors = true;
            }
            "--no-prefix"
            | "-p"
            | "--comments"
            | "-c"
            | "--verbose-errors"
            | "-v"
            | "--dump-corefn"
            | "--no-tco"
            | "--no-magic-do"
            | "--no-opts"
            | "--strict"
            | "--stash" => {}
            "--" => {
                idx += 1;
                while idx < strs.len() {
                    inputs.push(strs[idx].clone());
                    idx += 1;
                }
                break;
            }
            other => {
                if let Some(val) = other.strip_prefix("--output=") {
                    output = PathBuf::from(val);
                } else if other.starts_with("--codegen=")
                    || other.starts_with("--censor-codes=")
                    || other.starts_with("--stat-verbosity=")
                {
                } else if let Some(val) = other.strip_prefix("--exclude-files=") {
                    exclude_patterns.push(val.to_owned());
                } else if other.starts_with('-') {
                    return Err(format!("unknown flag: {other}"));
                } else {
                    inputs.push(other.to_owned());
                }
            }
        }
        idx += 1;
    }

    Ok(PursCommand::Compile(CompileOptions {
        output,
        inputs,
        exclude_patterns,
        json_errors,
        built_with: DEFAULT_BUILT_WITH.to_owned(),
    }))
}

pub fn compile_tcorefn(options: &CompileOptions) -> Result<CompileStats, i32> {
    let pool = rayon::ThreadPoolBuilder::new()
        .stack_size(WORKER_STACK_BYTES)
        .build()
        .map_err(|error| {
            emit_fatal(options.json_errors, &format!("failed to create worker pool: {error}"));
            1
        })?;

    pool.install(|| compile_tcorefn_inner(options))
}

fn compile_tcorefn_inner(options: &CompileOptions) -> Result<CompileStats, i32> {
    let matched_paths = match expand_input_paths(&options.inputs, &options.exclude_patterns) {
        Ok(paths) => paths,
        Err(error) => {
            emit_fatal(options.json_errors, &error);
            return Err(1);
        }
    };

    if matched_paths.is_empty() {
        if options.json_errors {
            println!("{{\"warnings\":[],\"errors\":[]}}");
        }
        return Ok(CompileStats::default());
    }

    let fingerprint = build_fingerprint(&options.built_with);
    let cache_path = options.output.join(CACHE_FILE_NAME);
    let prev_cache = load_cache(&cache_path, &fingerprint);

    let read_results: Result<Vec<SourceFile>, String> = matched_paths
        .par_iter()
        .map(|(display_path, path, canonical)| {
            let content = fs::read_to_string(path)
                .map_err(|error| format!("failed to read {}: {error}", path.display()))?;
            let content_hash = hash_source(display_path, &content, &fingerprint);
            let cached = prev_cache.entries.get(display_path).filter(|e| e.content_hash == content_hash);
            let (module_name, imports) = match cached {
                Some(entry) => (Some(entry.module_name.clone()), entry.imports.clone()),
                None => parse_module_header(&content),
            };
            Ok(SourceFile {
                display_path: display_path.clone(),
                canonical: canonical.clone(),
                content: Arc::from(content),
                content_hash,
                module_name,
                imports,
            })
        })
        .collect();

    let sources = match read_results {
        Ok(sources) => sources,
        Err(error) => {
            emit_fatal(options.json_errors, &error);
            return Err(1);
        }
    };

    let mut module_to_index: FxHashMap<String, usize> = FxHashMap::default();
    let mut duplicate_errors = Vec::new();
    for (idx, src) in sources.iter().enumerate() {
        if let Some(name) = &src.module_name {
            if let Some(&first_idx) = module_to_index.get(name) {
                duplicate_errors.push(format!(
                    "Duplicate module {name} in {} and {}",
                    sources[first_idx].display_path, src.display_path
                ));
            } else {
                module_to_index.insert(name.clone(), idx);
            }
        }
    }
    if !duplicate_errors.is_empty() {
        emit_fatal(options.json_errors, &duplicate_errors.join("\n"));
        return Err(1);
    }

    let transitive_hashes = compute_transitive_hashes(&sources, &module_to_index);

    let mut dirty_indices = Vec::new();
    let mut new_cache_entries: BTreeMap<String, CacheEntry> = BTreeMap::new();

    for (idx, src) in sources.iter().enumerate() {
        let Some(mod_name) = &src.module_name else {
            dirty_indices.push(idx);
            continue;
        };
        let thash = &transitive_hashes[idx];
        let out_path = options.output.join(mod_name).join("corefn.json");
        let is_fresh = prev_cache.entries.get(&src.display_path).is_some_and(|entry| {
            entry.module_name == *mod_name
                && entry.transitive_hash == *thash
                && stat_matches(&out_path, entry.output_len, entry.output_mtime_ns)
        });
        if is_fresh {
            if let Some(entry) = prev_cache.entries.get(&src.display_path) {
                new_cache_entries.insert(src.display_path.clone(), entry.clone());
            }
        } else {
            dirty_indices.push(idx);
        }
    }

    let total_modules = sources.len();
    let cached_modules = total_modules - dirty_indices.len();

    if dirty_indices.is_empty() {
        let _ = save_cache(
            &cache_path,
            &CacheDisk { schema: CACHE_SCHEMA_VERSION, fingerprint, entries: new_cache_entries },
        );
        if options.json_errors {
            println!("{{\"warnings\":[],\"errors\":[]}}");
        }
        return Ok(CompileStats {
            total_modules,
            cached_modules,
            compiled_modules: 0,
            written_modules: 0,
        });
    }

    let needed_indices = collect_import_closure(&dirty_indices, &sources, &module_to_index);

    let prim_dir = TempDir::new().map_err(|error| {
        emit_fatal(options.json_errors, &format!("failed to create temp dir: {error}"));
        1
    })?;

    let engine = QueryEngine::default();
    let mut lifecycle = FileLifecycle::<(), ()>::default();

    for (name, content) in MODULE_MAP {
        let path = prim_dir.path().join(format!("{name}.purs"));
        if let Err(error) = fs::write(&path, content) {
            emit_fatal(options.json_errors, &format!("failed to write Prim module {name}: {error}"));
            return Err(1);
        }
        let source_url = Url::from_file_path(&path).unwrap().to_string();
        let foreign_url = Url::from_file_path(path.with_extension("js")).unwrap().to_string();
        let event = LifecycleEvent::Source {
            unit: SourceUnitKey::new(source_url, foreign_url),
            event: SourceEvent::DiskObserved {
                disk: DiskObservation::Found(Arc::from(*content)),
                metadata: (),
            },
        };
        let change = lifecycle.apply(&engine, event);
        let id = change.changed_sources().next().unwrap();
        engine.insert_module_file(name, id);
    }

    let needed_units: Result<Vec<(usize, SourceUnitKey)>, String> = needed_indices
        .par_iter()
        .map(|&idx| {
            let src = &sources[idx];
            let source_url = Url::from_file_path(&src.canonical)
                .map(|url| url.to_string())
                .map_err(|()| format!("failed to convert {} to URL", src.canonical.display()))?;
            let foreign_url = format!("{}.js", source_url.trim_end_matches(".purs"));
            Ok((idx, SourceUnitKey::new(source_url, foreign_url)))
        })
        .collect();

    let needed_units = match needed_units {
        Ok(units) => units,
        Err(error) => {
            emit_fatal(options.json_errors, &error);
            return Err(1);
        }
    };

    let events = needed_units.iter().map(|(idx, unit)| LifecycleEvent::Source {
        unit: SourceUnitKey::clone(unit),
        event: SourceEvent::DiskObserved {
            disk: DiskObservation::Found(Arc::clone(&sources[*idx].content)),
            metadata: (),
        },
    });
    lifecycle.apply_all(&engine, events);

    let mut file_id_by_source: FxHashMap<usize, FileId> = FxHashMap::default();
    for (idx, unit) in &needed_units {
        let file_id = lifecycle.source_id(unit.source()).expect("missing source FileId");
        file_id_by_source.insert(*idx, file_id);
        if let Some(name) = &sources[*idx].module_name {
            engine.insert_module_file(name.as_str(), file_id);
        } else {
            let snapshot = engine.snapshot();
            if let Ok(content) = snapshot.content(file_id)
                && let Ok((parsed, _)) = snapshot.parsed(file_id)
                && let Some(name) = parsed.module_name(&content)
            {
                engine.insert_module_file(name.as_str(), file_id);
            }
        }
    }

    let results: Vec<Result<CompiledModule, ModuleFailure>> = dirty_indices
        .par_iter()
        .map_init(
            || engine.snapshot(),
            |snapshot, &idx| {
                let src = &sources[idx];
                let file_id = file_id_by_source[&idx];
                let has_errors = checking::has_frontend_errors(snapshot, file_id).unwrap_or(true);
                if has_errors {
                    return Err(build_frontend_failure(
                        snapshot,
                        file_id,
                        &src.display_path,
                        src.module_name.as_deref(),
                    ));
                }

                let module = match convert_module(snapshot, file_id, src.display_path.clone()) {
                    Ok(module) => module,
                    Err(error) => {
                        let msg = format!("{}: {error}", src.display_path);
                        return Err(ModuleFailure {
                            path: src.display_path.clone(),
                            rendered: msg.clone(),
                            json_entries: vec![make_json_error(
                                &src.display_path,
                                src.module_name.as_deref(),
                                "TcorefnError",
                                &msg,
                                None,
                            )],
                        });
                    }
                };

                let module = optimize_and_annotate_module(module);
                let mod_name = module.module_name.dotted();
                let json = module_to_json_string(&options.built_with, &module);
                let mod_dir = options.output.join(&mod_name);
                let out_path = mod_dir.join("corefn.json");

                match write_if_changed_atomic(&mod_dir, &out_path, json.as_bytes()) {
                    Ok((written, output_len, output_mtime_ns)) => Ok(CompiledModule {
                        source_index: idx,
                        module_name: mod_name,
                        written,
                        output_len,
                        output_mtime_ns,
                    }),
                    Err(error) => {
                        let msg = format!("failed to write {}: {error}", out_path.display());
                        Err(ModuleFailure {
                            path: src.display_path.clone(),
                            rendered: msg.clone(),
                            json_entries: vec![make_json_error(
                                &src.display_path,
                                src.module_name.as_deref(),
                                "IOError",
                                &msg,
                                None,
                            )],
                        })
                    }
                }
            },
        )
        .collect();

    let mut failures = Vec::new();
    let mut compiled_modules = 0usize;
    let mut written_modules = 0usize;

    for result in results {
        match result {
            Ok(compiled) => {
                compiled_modules += 1;
                if compiled.written {
                    written_modules += 1;
                }
                let src = &sources[compiled.source_index];
                new_cache_entries.insert(
                    src.display_path.clone(),
                    CacheEntry {
                        module_name: compiled.module_name,
                        content_hash: src.content_hash.clone(),
                        imports: src.imports.clone(),
                        transitive_hash: transitive_hashes[compiled.source_index].clone(),
                        output_len: compiled.output_len,
                        output_mtime_ns: compiled.output_mtime_ns,
                    },
                );
            }
            Err(failure) => failures.push(failure),
        }
    }

    let _ = save_cache(
        &cache_path,
        &CacheDisk { schema: CACHE_SCHEMA_VERSION, fingerprint, entries: new_cache_entries },
    );

    if !failures.is_empty() {
        failures.sort_by(|a, b| a.path.cmp(&b.path));
        if options.json_errors {
            let mut errors = Vec::new();
            for failure in failures {
                errors.extend(failure.json_entries);
            }
            let payload = json!({ "warnings": [], "errors": errors });
            println!("{}", serde_json::to_string(&payload).unwrap_or_default());
        } else {
            for failure in failures {
                eprintln!("{}", failure.rendered);
            }
        }
        return Err(1);
    }

    if options.json_errors {
        println!("{{\"warnings\":[],\"errors\":[]}}");
    }

    Ok(CompileStats { total_modules, cached_modules, compiled_modules, written_modules })
}

fn build_frontend_failure(
    engine: &QueryEngine,
    file_id: FileId,
    display_path: &str,
    module_name: Option<&str>,
) -> ModuleFailure {
    match collect_frontend_diagnostics(engine, file_id) {
        Ok((content, diagnostics)) => {
            let line_index = LineIndex::new(&content);
            let error_diags: Vec<_> = diagnostics
                .into_iter()
                .filter(|d| matches!(d.severity, Severity::Error))
                .collect();
            let rendered = if error_diags.is_empty() {
                format!("{display_path}: compilation failed")
            } else {
                format_rich_with_path(&error_diags, &content, &line_index, display_path, false)
            };
            let mut json_entries = Vec::new();
            for diag in &error_diags {
                let start = line_index.line_col(diag.span.start.into());
                let end = line_index.line_col(diag.span.end.into());
                let pos = Some((start.line + 1, start.col + 1, end.line + 1, end.col + 1));
                let code = diag.code.to_string();
                json_entries.push(make_json_error(
                    display_path,
                    module_name,
                    &code,
                    &diag.message,
                    pos,
                ));
            }
            if json_entries.is_empty() {
                json_entries.push(make_json_error(
                    display_path,
                    module_name,
                    "CompilerError",
                    &rendered,
                    None,
                ));
            }
            ModuleFailure {
                path: display_path.to_owned(),
                rendered,
                json_entries,
            }
        }
        Err(error) => {
            let msg = format!("{display_path}: {error}");
            ModuleFailure {
                path: display_path.to_owned(),
                rendered: msg.clone(),
                json_entries: vec![make_json_error(
                    display_path,
                    module_name,
                    "CompilerError",
                    &msg,
                    None,
                )],
            }
        }
    }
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

fn make_json_error(
    filename: &str,
    module_name: Option<&str>,
    error_code: &str,
    message: &str,
    pos: Option<(u32, u32, u32, u32)>,
) -> serde_json::Value {
    let position = match pos {
        Some((sl, sc, el, ec)) => json!({
            "startLine": sl,
            "startColumn": sc,
            "endLine": el,
            "endColumn": ec
        }),
        None => serde_json::Value::Null,
    };
    json!({
        "errorCode": error_code,
        "errorLink": "",
        "filename": filename,
        "message": message,
        "moduleName": module_name,
        "position": position,
        "suggestion": serde_json::Value::Null,
        "allSpans": []
    })
}

fn emit_fatal(json_errors: bool, message: &str) {
    if json_errors {
        let payload = json!({
            "warnings": [],
            "errors": [make_json_error("", None, "CompilerError", message, None)]
        });
        println!("{}", serde_json::to_string(&payload).unwrap_or_default());
    } else {
        eprintln!("{message}");
    }
}

fn write_if_changed_atomic(
    mod_dir: &Path,
    out_path: &Path,
    bytes: &[u8],
) -> Result<(bool, u64, u128), std::io::Error> {
    if let Ok(existing) = fs::read(out_path)
        && existing == bytes
        && let Ok((len, mtime_ns)) = file_len_mtime(out_path)
    {
        return Ok((false, len, mtime_ns));
    }

    fs::create_dir_all(mod_dir)?;
    let pid = std::process::id();
    let tid = format!("{:?}", std::thread::current().id())
        .chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .collect::<String>();
    let tmp_path = mod_dir.join(format!(".corefn.json.tmp.{pid}.{tid}"));
    fs::write(&tmp_path, bytes)?;
    fs::rename(&tmp_path, out_path)?;
    let (len, mtime_ns) = file_len_mtime(out_path)?;
    Ok((true, len, mtime_ns))
}

fn file_len_mtime(path: &Path) -> Result<(u64, u128), std::io::Error> {
    let meta = fs::metadata(path)?;
    let mtime_ns = meta
        .modified()
        .ok()
        .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    Ok((meta.len(), mtime_ns))
}

fn stat_matches(path: &Path, expected_len: u64, expected_mtime_ns: u128) -> bool {
    match file_len_mtime(path) {
        Ok((len, mtime_ns)) => len == expected_len && mtime_ns == expected_mtime_ns,
        Err(_) => false,
    }
}

fn build_fingerprint(built_with: &str) -> String {
    let exe_tag = std::env::current_exe()
        .ok()
        .and_then(|p| file_len_mtime(&p).ok())
        .map(|(len, ns)| format!("{len}:{ns}"))
        .unwrap_or_default();
    format!("v{CACHE_SCHEMA_VERSION}:{built_with}:{exe_tag}")
}

fn hash_source(display_path: &str, content: &str, fingerprint: &str) -> String {
    let mut h1: u64 = 0xcbf29ce484222325;
    let mut h2: u64 = 0x100000001b3;
    for chunk in [fingerprint.as_bytes(), b"\0", display_path.as_bytes(), b"\0", content.as_bytes()]
    {
        for &b in chunk {
            h1 ^= u64::from(b);
            h1 = h1.wrapping_mul(0x100000001b3);
            h2 = h2.wrapping_mul(0x9e3779b97f4a7c15).wrapping_add(u64::from(b) ^ (h1 >> 32));
        }
    }
    format!("{h1:016x}{h2:016x}")
}

fn load_cache(cache_path: &Path, fingerprint: &str) -> CacheDisk {
    let Ok(raw) = fs::read_to_string(cache_path) else {
        return CacheDisk::default();
    };
    let Ok(disk) = serde_json::from_str::<CacheDisk>(&raw) else {
        return CacheDisk::default();
    };
    if disk.schema != CACHE_SCHEMA_VERSION || disk.fingerprint != fingerprint {
        return CacheDisk::default();
    }
    disk
}

fn save_cache(cache_path: &Path, disk: &CacheDisk) -> Result<(), std::io::Error> {
    if let Some(parent) = cache_path.parent() {
        fs::create_dir_all(parent)?;
    }
    let bytes = serde_json::to_vec(disk).map_err(std::io::Error::other)?;
    let tmp = cache_path.with_extension(format!("json.tmp.{}", std::process::id()));
    fs::write(&tmp, bytes)?;
    fs::rename(&tmp, cache_path)?;
    Ok(())
}

fn parse_module_header(content: &str) -> (Option<String>, Vec<String>) {
    let lexed = lexing::lex(content);
    let tokens = lexing::layout(&lexed);
    let (parsed, _) = parsing::parse(&lexed, &tokens);
    let module_name = parsed.module_name(content).map(|s| s.to_string());
    let mut imports = BTreeSet::new();
    if let Some(import_list) = parsed.cst().imports() {
        for imp in import_list.children() {
            if let Some(name_node) = imp.module_name() {
                let text = collect_module_name_text(&name_node, content);
                if !text.is_empty() {
                    imports.insert(text);
                }
            }
        }
    }
    (module_name, imports.into_iter().collect())
}

fn collect_module_name_text(node: &impl syntax::ast::AstNode, content: &str) -> String {
    let range = node.syntax().text_range();
    let start = usize::from(range.start());
    let end = usize::from(range.end());
    let Some(slice) = content.get(start..end) else {
        return String::new();
    };
    slice.chars().filter(|c| !c.is_whitespace()).collect()
}

fn compute_transitive_hashes(
    sources: &[SourceFile],
    module_to_index: &FxHashMap<String, usize>,
) -> Vec<String> {
    let count = sources.len();
    let mut result = vec![String::new(); count];

    for start in 0..count {
        let mut visited = BTreeSet::new();
        let mut queue = VecDeque::new();
        let mut missing = BTreeSet::new();
        visited.insert(start);
        queue.push_back(start);

        while let Some(cur) = queue.pop_front() {
            for imp in &sources[cur].imports {
                if MODULE_MAP.iter().any(|(name, _)| *name == imp.as_str()) {
                    continue;
                }
                if let Some(&dep) = module_to_index.get(imp) {
                    if visited.insert(dep) {
                        queue.push_back(dep);
                    }
                } else {
                    missing.insert(imp.as_str());
                }
            }
        }

        let mut h1: u64 = 0xcbf29ce484222325;
        let mut h2: u64 = 0x517cc1b727220a95;
        let mut feed = |bytes: &[u8]| {
            for &b in bytes {
                h1 ^= u64::from(b);
                h1 = h1.wrapping_mul(0x100000001b3);
                h2 = h2.wrapping_mul(0x9e3779b97f4a7c15).wrapping_add(u64::from(b) ^ (h1 >> 32));
            }
        };

        feed(sources[start].content_hash.as_bytes());
        feed(b"|");
        for &dep in &visited {
            feed(sources[dep].display_path.as_bytes());
            feed(b"=");
            feed(sources[dep].content_hash.as_bytes());
            feed(b";");
        }
        for m in missing {
            feed(b"missing:");
            feed(m.as_bytes());
            feed(b";");
        }
        result[start] = format!("{h1:016x}{h2:016x}");
    }

    result
}

fn collect_import_closure(
    seeds: &[usize],
    sources: &[SourceFile],
    module_to_index: &FxHashMap<String, usize>,
) -> Vec<usize> {
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    for &seed in seeds {
        if visited.insert(seed) {
            queue.push_back(seed);
        }
    }
    while let Some(cur) = queue.pop_front() {
        for imp in &sources[cur].imports {
            if let Some(&dep) = module_to_index.get(imp)
                && visited.insert(dep)
            {
                queue.push_back(dep);
            }
        }
    }
    visited.into_iter().collect()
}

fn expand_input_paths(
    inputs: &[String],
    excludes: &[String],
) -> Result<Vec<(String, PathBuf, PathBuf)>, String> {
    let mut expanded_args = Vec::new();
    for raw in inputs {
        if let Some(list_path) = raw.strip_prefix('@') {
            let content = fs::read_to_string(list_path)
                .map_err(|error| format!("failed to read {list_path}: {error}"))?;
            for line in content.lines() {
                let trimmed = line.trim();
                if !trimmed.is_empty() {
                    expanded_args.push(trimmed.to_owned());
                }
            }
        } else {
            expanded_args.push(raw.clone());
        }
    }

    let exclude_patterns: Vec<Vec<String>> = excludes
        .iter()
        .map(|p| split_pattern_segments(p))
        .collect();

    let mut seen_canonical = FxHashSet::default();
    let mut out = Vec::new();

    for pattern in expanded_args {
        let candidates = if has_glob_meta(&pattern) {
            expand_glob(&pattern)
        } else {
            vec![PathBuf::from(&pattern)]
        };

        for path in candidates {
            if !path.is_file() {
                if !has_glob_meta(&pattern) {
                    return Err(format!("input file not found: {}", path.display()));
                }
                continue;
            }
            let display = normalize_display_path(&path);
            if is_excluded(&display, &exclude_patterns) {
                continue;
            }
            let canonical = fs::canonicalize(&path)
                .map_err(|error| format!("failed to canonicalize {}: {error}", path.display()))?;
            if seen_canonical.insert(canonical.clone()) {
                out.push((display, path, canonical));
            }
        }
    }

    out.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(out)
}

fn has_glob_meta(s: &str) -> bool {
    s.contains('*') || s.contains('?')
}

fn normalize_display_path(path: &Path) -> String {
    let raw = path.to_string_lossy();
    let stripped = raw.strip_prefix("./").unwrap_or(&raw);
    stripped.to_owned()
}

fn split_pattern_segments(pattern: &str) -> Vec<String> {
    let normalized = pattern.replace('\\', "/");
    let stripped = normalized.strip_prefix("./").unwrap_or(&normalized);
    stripped
        .split('/')
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
        .collect()
}

fn expand_glob(pattern: &str) -> Vec<PathBuf> {
    let normalized = pattern.replace('\\', "/");
    let is_absolute = normalized.starts_with('/');
    let raw_segments: Vec<&str> = normalized.split('/').filter(|s| !s.is_empty()).collect();

    let mut base = if is_absolute { PathBuf::from("/") } else { PathBuf::new() };
    let mut first_meta = raw_segments.len();
    for (idx, seg) in raw_segments.iter().enumerate() {
        if has_glob_meta(seg) {
            first_meta = idx;
            break;
        }
        base.push(seg);
    }

    let search_root = if base.as_os_str().is_empty() { PathBuf::from(".") } else { base.clone() };
    if !search_root.exists() {
        return Vec::new();
    }

    let rest: Vec<&str> = raw_segments[first_meta..].to_vec();
    let mut results = Vec::new();
    match_glob_dir(&base, &search_root, &rest, &mut results);
    results.sort();
    results
}

fn match_glob_dir(
    display_dir: &Path,
    fs_dir: &Path,
    segments: &[&str],
    out: &mut Vec<PathBuf>,
) {
    let Some((&first, rest)) = segments.split_first() else {
        if fs_dir.is_file() {
            out.push(display_dir.to_path_buf());
        }
        return;
    };

    if first == "**" {
        match_glob_dir(display_dir, fs_dir, rest, out);
        let Ok(entries) = fs::read_dir(fs_dir) else {
            return;
        };
        let mut children: Vec<(String, PathBuf)> = Vec::new();
        for entry in entries.flatten() {
            let name = entry.file_name().to_string_lossy().into_owned();
            children.push((name, entry.path()));
        }
        children.sort_by(|a, b| a.0.cmp(&b.0));
        for (name, child_fs) in children {
            if child_fs.is_dir() {
                let child_display = join_display(display_dir, &name);
                match_glob_dir(&child_display, &child_fs, segments, out);
            }
        }
        return;
    }

    if !has_glob_meta(first) {
        let next_fs = fs_dir.join(first);
        if next_fs.exists() {
            let next_display = join_display(display_dir, first);
            if rest.is_empty() {
                if next_fs.is_file() {
                    out.push(next_display);
                }
            } else if next_fs.is_dir() {
                match_glob_dir(&next_display, &next_fs, rest, out);
            }
        }
        return;
    }

    let Ok(entries) = fs::read_dir(fs_dir) else {
        return;
    };
    let mut children: Vec<(String, PathBuf)> = Vec::new();
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        if wildcard_match(first, &name) {
            children.push((name, entry.path()));
        }
    }
    children.sort_by(|a, b| a.0.cmp(&b.0));
    for (name, child_fs) in children {
        let child_display = join_display(display_dir, &name);
        if rest.is_empty() {
            if child_fs.is_file() {
                out.push(child_display);
            }
        } else if child_fs.is_dir() {
            match_glob_dir(&child_display, &child_fs, rest, out);
        }
    }
}

fn join_display(base: &Path, segment: &str) -> PathBuf {
    if base.as_os_str().is_empty() {
        PathBuf::from(segment)
    } else {
        base.join(segment)
    }
}

fn is_excluded(display_path: &str, patterns: &[Vec<String>]) -> bool {
    if patterns.is_empty() {
        return false;
    }
    let path_segs: Vec<String> = Path::new(display_path)
        .components()
        .filter_map(|c| match c {
            Component::Normal(os) => Some(os.to_string_lossy().into_owned()),
            Component::ParentDir => Some("..".to_owned()),
            _ => None,
        })
        .collect();
    patterns.iter().any(|pat| match_segments(pat, &path_segs))
}

fn match_segments(pattern: &[String], path: &[String]) -> bool {
    match (pattern.split_first(), path.split_first()) {
        (None, None) => true,
        (Some((first, rest)), _) if first == "**" => {
            if match_segments(rest, path) {
                return true;
            }
            if let Some((_, path_rest)) = path.split_first() {
                return match_segments(pattern, path_rest);
            }
            false
        }
        (Some((p, p_rest)), Some((s, s_rest))) => {
            wildcard_match(p, s) && match_segments(p_rest, s_rest)
        }
        _ => false,
    }
}

fn wildcard_match(pattern: &str, text: &str) -> bool {
    let p: Vec<char> = pattern.chars().collect();
    let t: Vec<char> = text.chars().collect();
    let (mut pi, mut ti) = (0usize, 0usize);
    let mut star_pi: Option<usize> = None;
    let mut star_ti = 0usize;

    while ti < t.len() {
        if pi < p.len() && (p[pi] == '?' || p[pi] == t[ti]) {
            pi += 1;
            ti += 1;
        } else if pi < p.len() && p[pi] == '*' {
            star_pi = Some(pi);
            star_ti = ti;
            pi += 1;
        } else if let Some(sp) = star_pi {
            pi = sp + 1;
            star_ti += 1;
            ti = star_ti;
        } else {
            return false;
        }
    }
    while pi < p.len() && p[pi] == '*' {
        pi += 1;
    }
    pi == p.len()
}
