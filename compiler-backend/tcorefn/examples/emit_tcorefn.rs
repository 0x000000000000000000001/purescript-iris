use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;

use building::{
    DiskObservation, FileLifecycle, LifecycleEvent, QueryEngine, SourceEvent, SourceUnitKey,
};
use files::FileId;
use prim_constants::MODULE_MAP;
use rayon::prelude::*;
use tcorefn::convert::convert_module;
use tcorefn::passes::optimize_and_annotate_module;
use tcorefn::to_json::module_to_json_string;
use tempfile::TempDir;
use url::Url;

fn file_url(path: &Path) -> Result<String, String> {
    let canonical = fs::canonicalize(path)
        .map_err(|error| format!("failed to canonicalize {}: {error}", path.display()))?;
    Url::from_file_path(&canonical)
        .map(|url| url.to_string())
        .map_err(|()| format!("failed to convert {} to URL", canonical.display()))
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.len() < 2 {
        eprintln!("usage: emit_tcorefn <output-dir> [@file-list | file.purs ...]");
        return ExitCode::FAILURE;
    }
    let out_dir = PathBuf::from(&args[0]);
    let mut paths = Vec::new();
    for arg in &args[1..] {
        if let Some(list_path) = arg.strip_prefix('@') {
            let content = fs::read_to_string(list_path).expect("failed to read file list");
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

    let prim_dir = TempDir::new().expect("failed to create Prim temp dir");
    let engine = QueryEngine::default();
    let mut files = FileLifecycle::<(), ()>::default();

    for (name, content) in MODULE_MAP {
        let path = prim_dir.path().join(format!("{name}.purs"));
        fs::write(&path, content).expect("failed to write Prim module");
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

    let units: Vec<(PathBuf, SourceUnitKey, Arc<str>)> = paths
        .par_iter()
        .map(|path| {
            let source_url = file_url(path).expect("failed to get URL");
            let foreign_url = format!("{}.js", source_url.trim_end_matches(".purs"));
            let content = fs::read_to_string(path).expect("failed to read source file");
            (path.clone(), SourceUnitKey::new(source_url, foreign_url), Arc::from(content))
        })
        .collect();

    let events = units.iter().map(|(_, unit, content)| LifecycleEvent::Source {
        unit: SourceUnitKey::clone(unit),
        event: SourceEvent::DiskObserved {
            disk: DiskObservation::Found(Arc::clone(content)),
            metadata: (),
        },
    });
    files.apply_all(&engine, events);

    let mut entries: Vec<(FileId, PathBuf)> = Vec::with_capacity(units.len());
    for (path, unit, _) in &units {
        let file_id = files.source_id(unit.source()).expect("missing file_id");
        let snapshot = engine.snapshot();
        let content = snapshot.content(file_id).expect("missing content");
        let (parsed, _) = snapshot.parsed(file_id).expect("missing parsed");
        if let Some(module_name) = parsed.module_name(&content) {
            engine.insert_module_file(module_name.as_str(), file_id);
        }
        entries.push((file_id, path.clone()));
    }

    let results: Vec<Result<String, String>> = entries
        .par_iter()
        .map_init(
            || engine.snapshot(),
            |snapshot, (file_id, path)| {
                let module = convert_module(snapshot, *file_id, path.to_string_lossy().into_owned())
                    .map_err(|error| format!("{}: {error}", path.display()))?;
                let module = optimize_and_annotate_module(module);
                let mod_dir = out_dir.join(module.module_name.dotted());
                fs::create_dir_all(&mod_dir)
                    .map_err(|error| format!("mkdir {}: {error}", mod_dir.display()))?;
                let json = module_to_json_string("0.15.17", &module);
                let out_path = mod_dir.join("corefn.json");
                fs::write(&out_path, json)
                    .map_err(|error| format!("write {}: {error}", out_path.display()))?;
                Ok(module.module_name.dotted())
            },
        )
        .collect();

    let mut ok = 0usize;
    let mut failed = 0usize;
    for res in results {
        match res {
            Ok(_) => ok += 1,
            Err(error) => {
                failed += 1;
                eprintln!("ERROR: {error}");
            }
        }
    }
    println!("EMITTED: ok={ok} failed={failed}");
    if failed == 0 { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}
