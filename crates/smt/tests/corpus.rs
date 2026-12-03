//! Runs the hand-written regression scripts in `tests/corpus`. The first
//! line of each file is `; expect: <answer> <answer> ...` with one answer
//! per check-sat command. Models are checked for every sat answer.

use sorrel_smt::{Frontend, SolverConfig};
use std::path::PathBuf;
use std::time::Duration;

fn corpus_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("tests")
        .join("corpus")
}

#[test]
fn corpus_answers_match() {
    let mut files: Vec<PathBuf> = std::fs::read_dir(corpus_dir())
        .expect("corpus directory")
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "smt2"))
        .collect();
    files.sort();
    assert!(files.len() >= 30, "corpus has only {} files", files.len());
    let mut checked = 0;
    for f in &files {
        let text = std::fs::read_to_string(f).unwrap();
        let first = text.lines().next().unwrap_or("");
        let expected: Vec<&str> = first
            .strip_prefix("; expect:")
            .unwrap_or_else(|| panic!("{}: missing '; expect:' line", f.display()))
            .split_whitespace()
            .collect();
        let mut fe = Frontend::new(SolverConfig {
            timeout: Some(Duration::from_secs(60)),
            check_model: true,
        });
        let out = fe.run_script(&text);
        assert!(!out.contains("(error"), "{}: {}", f.display(), out);
        let got: Vec<&str> = fe.answers.iter().map(|a| a.as_str()).collect();
        assert_eq!(got, expected, "{}: {:?}", f.display(), fe.last_reason());
        checked += got.len();
    }
    eprintln!(
        "corpus: {} files, {} check-sat answers",
        files.len(),
        checked
    );
}
