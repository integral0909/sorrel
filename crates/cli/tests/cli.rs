//! Runs the `sorrel` binary end to end.

use std::path::PathBuf;
use std::process::Command;

fn bin() -> Command {
    Command::new(env!("CARGO_BIN_EXE_sorrel"))
}

fn temp_file(name: &str, contents: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sorrel-cli-test-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(name);
    std::fs::write(&p, contents).unwrap();
    p
}

fn pigeonhole(holes: usize) -> String {
    let pigeons = holes + 1;
    let var = |p: usize, h: usize| p * holes + h + 1;
    let mut s = String::new();
    for p in 0..pigeons {
        for h in 0..holes {
            s.push_str(&format!("{} ", var(p, h)));
        }
        s.push_str("0\n");
    }
    for h in 0..holes {
        for p in 0..pigeons {
            for q in p + 1..pigeons {
                s.push_str(&format!("-{} -{} 0\n", var(p, h), var(q, h)));
            }
        }
    }
    s
}

#[test]
fn dimacs_sat_prints_model() {
    let f = temp_file("sat.cnf", "p cnf 3 3\n1 2 0\n-1 3 0\n-2 -3 0\n");
    let out = bin().arg("--check-model").arg(&f).output().unwrap();
    assert_eq!(out.status.code(), Some(10));
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(text.starts_with("s SATISFIABLE\nv "), "{}", text);
    assert!(text.trim_end().ends_with(" 0"));
}

#[test]
fn dimacs_unsat_proof_verifies() {
    let f = temp_file("php5.cnf", &pigeonhole(5));
    let proof = f.with_extension("drat");
    let out = bin().arg("--proof").arg(&proof).arg(&f).output().unwrap();
    assert_eq!(out.status.code(), Some(20));
    assert!(String::from_utf8_lossy(&out.stdout).starts_with("s UNSATISFIABLE"));
    let chk = bin()
        .arg("drat-check")
        .arg(&f)
        .arg(&proof)
        .output()
        .unwrap();
    assert_eq!(chk.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&chk.stdout).starts_with("s VERIFIED"));
    // A truncated proof must be rejected.
    let bad = f.with_extension("bad.drat");
    std::fs::write(&bad, "1 0\n").unwrap();
    let chk = bin().arg("drat-check").arg(&f).arg(&bad).output().unwrap();
    assert_eq!(chk.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&chk.stdout).starts_with("s NOT VERIFIED"));
}

#[test]
fn smt2_script_and_stats() {
    let f = temp_file(
        "t.smt2",
        "(set-logic QF_LIA)(declare-const x Int)(assert (> x 2))(check-sat)\
         (get-value (x))(assert (< x 3))(check-sat)",
    );
    let out = bin().arg("--stats").arg(&f).output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    let text = String::from_utf8(out.stdout).unwrap();
    assert_eq!(text, "sat\n((x 3))\nunsat\n");
    assert!(String::from_utf8_lossy(&out.stderr).contains("; conflicts"));
}

#[test]
fn bad_arguments() {
    let out = bin()
        .arg("--timeout")
        .arg("abc")
        .arg("x.smt2")
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
    let out = bin().arg("--frobnicate").output().unwrap();
    assert_eq!(out.status.code(), Some(2));
    let out = bin().arg("--help").output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&out.stdout).contains("drat-check"));
}

#[test]
fn timeout_gives_unknown() {
    let f = temp_file("php10.cnf", &pigeonhole(10));
    let out = bin().arg("--timeout").arg("0.2").arg(&f).output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&out.stdout).starts_with("s UNKNOWN"));
}
