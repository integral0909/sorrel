//! Differential fuzzing: random scripts per logic are solved by sorrel
//! (with model checking on) and, when `z3` is on the PATH, by z3. The
//! answers must agree. Without z3 the test still checks that sorrel
//! answers and that every model satisfies the assertions.
//!
//! `SORREL_FUZZ_CASES` sets the number of scripts per logic and
//! `SORREL_FUZZ_SEED` the starting seed.

use sorrel_smt::fuzz::{generate, Logic, Rng};
use sorrel_smt::{Answer, Frontend, SolverConfig};
use std::io::Write;
use std::process::{Command, Stdio};
use std::time::Duration;

fn z3_available() -> bool {
    Command::new("z3")
        .arg("-version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .map(|s| s.success())
        .unwrap_or(false)
}

fn run_z3(script: &str) -> Option<Vec<String>> {
    let mut child = Command::new("z3")
        .args(["-in", "-T:30"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .ok()?;
    child.stdin.take()?.write_all(script.as_bytes()).ok()?;
    let out = child.wait_with_output().ok()?;
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    Some(
        text.lines()
            .map(|l| l.trim().to_string())
            .filter(|l| l == "sat" || l == "unsat" || l == "unknown")
            .collect(),
    )
}

fn cases() -> usize {
    std::env::var("SORREL_FUZZ_CASES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(40)
}

fn seed() -> u64 {
    std::env::var("SORREL_FUZZ_SEED")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(2026)
}

fn fuzz_logic(logic: Logic) {
    let use_z3 = z3_available();
    if !use_z3 {
        eprintln!("z3 not found on PATH: checking models only");
    }
    let mut rng = Rng::new(seed() ^ (logic as u64 * 7919));
    let (mut sat, mut unsat, mut compared, mut timeouts) = (0, 0, 0, 0);
    for case in 0..cases() {
        let script = generate(logic, &mut rng);
        if let Ok(dir) = std::env::var("SORREL_FUZZ_DUMP") {
            let path = std::path::Path::new(&dir).join(format!("{}_{}.smt2", logic.name(), case));
            let _ = std::fs::write(path, &script);
        }
        let cfg = SolverConfig {
            timeout: Some(Duration::from_secs(30)),
            check_model: true,
        };
        let mut fe = Frontend::new(cfg);
        let out = fe.run_script(&script);
        assert!(
            !out.contains("(error"),
            "{} case {}: error output\n{}\n--- script ---\n{}",
            logic.name(),
            case,
            out,
            script
        );
        let ours = fe.answers.clone();
        for (i, a) in ours.iter().enumerate() {
            match a {
                Answer::Sat => sat += 1,
                Answer::Unsat => unsat += 1,
                Answer::Unknown => {
                    let reason = fe.reasons[i].clone().unwrap_or_default();
                    assert!(
                        reason == "timeout",
                        "{} case {}: unknown ({})\n--- script ---\n{}",
                        logic.name(),
                        case,
                        reason,
                        script
                    );
                    timeouts += 1;
                }
            }
        }
        if use_z3 {
            let Some(theirs) = run_z3(&script) else {
                continue;
            };
            assert_eq!(
                theirs.len(),
                ours.len(),
                "answer count differs:\n{}",
                script
            );
            for (a, b) in ours.iter().zip(theirs.iter()) {
                if *a == Answer::Unknown || b == "unknown" {
                    continue;
                }
                assert_eq!(
                    a.as_str(),
                    b,
                    "{} case {}: sorrel says {}, z3 says {}\n--- script ---\n{}",
                    logic.name(),
                    case,
                    a.as_str(),
                    b,
                    script
                );
                compared += 1;
            }
        }
    }
    eprintln!(
        "{}: {} scripts, {} sat, {} unsat, {} timeouts, {} answers compared with z3",
        logic.name(),
        cases(),
        sat,
        unsat,
        timeouts,
        compared
    );
}

#[test]
fn fuzz_qf_uf() {
    fuzz_logic(Logic::QfUf);
}

#[test]
fn fuzz_qf_lra() {
    fuzz_logic(Logic::QfLra);
}

#[test]
fn fuzz_qf_lia() {
    fuzz_logic(Logic::QfLia);
}

#[test]
fn fuzz_qf_bv() {
    fuzz_logic(Logic::QfBv);
}

#[test]
fn fuzz_qf_uflra() {
    fuzz_logic(Logic::QfUflra);
}

#[test]
fn fuzz_qf_uflia() {
    fuzz_logic(Logic::QfUflia);
}

#[test]
fn fuzz_qf_alia() {
    fuzz_logic(Logic::QfAlia);
}
