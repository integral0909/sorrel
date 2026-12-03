//! Benchmark generator and runner.
//!
//! `sorrel-bench gen <dir>` writes the benchmark families.
//! `sorrel-bench run <dir> [--sorrel <path>] [--z3 <path>] [--timeout <secs>]`
//! runs sorrel and z3 on every file and prints a Markdown table.

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn random_3sat(n: usize, ratio: f64, seed: u64) -> String {
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let m = (n as f64 * ratio).round() as usize;
    let mut s = format!(
        "c random 3-SAT n={} m={} seed={}\np cnf {} {}\n",
        n, m, seed, n, m
    );
    for _ in 0..m {
        let mut vs: Vec<u64> = Vec::new();
        while vs.len() < 3 {
            let v = rng.below(n as u64) + 1;
            if !vs.contains(&v) {
                vs.push(v);
            }
        }
        for v in vs {
            let neg = rng.below(2) == 0;
            let _ = write!(s, "{}{} ", if neg { "-" } else { "" }, v);
        }
        s.push_str("0\n");
    }
    s
}

fn pigeonhole(holes: usize) -> String {
    let pigeons = holes + 1;
    let var = |p: usize, h: usize| p * holes + h + 1;
    let mut clauses = Vec::new();
    for p in 0..pigeons {
        clauses.push(
            (0..holes)
                .map(|h| var(p, h).to_string())
                .collect::<Vec<_>>()
                .join(" "),
        );
    }
    for h in 0..holes {
        for p in 0..pigeons {
            for q in p + 1..pigeons {
                clauses.push(format!("-{} -{}", var(p, h), var(q, h)));
            }
        }
    }
    let mut s = format!(
        "c pigeonhole {} pigeons {} holes\np cnf {} {}\n",
        pigeons,
        holes,
        pigeons * holes,
        clauses.len()
    );
    for c in clauses {
        let _ = writeln!(s, "{} 0", c);
    }
    s
}

/// Job-shop style scheduling over the reals: each job has a duration,
/// some precedences, and jobs on the same machine must not overlap.
fn lra_schedule(jobs: usize, machines: usize, slack: i64, seed: u64) -> String {
    let mut rng = Rng(seed.wrapping_mul(0x2545_F491_4F6C_DD1D) | 1);
    let dur: Vec<u64> = (0..jobs).map(|_| 1 + rng.below(9)).collect();
    let mach: Vec<u64> = (0..jobs).map(|_| rng.below(machines as u64)).collect();
    let total: u64 = dur.iter().sum();
    let horizon = (total as i64 / machines as i64) + slack;
    let mut s = String::from("(set-logic QF_LRA)\n");
    for (j, d) in dur.iter().enumerate() {
        let _ = writeln!(s, "(declare-const s{} Real)", j);
        let _ = writeln!(s, "(assert (>= s{} 0))", j);
        let _ = writeln!(s, "(assert (<= (+ s{} {}) {}))", j, d, horizon);
    }
    for j in 1..jobs {
        if rng.below(4) == 0 {
            let i = rng.below(j as u64) as usize;
            let _ = writeln!(s, "(assert (<= (+ s{} {}) s{}))", i, dur[i], j);
        }
    }
    for i in 0..jobs {
        for j in i + 1..jobs {
            if mach[i] == mach[j] {
                let _ = writeln!(
                    s,
                    "(assert (or (<= (+ s{} {}) s{}) (<= (+ s{} {}) s{})))",
                    i, dur[i], j, j, dur[j], i
                );
            }
        }
    }
    s.push_str("(check-sat)\n");
    s
}

/// Factor a constant with two bit-vector factors greater than one.
fn bv_factor(width: u32, n: u64) -> String {
    let mut s = format!(
        "(set-logic QF_BV)\n; factor {} with {}-bit operands\n",
        n, width
    );
    let _ = writeln!(s, "(declare-const x (_ BitVec {}))", width);
    let _ = writeln!(s, "(declare-const y (_ BitVec {}))", width);
    let w2 = 2 * width;
    let _ = writeln!(
        s,
        "(assert (= (bvmul ((_ zero_extend {w}) x) ((_ zero_extend {w}) y)) (_ bv{n} {w2})))",
        w = width,
        n = n,
        w2 = w2
    );
    let _ = writeln!(s, "(assert (bvugt x (_ bv1 {})))", width);
    let _ = writeln!(s, "(assert (bvugt y (_ bv1 {})))", width);
    s.push_str("(check-sat)\n");
    s
}

/// A bit-twiddling identity check (unsat when the identity holds).
fn bv_identity(width: u32) -> String {
    let mut s = format!(
        "(set-logic QF_BV)\n; (x + y) = (x xor y) + 2*(x and y) at width {}\n",
        width
    );
    let _ = writeln!(s, "(declare-const x (_ BitVec {}))", width);
    let _ = writeln!(s, "(declare-const y (_ BitVec {}))", width);
    let _ = writeln!(
        s,
        "(assert (not (= (bvadd x y) (bvadd (bvxor x y) (bvshl (bvand x y) (_ bv1 {}))))))",
        width
    );
    s.push_str("(check-sat)\n");
    s
}

/// Integer division identity: x = (x div y)*y + (x rem y) for unsigned bv.
fn bv_divrem(width: u32) -> String {
    let mut s = format!(
        "(set-logic QF_BV)\n; udiv/urem identity at width {}\n",
        width
    );
    let _ = writeln!(s, "(declare-const x (_ BitVec {}))", width);
    let _ = writeln!(s, "(declare-const y (_ BitVec {}))", width);
    let _ = writeln!(s, "(assert (not (= y (_ bv0 {}))))", width);
    let _ = writeln!(
        s,
        "(assert (not (= x (bvadd (bvmul (bvudiv x y) y) (bvurem x y)))))"
    );
    s.push_str("(check-sat)\n");
    s
}

fn gen(dir: &Path) -> std::io::Result<()> {
    fs::create_dir_all(dir)?;
    let write = |name: &str, text: String| fs::write(dir.join(name), text);
    for n in [200usize, 250, 300] {
        for seed in 1..=3u64 {
            write(
                &format!("rand3sat_n{}_s{}.cnf", n, seed),
                random_3sat(n, 4.26, seed),
            )?;
        }
    }
    for h in [7usize, 8, 9] {
        write(&format!("php_{}.cnf", h), pigeonhole(h))?;
    }
    for (jobs, slack) in [(10usize, 2i64), (14, 0), (18, 1), (22, 0), (30, 3)] {
        write(
            &format!("lra_sched_j{}.smt2", jobs),
            lra_schedule(jobs, 3, slack, jobs as u64),
        )?;
    }
    // 65521 * 65519 and 1000003 * 999983 (products of two primes).
    write("bv_factor_16.smt2", bv_factor(16, 4_292_870_399))?;
    write("bv_factor_20.smt2", bv_factor(20, 999_985_999_949))?;
    // The largest 32-bit prime has no factors in range.
    write("bv_factor_prime_16.smt2", bv_factor(16, 4_294_967_291))?;
    for w in [32u32, 64] {
        write(&format!("bv_add_identity_{}.smt2", w), bv_identity(w))?;
    }
    for w in [8u32, 12, 16] {
        write(&format!("bv_divrem_{}.smt2", w), bv_divrem(w))?;
    }
    Ok(())
}

struct RunResult {
    answer: String,
    secs: f64,
}

fn run_one(cmd: &mut Command, timeout: Duration) -> RunResult {
    let start = Instant::now();
    let mut child = match cmd.stdout(Stdio::piped()).stderr(Stdio::null()).spawn() {
        Ok(c) => c,
        Err(_) => {
            return RunResult {
                answer: "error".into(),
                secs: 0.0,
            }
        }
    };
    loop {
        match child.try_wait() {
            Ok(Some(_)) => break,
            Ok(None) => {
                if start.elapsed() > timeout {
                    let _ = child.kill();
                    let _ = child.wait();
                    return RunResult {
                        answer: "timeout".into(),
                        secs: start.elapsed().as_secs_f64(),
                    };
                }
                std::thread::sleep(Duration::from_millis(5));
            }
            Err(_) => break,
        }
    }
    let secs = start.elapsed().as_secs_f64();
    let out = child
        .wait_with_output()
        .map(|o| o.stdout)
        .unwrap_or_default();
    let text = String::from_utf8_lossy(&out);
    let answer = text
        .lines()
        .map(str::trim)
        .find_map(|l| match l {
            "sat" | "s SATISFIABLE" => Some("sat"),
            "unsat" | "s UNSATISFIABLE" => Some("unsat"),
            "unknown" | "s UNKNOWN" => Some("unknown"),
            _ => None,
        })
        .unwrap_or("error")
        .to_string();
    RunResult { answer, secs }
}

fn run(dir: &Path, sorrel: &str, z3: &str, timeout: Duration) {
    let mut files: Vec<PathBuf> = fs::read_dir(dir)
        .expect("benchmark directory")
        .map(|e| e.unwrap().path())
        .filter(|p| {
            matches!(
                p.extension().and_then(|x| x.to_str()),
                Some("cnf") | Some("smt2")
            )
        })
        .collect();
    files.sort();
    println!("| file | answer | sorrel (s) | z3 (s) |");
    println!("|---|---|---:|---:|");
    for f in files {
        let a = run_one(Command::new(sorrel).arg(&f), timeout);
        let mut zc = Command::new(z3);
        if f.extension().and_then(|x| x.to_str()) == Some("cnf") {
            zc.arg("-dimacs");
        }
        let b = run_one(zc.arg(&f), timeout);
        let answer = if a.answer == b.answer || b.answer == "timeout" {
            a.answer.clone()
        } else if a.answer == "timeout" {
            b.answer.clone()
        } else {
            format!("MISMATCH sorrel={} z3={}", a.answer, b.answer)
        };
        let fmt = |r: &RunResult| {
            if r.answer == "timeout" {
                format!(">{:.0}", timeout.as_secs_f64())
            } else {
                format!("{:.2}", r.secs)
            }
        };
        println!(
            "| {} | {} | {} | {} |",
            f.file_name().unwrap().to_string_lossy(),
            answer,
            fmt(&a),
            fmt(&b)
        );
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("gen") if args.len() == 2 => {
            gen(Path::new(&args[1])).expect("cannot write benchmarks");
        }
        Some("run") if args.len() >= 2 => {
            let mut sorrel = "target/release/sorrel".to_string();
            let mut z3 = "z3".to_string();
            let mut timeout = 60.0;
            let mut i = 2;
            while i + 1 < args.len() {
                match args[i].as_str() {
                    "--sorrel" => sorrel = args[i + 1].clone(),
                    "--z3" => z3 = args[i + 1].clone(),
                    "--timeout" => timeout = args[i + 1].parse().expect("timeout in seconds"),
                    o => panic!("unknown option {}", o),
                }
                i += 2;
            }
            run(
                Path::new(&args[1]),
                &sorrel,
                &z3,
                Duration::from_secs_f64(timeout),
            );
        }
        _ => {
            eprintln!("usage: sorrel-bench gen <dir>\n       sorrel-bench run <dir> [--sorrel <path>] [--z3 <path>] [--timeout <secs>]");
            std::process::exit(1);
        }
    }
}
