//! The `sorrel` command line tool.

use sorrel_sat::{check_drat, parse_dimacs, Lit, Preprocessor, SolveResult, Solver, Var};
use sorrel_smt::{Frontend, SolverConfig};
use std::fs::File;
use std::io::{BufWriter, Read, Write};
use std::process::ExitCode;
use std::time::{Duration, Instant};

const USAGE: &str = "\
usage: sorrel [options] <file.smt2 | file.cnf>
       sorrel drat-check <file.cnf> <proof.drat>

Solves an SMT-LIB 2.6 script or a DIMACS CNF file. Files ending in
.cnf or .dimacs are read as DIMACS; everything else as SMT-LIB.

options:
  --proof <file>     write a DRAT proof (DIMACS input only)
  --stats            print solver statistics
  --timeout <secs>   give up after this many seconds (answer unknown)
  --check-model      evaluate every assertion under the model before
                     answering sat (always on in debug builds)
  --no-preprocess    skip clause preprocessing (DIMACS input only)
  -h, --help         show this help
  -V, --version      show the version
";

struct Options {
    file: String,
    proof: Option<String>,
    stats: bool,
    timeout: Option<Duration>,
    check_model: bool,
    preprocess: bool,
}

fn parse_args(args: &[String]) -> Result<Options, String> {
    let mut o = Options {
        file: String::new(),
        proof: None,
        stats: false,
        timeout: None,
        check_model: cfg!(debug_assertions),
        preprocess: true,
    };
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        match a {
            "--proof" => {
                i += 1;
                o.proof = Some(args.get(i).ok_or("--proof needs a file name")?.clone());
            }
            "--stats" => o.stats = true,
            "--check-model" => o.check_model = true,
            "--no-preprocess" => o.preprocess = false,
            "--timeout" => {
                i += 1;
                let s = args.get(i).ok_or("--timeout needs a number of seconds")?;
                let secs: f64 = s.parse().map_err(|_| format!("bad timeout '{}'", s))?;
                if !(secs > 0.0 && secs.is_finite()) {
                    return Err(format!("bad timeout '{}'", s));
                }
                o.timeout = Some(Duration::from_secs_f64(secs));
            }
            _ if a.starts_with('-') && a != "-" => return Err(format!("unknown option '{}'", a)),
            _ => {
                if !o.file.is_empty() {
                    return Err("more than one input file".into());
                }
                o.file = a.to_string();
            }
        }
        i += 1;
    }
    if o.file.is_empty() {
        return Err("no input file".into());
    }
    Ok(o)
}

fn read_input(path: &str) -> Result<String, String> {
    let mut s = String::new();
    if path == "-" {
        std::io::stdin()
            .read_to_string(&mut s)
            .map_err(|e| format!("cannot read stdin: {}", e))?;
    } else {
        File::open(path)
            .and_then(|mut f| f.read_to_string(&mut s))
            .map_err(|e| format!("cannot read '{}': {}", path, e))?;
    }
    Ok(s)
}

fn is_dimacs(path: &str, text: &str) -> bool {
    let lower = path.to_ascii_lowercase();
    if lower.ends_with(".cnf") || lower.ends_with(".dimacs") {
        return true;
    }
    if lower.ends_with(".smt2") || lower.ends_with(".smt") {
        return false;
    }
    let first = text
        .lines()
        .map(str::trim)
        .find(|l| !l.is_empty() && !l.starts_with('c'));
    matches!(first, Some(l) if l.starts_with("p cnf"))
}

fn run_dimacs(o: &Options, text: &str) -> Result<u8, String> {
    let start = Instant::now();
    let cnf = parse_dimacs(text).map_err(|e| format!("DIMACS parse error: {}", e))?;
    let mut proof_text = String::new();
    let (simp, recon, pstats) = if o.preprocess {
        let p = Preprocessor::new(
            &cnf,
            &[],
            if o.proof.is_some() {
                Some(&mut proof_text)
            } else {
                None
            },
        );
        let (s, r, st) = p.run();
        (s, Some(r), Some(st))
    } else {
        (cnf.clone(), None, None)
    };
    let mut solver = Solver::new();
    if let Some(path) = &o.proof {
        let f = File::create(path).map_err(|e| format!("cannot create '{}': {}", path, e))?;
        let mut w = BufWriter::new(f);
        w.write_all(proof_text.as_bytes())
            .map_err(|e| format!("cannot write proof: {}", e))?;
        solver.set_proof(Box::new(w));
    }
    solver.set_deadline(o.timeout.map(|d| start + d));
    solver.ensure_vars(simp.num_vars);
    for c in &simp.clauses {
        solver.add_clause(c);
    }
    let result = solver.solve(&[]);
    if let Some(mut p) = solver.take_proof() {
        p.flush()
            .map_err(|e| format!("cannot write proof: {}", e))?;
    }
    let out = std::io::stdout();
    let mut out = out.lock();
    let code = match result {
        SolveResult::Sat => {
            let mut model: Vec<bool> = (0..cnf.num_vars)
                .map(|i| solver.model_lit(Var(i as u32).positive()))
                .collect();
            if let Some(r) = &recon {
                r.extend(&mut model);
            }
            if o.check_model {
                for (i, c) in cnf.clauses.iter().enumerate() {
                    if !c
                        .iter()
                        .any(|l: &Lit| model[l.var().index()] == l.is_positive())
                    {
                        return Err(format!("internal error: model violates clause {}", i + 1));
                    }
                }
            }
            let _ = writeln!(out, "s SATISFIABLE");
            let mut line = String::from("v");
            for (i, &b) in model.iter().enumerate() {
                let lit = if b { i as i64 + 1 } else { -(i as i64 + 1) };
                let tok = format!(" {}", lit);
                if line.len() + tok.len() > 78 {
                    let _ = writeln!(out, "{}", line);
                    line = String::from("v");
                }
                line.push_str(&tok);
            }
            let _ = writeln!(out, "{} 0", line);
            10
        }
        SolveResult::Unsat => {
            let _ = writeln!(out, "s UNSATISFIABLE");
            20
        }
        SolveResult::Unknown => {
            let _ = writeln!(out, "s UNKNOWN");
            0
        }
    };
    if o.stats {
        let st = &solver.stats;
        let _ = writeln!(out, "c time {:.3}", start.elapsed().as_secs_f64());
        let _ = writeln!(out, "c vars {} clauses {}", cnf.num_vars, cnf.clauses.len());
        if let Some(ps) = pstats {
            let _ = writeln!(
                out,
                "c preprocess: eliminated {} vars, {} subsumed, {} strengthened, {} -> {} clauses",
                ps.eliminated_vars,
                ps.subsumed,
                ps.strengthened,
                ps.clauses_before,
                ps.clauses_after
            );
        }
        let _ = writeln!(
            out,
            "c conflicts {} decisions {} propagations {} restarts {}",
            st.conflicts, st.decisions, st.propagations, st.restarts
        );
        let _ = writeln!(
            out,
            "c learnt {} (literals {}, minimized away {}) deleted {} reductions {}",
            st.learnt_clauses,
            st.learnt_literals,
            st.minimized_literals,
            st.deleted_clauses,
            st.reductions
        );
    }
    Ok(code)
}

fn run_smt2(o: &Options, text: &str) -> Result<u8, String> {
    let cfg = SolverConfig {
        timeout: o.timeout,
        check_model: o.check_model,
    };
    let mut fe = Frontend::new(cfg);
    let out = std::io::stdout();
    let mut out = out.lock();
    fe.run_script_to(text, &mut out);
    if o.stats {
        let mut err = std::io::stderr();
        for (k, v) in &fe.last_stats {
            let _ = writeln!(err, "; {} {}", k, v);
        }
        if let Some(r) = fe.last_reason() {
            let _ = writeln!(err, "; reason-unknown {}", r);
        }
    }
    Ok(0)
}

fn drat_check(args: &[String]) -> Result<u8, String> {
    if args.len() != 2 {
        return Err("usage: sorrel drat-check <file.cnf> <proof.drat>".into());
    }
    let cnf =
        parse_dimacs(&read_input(&args[0])?).map_err(|e| format!("DIMACS parse error: {}", e))?;
    let proof = read_input(&args[1])?;
    let start = Instant::now();
    match check_drat(&cnf, &proof) {
        Ok(st) => {
            println!("s VERIFIED");
            println!(
                "c lemmas {} deletions {} checked {} rat-checks {} ignored-deletions {} time {:.3}",
                st.lemmas,
                st.deletions,
                st.checked,
                st.rat_checks,
                st.ignored_deletions,
                start.elapsed().as_secs_f64()
            );
            Ok(0)
        }
        Err(e) => {
            println!("s NOT VERIFIED");
            println!("c {}", e);
            Ok(1)
        }
    }
}

fn real_main(args: Vec<String>) -> Result<u8, String> {
    if args.is_empty() || args.iter().any(|a| a == "-h" || a == "--help") {
        print!("{}", USAGE);
        return Ok(if args.is_empty() { 1 } else { 0 });
    }
    if args.iter().any(|a| a == "-V" || a == "--version") {
        println!("sorrel {}", env!("CARGO_PKG_VERSION"));
        return Ok(0);
    }
    if args[0] == "drat-check" {
        return drat_check(&args[1..]);
    }
    let o = parse_args(&args)?;
    let text = read_input(&o.file)?;
    if is_dimacs(&o.file, &text) {
        run_dimacs(&o, &text)
    } else {
        if o.proof.is_some() {
            return Err("--proof is only supported for DIMACS input".into());
        }
        run_smt2(&o, &text)
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    // Deep terms are handled recursively; give the solver a large stack.
    let handle = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || real_main(args))
        .expect("cannot spawn solver thread");
    match handle.join() {
        Ok(Ok(code)) => ExitCode::from(code),
        Ok(Err(e)) => {
            eprintln!("sorrel: {}", e);
            ExitCode::from(2)
        }
        Err(_) => {
            eprintln!("sorrel: internal error");
            ExitCode::from(3)
        }
    }
}
