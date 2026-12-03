//! Reading and writing the DIMACS CNF format.

use crate::lit::Lit;
use std::fmt;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Cnf {
    pub num_vars: usize,
    pub clauses: Vec<Vec<Lit>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DimacsError {
    pub line: usize,
    pub msg: String,
}

impl fmt::Display for DimacsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "line {}: {}", self.line, self.msg)
    }
}

impl std::error::Error for DimacsError {}

/// Parses DIMACS CNF. The header is optional; if present, the variable
/// count is taken as a lower bound. A `%` line ends the input (as in the
/// SATLIB benchmark files).
pub fn parse_dimacs(text: &str) -> Result<Cnf, DimacsError> {
    let mut cnf = Cnf::default();
    let mut cur: Vec<Lit> = Vec::new();
    let mut declared_clauses = None;
    for (i, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        if line.starts_with('%') {
            break;
        }
        if line.starts_with('p') {
            let parts: Vec<&str> = line.split_whitespace().collect();
            if parts.len() != 4 || parts[1] != "cnf" {
                return Err(DimacsError {
                    line: i + 1,
                    msg: "expected 'p cnf <vars> <clauses>'".into(),
                });
            }
            let nv: usize = parts[2].parse().map_err(|_| DimacsError {
                line: i + 1,
                msg: "bad variable count".into(),
            })?;
            let nc: usize = parts[3].parse().map_err(|_| DimacsError {
                line: i + 1,
                msg: "bad clause count".into(),
            })?;
            cnf.num_vars = cnf.num_vars.max(nv);
            declared_clauses = Some(nc);
            continue;
        }
        for tok in line.split_whitespace() {
            let x: i64 = tok.parse().map_err(|_| DimacsError {
                line: i + 1,
                msg: format!("bad literal '{}'", tok),
            })?;
            if x == 0 {
                cnf.clauses.push(std::mem::take(&mut cur));
            } else {
                if x.unsigned_abs() > u32::MAX as u64 / 2 {
                    return Err(DimacsError {
                        line: i + 1,
                        msg: "variable index too large".into(),
                    });
                }
                let l = Lit::from_dimacs(x);
                cnf.num_vars = cnf.num_vars.max(l.var().index() + 1);
                cur.push(l);
            }
        }
    }
    if !cur.is_empty() {
        cnf.clauses.push(cur);
    }
    let _ = declared_clauses;
    Ok(cnf)
}

/// Renders a CNF in DIMACS format.
pub fn write_dimacs(cnf: &Cnf) -> String {
    let mut s = format!("p cnf {} {}\n", cnf.num_vars, cnf.clauses.len());
    for c in &cnf.clauses {
        for l in c {
            s.push_str(&l.to_dimacs().to_string());
            s.push(' ');
        }
        s.push_str("0\n");
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip() {
        let text = "c comment\np cnf 3 2\n1 -2 0\n2 3\n-1 0\n";
        let cnf = parse_dimacs(text).unwrap();
        assert_eq!(cnf.num_vars, 3);
        assert_eq!(cnf.clauses.len(), 2);
        assert_eq!(cnf.clauses[1].len(), 3);
        let again = parse_dimacs(&write_dimacs(&cnf)).unwrap();
        assert_eq!(again, cnf);
    }

    #[test]
    fn errors() {
        assert!(parse_dimacs("p cnf x 1\n").is_err());
        assert!(parse_dimacs("1 a 0\n").is_err());
        let cnf = parse_dimacs("1 2 0\n%\n0\n").unwrap();
        assert_eq!(cnf.clauses.len(), 1);
    }
}
