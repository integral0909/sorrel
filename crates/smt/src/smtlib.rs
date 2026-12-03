//! SMT-LIB 2.6 command interpreter.

use crate::model::Model;
use crate::sexp::{ParseError, Reader, SExp};
use crate::solve::{check_sat, Answer, SolverConfig};
use crate::term::{FunId, Op, Sort, TermId, TermManager};
use sorrel_num::{Int, Rational};
use std::collections::HashMap;
use std::io::Write;
use std::rc::Rc;

#[derive(Clone)]
enum Binding {
    Fun(FunId),
    Macro {
        params: Vec<(String, Sort)>,
        ret: Sort,
        body: SExp,
    },
    Term(TermId),
}

#[derive(Clone)]
struct Assertion {
    term: TermId,
    name: Option<String>,
}

#[derive(Default)]
struct Scope {
    syms: HashMap<String, Binding>,
    sorts: HashMap<String, Sort>,
    assertions: Vec<Assertion>,
}

struct LastResult {
    answer: Answer,
    model: Option<Model>,
    core: Vec<String>,
    reason: Option<String>,
}

pub struct Frontend {
    pub tm: TermManager,
    pub config: SolverConfig,
    scopes: Vec<Scope>,
    print_success: bool,
    produce_unsat_cores: bool,
    last: Option<LastResult>,
    logic: Option<String>,
    /// Value of `(set-info :status ...)`, if given.
    pub expected_status: Option<String>,
    /// Answers of all check-sat commands so far.
    pub answers: Vec<Answer>,
    /// Reason for each `unknown` answer (parallel to `answers`).
    pub reasons: Vec<Option<String>>,
    /// Statistics of the last check-sat.
    pub last_stats: Vec<(String, String)>,
    pub done: bool,
    macro_depth: usize,
}

type Env = Vec<HashMap<String, TermId>>;

fn err<T>(msg: impl Into<String>) -> Result<T, String> {
    Err(msg.into())
}

impl Default for Frontend {
    fn default() -> Self {
        Frontend::new(SolverConfig::default())
    }
}

impl Frontend {
    pub fn new(config: SolverConfig) -> Frontend {
        Frontend {
            tm: TermManager::new(),
            config,
            scopes: vec![Scope::default()],
            print_success: false,
            produce_unsat_cores: false,
            last: None,
            logic: None,
            expected_status: None,
            answers: Vec::new(),
            reasons: Vec::new(),
            last_stats: Vec::new(),
            done: false,
            macro_depth: 0,
        }
    }

    pub fn logic(&self) -> Option<&str> {
        self.logic.as_deref()
    }

    /// Reason for the last `unknown` answer.
    pub fn last_reason(&self) -> Option<&str> {
        self.last.as_ref().and_then(|l| l.reason.as_deref())
    }

    /// Runs a whole script and returns its output.
    pub fn run_script(&mut self, src: &str) -> String {
        let mut out = Vec::new();
        self.run_script_to(src, &mut out);
        String::from_utf8(out).unwrap()
    }

    /// Runs a script, writing responses as they are produced.
    pub fn run_script_to(&mut self, src: &str, out: &mut dyn Write) {
        let mut reader = Reader::new(src);
        while !self.done {
            let line = reader.line();
            match reader.next_sexp() {
                Ok(None) => break,
                Ok(Some(cmd)) => {
                    let mut resp = String::new();
                    if let Err(e) = self.command(&cmd, &mut resp) {
                        resp.push_str(&format!(
                            "(error \"line {}: {}\")\n",
                            line,
                            e.replace('"', "'")
                        ));
                    }
                    let _ = out.write_all(resp.as_bytes());
                    let _ = out.flush();
                }
                Err(ParseError { line, msg }) => {
                    let _ = writeln!(out, "(error \"line {}: {}\")", line, msg);
                    break;
                }
            }
        }
    }

    fn success(&self, out: &mut String) {
        if self.print_success {
            out.push_str("success\n");
        }
    }

    fn command(&mut self, cmd: &SExp, out: &mut String) -> Result<(), String> {
        let Some(items) = cmd.as_list() else {
            return err("expected a command");
        };
        let Some(name) = items.first().and_then(|e| e.as_symbol()) else {
            return err("expected a command name");
        };
        let args = &items[1..];
        match name {
            "set-logic" => {
                self.logic = args.first().and_then(|e| e.as_symbol()).map(String::from);
                self.success(out);
            }
            "set-option" => {
                let key = match args.first() {
                    Some(SExp::Keyword(k)) => k.as_str(),
                    _ => return err("set-option expects a keyword"),
                };
                let val = args.get(1).map(|v| v.to_string()).unwrap_or_default();
                match key {
                    "print-success" => self.print_success = val == "true",
                    "produce-unsat-cores" => self.produce_unsat_cores = val == "true",
                    "produce-models"
                    | "produce-assignments"
                    | "random-seed"
                    | "global-declarations"
                    | "diagnostic-output-channel"
                    | "regular-output-channel"
                    | "verbosity" => {}
                    "timeout" => {
                        if let Ok(ms) = val.parse::<u64>() {
                            self.config.timeout = Some(std::time::Duration::from_millis(ms));
                        }
                    }
                    _ => {
                        out.push_str("unsupported\n");
                        return Ok(());
                    }
                }
                self.success(out);
            }
            "set-info" => {
                if let (Some(SExp::Keyword(k)), Some(v)) = (args.first(), args.get(1)) {
                    if k == "status" {
                        self.expected_status = v.as_symbol().map(String::from);
                    }
                }
                self.success(out);
            }
            "get-info" => {
                let key = match args.first() {
                    Some(SExp::Keyword(k)) => k.as_str(),
                    _ => return err("get-info expects a keyword"),
                };
                match key {
                    "name" => out.push_str("(:name \"sorrel\")\n"),
                    "version" => {
                        out.push_str(&format!("(:version \"{}\")\n", env!("CARGO_PKG_VERSION")))
                    }
                    "authors" => out.push_str("(:authors \"integral0909\")\n"),
                    "reason-unknown" => {
                        let r = self.last_reason().unwrap_or("none").to_string();
                        out.push_str(&format!("(:reason-unknown \"{}\")\n", r.replace('"', "'")));
                    }
                    "all-statistics" => {
                        out.push('(');
                        for (k, v) in &self.last_stats {
                            out.push_str(&format!(":{} {} ", k, v));
                        }
                        out.push_str(")\n");
                    }
                    _ => out.push_str("unsupported\n"),
                }
            }
            "declare-sort" => {
                let n = sym(args.first())?;
                let arity = match args.get(1) {
                    None => 0,
                    Some(SExp::Numeral(k)) => k.parse::<u32>().unwrap_or(1),
                    _ => return err("bad sort arity"),
                };
                if arity != 0 {
                    return err("unsupported: parametric sorts");
                }
                let s = Sort::Uninterpreted(Rc::from(n));
                self.scope().sorts.insert(n.to_string(), s);
                self.success(out);
            }
            "define-sort" => {
                let n = sym(args.first())?;
                match args.get(1).and_then(|e| e.as_list()) {
                    Some([]) => {}
                    _ => return err("unsupported: parametric sort definitions"),
                }
                let body = self.sort(args.get(2).ok_or("missing sort")?)?;
                self.scope().sorts.insert(n.to_string(), body);
                self.success(out);
            }
            "declare-fun" | "declare-const" => {
                let n = sym(args.first())?;
                let (params, ret) = if name == "declare-const" {
                    (Vec::new(), self.sort(args.get(1).ok_or("missing sort")?)?)
                } else {
                    let ps = args
                        .get(1)
                        .and_then(|e| e.as_list())
                        .ok_or("expected parameter sorts")?;
                    let mut sorts = Vec::new();
                    for p in ps {
                        sorts.push(self.sort(p)?);
                    }
                    (sorts, self.sort(args.get(2).ok_or("missing sort")?)?)
                };
                let f = self.tm.declare_fun(n, params, ret);
                self.scope().syms.insert(n.to_string(), Binding::Fun(f));
                self.success(out);
            }
            "define-fun" => {
                let n = sym(args.first())?;
                let ps = args
                    .get(1)
                    .and_then(|e| e.as_list())
                    .ok_or("expected parameters")?;
                let mut params = Vec::new();
                for p in ps {
                    let pl = p.as_list().ok_or("bad parameter")?;
                    if pl.len() != 2 {
                        return err("bad parameter");
                    }
                    params.push((sym(pl.first())?.to_string(), self.sort(&pl[1])?));
                }
                let ret = self.sort(args.get(2).ok_or("missing sort")?)?;
                let body = args.get(3).ok_or("missing body")?.clone();
                if params.is_empty() {
                    let t = self.term(&body, &mut Vec::new())?;
                    if *self.tm.sort(t) != ret {
                        let t2 = self.coerce(t, &ret)?;
                        self.scope().syms.insert(n.to_string(), Binding::Term(t2));
                    } else {
                        self.scope().syms.insert(n.to_string(), Binding::Term(t));
                    }
                } else {
                    // Check the body once with fresh constants for the parameters.
                    let mut env: Env = vec![HashMap::new()];
                    for (pn, ps) in &params {
                        let c = self.tm.fresh_const("param", ps.clone());
                        env[0].insert(pn.clone(), c);
                    }
                    let t = self.term(&body, &mut env)?;
                    self.coerce(t, &ret)?;
                    self.scope()
                        .syms
                        .insert(n.to_string(), Binding::Macro { params, ret, body });
                }
                self.success(out);
            }
            "push" => {
                let n = num_arg(args.first(), 1)?;
                for _ in 0..n {
                    self.scopes.push(Scope::default());
                }
                self.success(out);
            }
            "pop" => {
                let n = num_arg(args.first(), 1)?;
                if n >= self.scopes.len() {
                    return err("pop below the base level");
                }
                for _ in 0..n {
                    self.scopes.pop();
                }
                self.success(out);
            }
            "assert" => {
                let e = args.first().ok_or("assert expects a term")?;
                let (t, name) = self.top_term(e)?;
                if *self.tm.sort(t) != Sort::Bool {
                    return err("asserted term is not Boolean");
                }
                self.scope().assertions.push(Assertion { term: t, name });
                self.success(out);
            }
            "check-sat" => {
                self.do_check(&[], out)?;
            }
            "check-sat-assuming" => {
                let lits = args
                    .first()
                    .and_then(|e| e.as_list())
                    .ok_or("expected a literal list")?;
                let mut assumed = Vec::new();
                for l in lits {
                    let t = self.term(l, &mut Vec::new())?;
                    if *self.tm.sort(t) != Sort::Bool {
                        return err("assumption is not Boolean");
                    }
                    assumed.push((t, l.to_string()));
                }
                self.do_check(&assumed, out)?;
            }
            "get-model" => {
                let m = self.sat_model()?;
                out.push_str(&m.to_smtlib(&self.tm));
                out.push('\n');
            }
            "get-value" => {
                let terms = args
                    .first()
                    .and_then(|e| e.as_list())
                    .ok_or("expected a term list")?;
                let model = self.sat_model()?.clone();
                let mut parts = Vec::new();
                for e in terms {
                    let t = self.term(e, &mut Vec::new())?;
                    let v = model.eval(&self.tm, t)?;
                    parts.push(format!("({} {})", e, v.to_smtlib(self.tm.sort(t))));
                }
                out.push_str(&format!("({})\n", parts.join("\n ")));
            }
            "get-unsat-core" => match &self.last {
                Some(l) if l.answer == Answer::Unsat => {
                    out.push_str(&format!("({})\n", l.core.join(" ")));
                }
                _ => return err("no unsat core available"),
            },
            "get-assertions" => {
                let ts: Vec<String> = self
                    .scopes
                    .iter()
                    .flat_map(|s| s.assertions.iter())
                    .map(|a| self.tm.display(a.term))
                    .collect();
                out.push_str(&format!("({})\n", ts.join("\n ")));
            }
            "echo" => match args.first() {
                Some(SExp::Str(s)) => {
                    out.push_str(&format!("\"{}\"\n", s.replace('"', "\"\"")));
                }
                _ => return err("echo expects a string"),
            },
            "reset" => {
                let cfg = self.config.clone();
                *self = Frontend::new(cfg);
                self.success(out);
            }
            "reset-assertions" => {
                for s in self.scopes.iter_mut() {
                    s.assertions.clear();
                }
                self.scopes.truncate(1);
                self.success(out);
            }
            "exit" => {
                self.done = true;
            }
            "get-option" | "get-assignment" | "get-proof" | "declare-datatypes"
            | "declare-datatype" | "define-fun-rec" | "define-funs-rec" => {
                return err(format!("unsupported command '{}'", name));
            }
            _ => return err(format!("unknown command '{}'", name)),
        }
        Ok(())
    }

    fn sat_model(&self) -> Result<&Model, String> {
        match &self.last {
            Some(LastResult {
                answer: Answer::Sat,
                model: Some(m),
                ..
            }) => Ok(m),
            _ => err("no model available (the last check-sat was not sat)"),
        }
    }

    fn do_check(&mut self, assumed: &[(TermId, String)], out: &mut String) -> Result<(), String> {
        let mut hard = Vec::new();
        let mut soft = Vec::new();
        let mut names = Vec::new();
        for s in &self.scopes {
            for a in &s.assertions {
                match (&a.name, self.produce_unsat_cores) {
                    (Some(n), true) => {
                        soft.push(a.term);
                        names.push(n.clone());
                    }
                    _ => hard.push(a.term),
                }
            }
        }
        for (t, text) in assumed {
            soft.push(*t);
            names.push(text.clone());
        }
        let outcome = check_sat(&mut self.tm, &hard, &soft, &self.config);
        if let (Answer::Unknown, Ok(_)) = (outcome.answer, std::env::var("SORREL_DEBUG")) {
            eprintln!("unknown: {:?}", outcome.reason);
        }
        out.push_str(outcome.answer.as_str());
        out.push('\n');
        let core = outcome.core.iter().map(|&i| names[i].clone()).collect();
        self.answers.push(outcome.answer);
        self.reasons.push(outcome.reason.clone());
        self.last_stats = outcome.stats;
        self.last = Some(LastResult {
            answer: outcome.answer,
            model: outcome.model,
            core,
            reason: outcome.reason,
        });
        Ok(())
    }

    fn scope(&mut self) -> &mut Scope {
        self.scopes.last_mut().unwrap()
    }

    fn lookup(&self, name: &str) -> Option<&Binding> {
        self.scopes.iter().rev().find_map(|s| s.syms.get(name))
    }

    fn lookup_sort(&self, name: &str) -> Option<&Sort> {
        self.scopes.iter().rev().find_map(|s| s.sorts.get(name))
    }

    fn sort(&self, e: &SExp) -> Result<Sort, String> {
        match e {
            SExp::Symbol(s) => match s.as_str() {
                "Bool" => Ok(Sort::Bool),
                "Int" => Ok(Sort::Int),
                "Real" => Ok(Sort::Real),
                _ => self
                    .lookup_sort(s)
                    .cloned()
                    .ok_or_else(|| format!("unknown sort '{}'", s)),
            },
            SExp::List(l) => {
                if l.len() == 3 && l[0].is_symbol("_") && l[1].is_symbol("BitVec") {
                    if let SExp::Numeral(n) = &l[2] {
                        let w: u32 = n.parse().map_err(|_| "bad bit-vector width")?;
                        if w == 0 {
                            return err("bit-vector width must be positive");
                        }
                        return Ok(Sort::BitVec(w));
                    }
                }
                if l.len() == 3 && l[0].is_symbol("Array") {
                    return Ok(Sort::array(self.sort(&l[1])?, self.sort(&l[2])?));
                }
                err(format!("unknown sort {}", e))
            }
            _ => err(format!("unknown sort {}", e)),
        }
    }

    /// Elaborates the term of an assertion, returning its `:named` label.
    fn top_term(&mut self, e: &SExp) -> Result<(TermId, Option<String>), String> {
        if let Some(l) = e.as_list() {
            if l.len() >= 2 && l[0].is_symbol("!") {
                let t = self.term(e, &mut Vec::new())?;
                let mut name = None;
                let mut i = 2;
                while i + 1 < l.len() {
                    if l[i] == SExp::Keyword("named".into()) {
                        name = l[i + 1].as_symbol().map(String::from);
                    }
                    i += 2;
                }
                return Ok((t, name));
            }
        }
        Ok((self.term(e, &mut Vec::new())?, None))
    }

    fn coerce(&mut self, t: TermId, target: &Sort) -> Result<TermId, String> {
        let s = self.tm.sort(t).clone();
        if s == *target {
            return Ok(t);
        }
        if s == Sort::Int && *target == Sort::Real {
            return self.mk_to_real(t);
        }
        err(format!("expected sort {} but got {}", target, s))
    }

    fn mk_to_real(&mut self, t: TermId) -> Result<TermId, String> {
        if let Op::IntConst(v) = self.tm.op(t) {
            let r = Rational::from_int(v.clone());
            return Ok(self.tm.mk_real(r));
        }
        self.tm.mk(Op::ToReal, vec![t])
    }

    /// Makes arithmetic arguments share a sort (Int is promoted to Real).
    fn unify_arith(&mut self, args: Vec<TermId>) -> Result<Vec<TermId>, String> {
        let any_real = args.iter().any(|&a| *self.tm.sort(a) == Sort::Real);
        if !any_real {
            return Ok(args);
        }
        args.into_iter()
            .map(|a| {
                if *self.tm.sort(a) == Sort::Int {
                    self.mk_to_real(a)
                } else {
                    Ok(a)
                }
            })
            .collect()
    }

    fn term(&mut self, e: &SExp, env: &mut Env) -> Result<TermId, String> {
        match e {
            SExp::Numeral(n) => {
                let v = Int::parse(n).ok_or("bad numeral")?;
                Ok(self.tm.mk_int(v))
            }
            SExp::Decimal(d) => {
                let v = Rational::parse(d).ok_or("bad decimal")?;
                Ok(self.tm.mk_real(v))
            }
            SExp::Hex(h) => {
                let v = Int::parse_radix(h, 16).ok_or("bad hex literal")?;
                Ok(self.tm.mk_bv(v, 4 * h.len() as u32))
            }
            SExp::Binary(b) => {
                let v = Int::parse_radix(b, 2).ok_or("bad binary literal")?;
                Ok(self.tm.mk_bv(v, b.len() as u32))
            }
            SExp::Symbol(s) => self.symbol(s, env),
            SExp::List(l) => self.list(l, env),
            _ => err(format!("unexpected '{}' in a term", e)),
        }
    }

    fn symbol(&mut self, s: &str, env: &mut Env) -> Result<TermId, String> {
        for scope in env.iter().rev() {
            if let Some(&t) = scope.get(s) {
                return Ok(t);
            }
        }
        match s {
            "true" => return Ok(self.tm.tru()),
            "false" => return Ok(self.tm.fls()),
            _ => {}
        }
        match self.lookup(s).cloned() {
            Some(Binding::Fun(f)) => {
                if !self.tm.fun(f).args.is_empty() {
                    return err(format!("'{}' expects arguments", s));
                }
                Ok(self.tm.mk_const(f))
            }
            Some(Binding::Term(t)) => Ok(t),
            Some(Binding::Macro { .. }) => err(format!("'{}' expects arguments", s)),
            None => err(format!("unknown symbol '{}'", s)),
        }
    }

    fn list(&mut self, l: &[SExp], env: &mut Env) -> Result<TermId, String> {
        if l.is_empty() {
            return err("empty application");
        }
        // Special forms.
        if let Some(head) = l[0].as_symbol() {
            match head {
                "let" => {
                    let binds = l.get(1).and_then(|b| b.as_list()).ok_or("bad let")?;
                    let mut scope = HashMap::new();
                    for b in binds {
                        let bl = b.as_list().ok_or("bad let binding")?;
                        if bl.len() != 2 {
                            return err("bad let binding");
                        }
                        let t = self.term(&bl[1], env)?;
                        scope.insert(sym(bl.first())?.to_string(), t);
                    }
                    env.push(scope);
                    let r = self.term(l.get(2).ok_or("let without body")?, env);
                    env.pop();
                    return r;
                }
                "!" => {
                    let t = self.term(l.get(1).ok_or("bad annotation")?, env)?;
                    let mut i = 2;
                    while i + 1 < l.len() {
                        if l[i] == SExp::Keyword("named".into()) {
                            let n = sym(l.get(i + 1))?;
                            self.scope().syms.insert(n.to_string(), Binding::Term(t));
                        }
                        i += 2;
                    }
                    return Ok(t);
                }
                "_" => return self.indexed_const(l),
                "forall" | "exists" => return err("unsupported: quantifiers"),
                "match" => return err("unsupported: match"),
                _ => {}
            }
        }
        // ((as const (Array I E)) v)
        if let Some(h) = l[0].as_list() {
            if h.len() == 3 && h[0].is_symbol("as") && h[1].is_symbol("const") {
                return err("unsupported: constant arrays");
            }
        }
        let mut args = Vec::with_capacity(l.len() - 1);
        for a in &l[1..] {
            args.push(self.term(a, env)?);
        }
        match &l[0] {
            SExp::Symbol(f) => self.apply(f, args),
            SExp::List(h) if h.len() >= 2 && h[0].is_symbol("_") => {
                let name = sym(h.get(1))?;
                let idx: Vec<u32> = h[2..]
                    .iter()
                    .map(|x| match x {
                        SExp::Numeral(n) => n.parse::<u32>().map_err(|_| "bad index".to_string()),
                        _ => Err("bad index".to_string()),
                    })
                    .collect::<Result<_, _>>()?;
                let op = match (name, idx.as_slice()) {
                    ("extract", [i, j]) => Op::Extract(*i, *j),
                    ("zero_extend", [k]) => Op::ZeroExtend(*k),
                    ("sign_extend", [k]) => Op::SignExtend(*k),
                    ("rotate_left", [k]) => Op::RotateLeft(*k),
                    ("rotate_right", [k]) => Op::RotateRight(*k),
                    ("repeat", [k]) => Op::Repeat(*k),
                    _ => return err(format!("unknown indexed operator '{}'", name)),
                };
                if args.len() != 1 {
                    return err(format!("'{}' expects one argument", name));
                }
                self.tm.mk(op, args)
            }
            other => err(format!("bad function position '{}'", other)),
        }
    }

    fn indexed_const(&mut self, l: &[SExp]) -> Result<TermId, String> {
        // (_ bvN w)
        if l.len() == 3 {
            if let (Some(name), SExp::Numeral(w)) = (l[1].as_symbol(), &l[2]) {
                if let Some(digits) = name.strip_prefix("bv") {
                    let v = Int::parse(digits).ok_or("bad bit-vector literal")?;
                    let w: u32 = w.parse().map_err(|_| "bad width")?;
                    if w == 0 {
                        return err("bit-vector width must be positive");
                    }
                    return Ok(self.tm.mk_bv(v, w));
                }
            }
        }
        err("unsupported indexed term")
    }

    fn chain(&mut self, op: Op, args: Vec<TermId>) -> Result<TermId, String> {
        if args.len() < 2 {
            return err(format!("'{}' expects at least two arguments", op.name()));
        }
        let mut parts = Vec::new();
        for w in args.windows(2) {
            parts.push(self.tm.mk(op.clone(), vec![w[0], w[1]])?);
        }
        Ok(self.tm.mk_and(parts))
    }

    fn apply(&mut self, f: &str, args: Vec<TermId>) -> Result<TermId, String> {
        let bv_op = |name: &str| -> Option<Op> {
            Some(match name {
                "bvnot" => Op::BvNot,
                "bvand" => Op::BvAnd,
                "bvor" => Op::BvOr,
                "bvxor" => Op::BvXor,
                "bvnand" => Op::BvNand,
                "bvnor" => Op::BvNor,
                "bvxnor" => Op::BvXnor,
                "bvneg" => Op::BvNeg,
                "bvadd" => Op::BvAdd,
                "bvsub" => Op::BvSub,
                "bvmul" => Op::BvMul,
                "bvudiv" => Op::BvUdiv,
                "bvurem" => Op::BvUrem,
                "bvsdiv" => Op::BvSdiv,
                "bvsrem" => Op::BvSrem,
                "bvsmod" => Op::BvSmod,
                "bvshl" => Op::BvShl,
                "bvlshr" => Op::BvLshr,
                "bvashr" => Op::BvAshr,
                "bvult" => Op::BvUlt,
                "bvule" => Op::BvUle,
                "bvugt" => Op::BvUgt,
                "bvuge" => Op::BvUge,
                "bvslt" => Op::BvSlt,
                "bvsle" => Op::BvSle,
                "bvsgt" => Op::BvSgt,
                "bvsge" => Op::BvSge,
                "bvcomp" => Op::BvComp,
                "concat" => Op::Concat,
                _ => return None,
            })
        };
        match f {
            "not" => self.tm.mk(Op::Not, args),
            "and" => self.tm.mk(Op::And, args),
            "or" => self.tm.mk(Op::Or, args),
            "xor" => self.tm.mk(Op::Xor, args),
            "=>" => self.tm.mk(Op::Implies, args),
            "ite" => {
                if args.len() != 3 {
                    return err("ite expects three arguments");
                }
                let mut a = args;
                if self.tm.sort(a[1]).is_arith() && self.tm.sort(a[2]).is_arith() {
                    let u = self.unify_arith(vec![a[1], a[2]])?;
                    a[1] = u[0];
                    a[2] = u[1];
                }
                self.tm.mk(Op::Ite, a)
            }
            "=" | "distinct" => {
                let args = if args.iter().all(|&a| self.tm.sort(a).is_arith()) {
                    self.unify_arith(args)?
                } else {
                    args
                };
                let op = if f == "=" { Op::Eq } else { Op::Distinct };
                if args.len() > 2 && op == Op::Eq {
                    return self.chain(Op::Eq, args);
                }
                self.tm.mk(op, args)
            }
            "+" | "*" => {
                let args = self.unify_arith(args)?;
                if args.len() == 1 {
                    return Ok(args[0]);
                }
                self.tm.mk(if f == "+" { Op::Add } else { Op::Mul }, args)
            }
            "-" => {
                let args = self.unify_arith(args)?;
                if args.len() == 1 {
                    if let Op::IntConst(v) = self.tm.op(args[0]) {
                        let v = -v.clone();
                        return Ok(self.tm.mk_int(v));
                    }
                    if let Op::RealConst(v) = self.tm.op(args[0]) {
                        let v = -v.clone();
                        return Ok(self.tm.mk_real(v));
                    }
                    return self.tm.mk(Op::Neg, args);
                }
                self.tm.mk(Op::Sub, args)
            }
            "/" => {
                let mut a = Vec::new();
                for x in args {
                    a.push(self.coerce(x, &Sort::Real)?);
                }
                // Fold constant fractions such as (/ 1 3) right away.
                if a.len() == 2 {
                    if let (Op::RealConst(n), Op::RealConst(d)) =
                        (self.tm.op(a[0]), self.tm.op(a[1]))
                    {
                        if !d.is_zero() {
                            let q = n / d;
                            return Ok(self.tm.mk_real(q));
                        }
                    }
                }
                self.tm.mk(Op::Div, a)
            }
            "div" => self.tm.mk(Op::IntDiv, args),
            "mod" => self.tm.mk(Op::Mod, args),
            "abs" => self.tm.mk(Op::Abs, args),
            "to_real" => self.tm.mk(Op::ToReal, args),
            "to_int" | "is_int" => err(format!("unsupported: {}", f)),
            "<=" | "<" | ">=" | ">" => {
                let args = self.unify_arith(args)?;
                let op = match f {
                    "<=" => Op::Le,
                    "<" => Op::Lt,
                    ">=" => Op::Ge,
                    _ => Op::Gt,
                };
                self.chain(op, args)
            }
            "select" => self.tm.mk(Op::Select, args),
            "store" => self.tm.mk(Op::Store, args),
            _ => {
                if let Some(op) = bv_op(f) {
                    // n-ary associative forms
                    if args.len() > 2
                        && matches!(
                            op,
                            Op::BvAnd | Op::BvOr | Op::BvXor | Op::BvAdd | Op::BvMul | Op::Concat
                        )
                    {
                        let mut acc = args[0];
                        for &b in &args[1..] {
                            acc = self.tm.mk(op.clone(), vec![acc, b])?;
                        }
                        return Ok(acc);
                    }
                    return self.tm.mk(op, args);
                }
                match self.lookup(f).cloned() {
                    Some(Binding::Fun(fid)) => {
                        let decl = self.tm.fun(fid).clone();
                        if decl.args.len() != args.len() {
                            return err(format!("'{}' expects {} arguments", f, decl.args.len()));
                        }
                        let mut a = Vec::new();
                        for (x, s) in args.into_iter().zip(decl.args.iter()) {
                            a.push(self.coerce(x, s)?);
                        }
                        self.tm.mk(Op::Uf(fid), a)
                    }
                    Some(Binding::Macro { params, ret, body }) => {
                        if params.len() != args.len() {
                            return err(format!("'{}' expects {} arguments", f, params.len()));
                        }
                        if self.macro_depth > 200 {
                            return err("define-fun expansion is too deep");
                        }
                        let mut scope = HashMap::new();
                        for ((pn, ps), x) in params.iter().zip(args) {
                            let x = self.coerce(x, ps)?;
                            scope.insert(pn.clone(), x);
                        }
                        let mut env = vec![scope];
                        self.macro_depth += 1;
                        let r = self.term(&body, &mut env);
                        self.macro_depth -= 1;
                        let r = r?;
                        self.coerce(r, &ret)
                    }
                    Some(Binding::Term(_)) => err(format!("'{}' is not a function", f)),
                    None => err(format!("unknown function '{}'", f)),
                }
            }
        }
    }
}

fn sym(e: Option<&SExp>) -> Result<&str, String> {
    e.and_then(|x| x.as_symbol())
        .ok_or_else(|| "expected a symbol".to_string())
}

fn num_arg(e: Option<&SExp>, default: usize) -> Result<usize, String> {
    match e {
        None => Ok(default),
        Some(SExp::Numeral(n)) => n.parse().map_err(|_| "bad numeral".to_string()),
        _ => err("expected a numeral"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> String {
        Frontend::default().run_script(src)
    }

    #[test]
    fn propositional() {
        let out = run("(declare-const p Bool)(declare-const q Bool)\
                       (assert (and p (not q)))(check-sat)(get-value (p q))\
                       (assert (=> p q))(check-sat)");
        assert_eq!(out, "sat\n((p true)\n (q false))\nunsat\n");
    }

    #[test]
    fn push_pop_and_scoping() {
        let out = run(
            "(declare-const p Bool)(push 1)(assert p)(assert (not p))(check-sat)\
                       (pop 1)(check-sat)(push)(declare-const r Bool)(pop)(assert r)",
        );
        assert!(out.starts_with("unsat\nsat\n(error"), "{}", out);
    }

    #[test]
    fn unsat_core_and_assumptions() {
        let out = run("(set-option :produce-unsat-cores true)\
            (declare-const a Bool)(declare-const b Bool)(declare-const c Bool)\
            (assert (! (=> a b) :named ab))(assert (! (=> b c) :named bc))(assert (! (not c) :named nc))\
            (assert (! (or a c b) :named any))(check-sat)(get-unsat-core)\
            (check-sat-assuming ((not a)))");
        let lines: Vec<&str> = out.lines().collect();
        assert_eq!(lines[0], "unsat");
        assert!(
            lines[1].contains("bc") && lines[1].contains("nc"),
            "{}",
            out
        );
        assert_eq!(lines[2], "unsat");
    }

    #[test]
    fn macros_let_and_errors() {
        let out = run(
            "(declare-const x Int)(define-fun twice ((y Int)) Int (* 2 y))\
            (assert (let ((z (twice x))) (= z 6)))(check-sat)(get-value (x (twice x)))\
            (assert (foo x))(get-model)",
        );
        assert!(
            out.starts_with("sat\n((x 3)\n ((twice x) 6))\n(error"),
            "{}",
            out
        );
    }
}
