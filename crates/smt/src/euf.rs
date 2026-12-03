//! Congruence closure for equality with uninterpreted functions (EUF).
//!
//! The data structure follows Nieuwenhuis and Oliveras ("Fast congruence
//! closure and extensions"): a union-find with explicit class lists, use
//! lists of parent applications, a signature table for congruence
//! detection, and a proof forest that records why two nodes were merged.
//! Explanations are produced by walking the proof forest between two
//! nodes; congruence edges are explained recursively through their
//! arguments.
//!
//! Every change is recorded on an undo trail so the closure can follow
//! the SAT solver's backtracking.

use sorrel_sat::Lit;
use std::collections::HashMap;

pub type Node = u32;
const NIL: u32 = u32::MAX;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reason {
    Axiom,
    Lit(Lit),
    Cong(Node, Node),
}

enum Undo {
    Proof(Node, Node, Reason),
    Merge {
        big: Node,
        small: Node,
        uses_len: usize,
    },
    Sig(Vec<u32>, Option<Node>),
    Diseq(Node, Node),
}

#[derive(Clone, Copy, Debug)]
struct EqAtom {
    a: Node,
    b: Node,
    lit: Lit,
}

#[derive(Default)]
pub struct Euf {
    func: Vec<u32>,
    args: Vec<Vec<Node>>,
    root: Vec<Node>,
    next: Vec<Node>,
    size: Vec<u32>,
    pparent: Vec<Node>,
    preason: Vec<Reason>,
    uses: Vec<Vec<Node>>,
    node_diseqs: Vec<Vec<u32>>,
    node_atoms: Vec<Vec<u32>>,
    diseqs: Vec<(Node, Node, Option<Lit>)>,
    atoms: Vec<EqAtom>,
    sig: HashMap<Vec<u32>, Node>,
    trail: Vec<Undo>,
    marks: Vec<usize>,
    pending: Vec<(Node, Node, Reason)>,
    props: HashMap<Lit, (Node, Node)>,
    stamp: Vec<u32>,
    cur_stamp: u32,
    edge_stamp: Vec<u32>,
    /// Literals propagated since the last drain.
    pub out_props: Vec<Lit>,
    pub merges: u64,
}

impl Euf {
    pub fn new() -> Euf {
        Euf::default()
    }

    pub fn num_nodes(&self) -> usize {
        self.root.len()
    }

    pub fn root(&self, n: Node) -> Node {
        self.root[n as usize]
    }

    pub fn level(&self) -> usize {
        self.marks.len()
    }

    fn signature(&self, n: Node) -> Vec<u32> {
        let mut key = Vec::with_capacity(self.args[n as usize].len() + 1);
        key.push(self.func[n as usize]);
        for &a in &self.args[n as usize] {
            key.push(self.root[a as usize]);
        }
        key
    }

    /// Adds a node for a constant (`args` empty) or an application. Must
    /// be called before search starts (at decision level zero).
    pub fn add_node(&mut self, func: u32, args: Vec<Node>) -> Node {
        assert!(self.marks.is_empty(), "nodes must be added at level 0");
        let n = self.root.len() as Node;
        self.func.push(func);
        self.root.push(n);
        self.next.push(n);
        self.size.push(1);
        self.pparent.push(NIL);
        self.preason.push(Reason::Axiom);
        self.uses.push(Vec::new());
        self.node_diseqs.push(Vec::new());
        self.node_atoms.push(Vec::new());
        self.stamp.push(0);
        self.edge_stamp.push(0);
        self.args.push(args.clone());
        if !args.is_empty() {
            let mut seen_roots: Vec<Node> = Vec::new();
            for &a in &args {
                let r = self.root[a as usize];
                if !seen_roots.contains(&r) {
                    seen_roots.push(r);
                    self.uses[r as usize].push(n);
                }
            }
            let key = self.signature(n);
            match self.sig.get(&key) {
                Some(&q) => {
                    self.pending.push((n, q, Reason::Cong(n, q)));
                    let _ = self.process_pending();
                }
                None => {
                    self.sig.insert(key, n);
                }
            }
        }
        n
    }

    /// Registers an equality atom whose literal `lit` is true iff a = b.
    pub fn add_eq_atom(&mut self, a: Node, b: Node, lit: Lit) {
        let id = self.atoms.len() as u32;
        self.atoms.push(EqAtom { a, b, lit });
        self.node_atoms[a as usize].push(id);
        self.node_atoms[b as usize].push(id);
        if self.root(a) == self.root(b) {
            self.props.insert(lit, (a, b));
            self.out_props.push(lit);
        }
    }

    /// Adds a permanent disequality (e.g. true != false).
    pub fn add_axiom_diseq(&mut self, a: Node, b: Node) {
        let id = self.diseqs.len() as u32;
        self.diseqs.push((a, b, None));
        self.node_diseqs[a as usize].push(id);
        self.node_diseqs[b as usize].push(id);
    }

    pub fn push_level(&mut self) {
        self.marks.push(self.trail.len());
    }

    pub fn backtrack(&mut self, level: usize) {
        if self.marks.len() <= level {
            return;
        }
        let target = self.marks[level];
        self.marks.truncate(level);
        self.pending.clear();
        while self.trail.len() > target {
            match self.trail.pop().unwrap() {
                Undo::Proof(n, p, r) => {
                    self.pparent[n as usize] = p;
                    self.preason[n as usize] = r;
                }
                Undo::Merge {
                    big,
                    small,
                    uses_len,
                } => {
                    self.next.swap(big as usize, small as usize);
                    let mut n = small;
                    loop {
                        self.root[n as usize] = small;
                        n = self.next[n as usize];
                        if n == small {
                            break;
                        }
                    }
                    self.size[big as usize] -= self.size[small as usize];
                    self.uses[big as usize].truncate(uses_len);
                }
                Undo::Sig(key, prev) => match prev {
                    Some(p) => {
                        self.sig.insert(key, p);
                    }
                    None => {
                        self.sig.remove(&key);
                    }
                },
                Undo::Diseq(a, b) => {
                    self.node_diseqs[a as usize].pop();
                    self.node_diseqs[b as usize].pop();
                    self.diseqs.pop();
                }
            }
        }
    }

    /// Asserts a = b because of the true literal `lit`.
    pub fn assert_eq(&mut self, a: Node, b: Node, lit: Lit) -> Result<(), Vec<Lit>> {
        self.pending.push((a, b, Reason::Lit(lit)));
        self.process_pending()
    }

    /// Asserts a != b; `eq_lit` is the (false) literal of the equality.
    pub fn assert_diseq(&mut self, a: Node, b: Node, eq_lit: Lit) -> Result<(), Vec<Lit>> {
        let id = self.diseqs.len() as u32;
        self.diseqs.push((a, b, Some(eq_lit)));
        self.node_diseqs[a as usize].push(id);
        self.node_diseqs[b as usize].push(id);
        self.trail.push(Undo::Diseq(a, b));
        if self.root(a) == self.root(b) {
            return Err(self.diseq_conflict(a, b, Some(eq_lit)));
        }
        Ok(())
    }

    fn diseq_conflict(&mut self, a: Node, b: Node, lit: Option<Lit>) -> Vec<Lit> {
        let mut expl = Vec::new();
        self.explain(a, b, &mut expl);
        let mut clause: Vec<Lit> = expl.into_iter().map(|l| !l).collect();
        if let Some(l) = lit {
            clause.push(l);
        }
        clause.sort();
        clause.dedup();
        clause
    }

    fn reroot(&mut self, a: Node) {
        let mut prev = NIL;
        let mut prev_reason = Reason::Axiom;
        let mut cur = a;
        while cur != NIL {
            let next = self.pparent[cur as usize];
            let r = self.preason[cur as usize];
            self.trail.push(Undo::Proof(cur, next, r));
            self.pparent[cur as usize] = prev;
            self.preason[cur as usize] = prev_reason;
            prev = cur;
            prev_reason = r;
            cur = next;
        }
    }

    fn class_members(&self, r: Node) -> Vec<Node> {
        let mut out = vec![r];
        let mut n = self.next[r as usize];
        while n != r {
            out.push(n);
            n = self.next[n as usize];
        }
        out
    }

    fn process_pending(&mut self) -> Result<(), Vec<Lit>> {
        while let Some((a, b, reason)) = self.pending.pop() {
            let (ra, rb) = (self.root(a), self.root(b));
            if ra == rb {
                continue;
            }
            self.merges += 1;
            self.reroot(a);
            self.trail.push(Undo::Proof(a, NIL, Reason::Axiom));
            self.pparent[a as usize] = b;
            self.preason[a as usize] = reason;
            let (big, small) = if self.size[ra as usize] >= self.size[rb as usize] {
                (ra, rb)
            } else {
                (rb, ra)
            };
            let members = self.class_members(small);
            for &n in &members {
                self.root[n as usize] = big;
            }
            self.next.swap(big as usize, small as usize);
            self.size[big as usize] += self.size[small as usize];
            self.trail.push(Undo::Merge {
                big,
                small,
                uses_len: self.uses[big as usize].len(),
            });
            let parents = self.uses[small as usize].clone();
            for &p in &parents {
                let key = self.signature(p);
                match self.sig.get(&key) {
                    Some(&q) => {
                        if self.root(q) != self.root(p) {
                            self.pending.push((p, q, Reason::Cong(p, q)));
                        }
                    }
                    None => {
                        self.trail.push(Undo::Sig(key.clone(), None));
                        self.sig.insert(key, p);
                    }
                }
            }
            self.uses[big as usize].extend(parents);
            // Disequality conflicts.
            for &n in &members {
                for i in 0..self.node_diseqs[n as usize].len() {
                    let d = self.node_diseqs[n as usize][i];
                    let (x, y, lit) = self.diseqs[d as usize];
                    if self.root(x) == self.root(y) {
                        self.pending.clear();
                        return Err(self.diseq_conflict(x, y, lit));
                    }
                }
            }
            // Equality propagation.
            for &n in &members {
                for i in 0..self.node_atoms[n as usize].len() {
                    let at = self.atoms[self.node_atoms[n as usize][i] as usize];
                    if self.root(at.a) == self.root(at.b) {
                        self.props.insert(at.lit, (at.a, at.b));
                        self.out_props.push(at.lit);
                    }
                }
            }
        }
        Ok(())
    }

    fn lca(&mut self, x: Node, y: Node) -> Node {
        self.cur_stamp += 1;
        let s = self.cur_stamp;
        let mut n = x;
        while n != NIL {
            self.stamp[n as usize] = s;
            n = self.pparent[n as usize];
        }
        let mut m = y;
        while m != NIL {
            if self.stamp[m as usize] == s {
                return m;
            }
            m = self.pparent[m as usize];
        }
        panic!("explain: nodes are not connected");
    }

    /// Pushes the literals that imply a = b (which must currently hold).
    pub fn explain(&mut self, a: Node, b: Node, out: &mut Vec<Lit>) {
        self.cur_stamp += 1;
        let edge_s = self.cur_stamp;
        let mut todo = vec![(a, b)];
        while let Some((x, y)) = todo.pop() {
            if x == y {
                continue;
            }
            let l = self.lca(x, y);
            for start in [x, y] {
                let mut n = start;
                while n != l {
                    if self.edge_stamp[n as usize] != edge_s {
                        self.edge_stamp[n as usize] = edge_s;
                        match self.preason[n as usize] {
                            Reason::Axiom => {}
                            Reason::Lit(lit) => out.push(lit),
                            Reason::Cong(p, q) => {
                                for i in 0..self.args[p as usize].len() {
                                    todo.push((self.args[p as usize][i], self.args[q as usize][i]));
                                }
                            }
                        }
                    }
                    n = self.pparent[n as usize];
                }
            }
        }
    }

    /// Explanation for a literal this module propagated.
    pub fn explain_prop(&mut self, lit: Lit, out: &mut Vec<Lit>) -> bool {
        match self.props.get(&lit).copied() {
            Some((a, b)) => {
                self.explain(a, b, out);
                true
            }
            None => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sorrel_sat::Var;

    fn lit(i: u32) -> Lit {
        Var(i).positive()
    }

    #[test]
    fn congruence_and_explanation() {
        // a, b, c constants; f(a), f(b), g(f(a)), g(f(b))
        let mut e = Euf::new();
        let a = e.add_node(0, vec![]);
        let b = e.add_node(1, vec![]);
        let c = e.add_node(2, vec![]);
        let fa = e.add_node(10, vec![a]);
        let fb = e.add_node(10, vec![b]);
        let gfa = e.add_node(11, vec![fa]);
        let gfb = e.add_node(11, vec![fb]);
        e.add_eq_atom(gfa, gfb, lit(9));
        e.push_level();
        e.assert_eq(a, c, lit(1)).unwrap();
        e.push_level();
        e.assert_eq(c, b, lit(2)).unwrap();
        assert_eq!(e.root(gfa), e.root(gfb));
        assert!(e.out_props.contains(&lit(9)));
        let mut out = Vec::new();
        e.explain_prop(lit(9), &mut out);
        out.sort();
        assert_eq!(out, vec![lit(1), lit(2)]);
        e.backtrack(1);
        assert_ne!(e.root(gfa), e.root(gfb));
        assert_eq!(e.root(a), e.root(c));
        e.backtrack(0);
        assert_ne!(e.root(a), e.root(c));
    }

    #[test]
    fn disequality_conflict() {
        let mut e = Euf::new();
        let a = e.add_node(0, vec![]);
        let b = e.add_node(1, vec![]);
        let fa = e.add_node(10, vec![a]);
        let fb = e.add_node(10, vec![b]);
        e.push_level();
        e.assert_diseq(fa, fb, lit(5)).unwrap();
        let err = e.assert_eq(a, b, lit(3)).unwrap_err();
        let mut err = err;
        err.sort();
        assert_eq!(err, vec![!lit(3), lit(5)]);
        e.backtrack(0);
        e.push_level();
        e.assert_eq(a, b, lit(3)).unwrap();
        assert!(e.assert_diseq(fa, fb, lit(5)).is_err());
    }

    #[test]
    fn many_merges_and_backtracking() {
        let mut e = Euf::new();
        let n: Vec<Node> = (0..50).map(|i| e.add_node(i, vec![])).collect();
        let f: Vec<Node> = n.iter().map(|&x| e.add_node(100, vec![x])).collect();
        e.push_level();
        for i in 0..49 {
            e.assert_eq(n[i], n[i + 1], lit(i as u32)).unwrap();
        }
        assert_eq!(e.root(f[0]), e.root(f[49]));
        let mut out = Vec::new();
        e.explain(f[0], f[49], &mut out);
        out.sort();
        out.dedup();
        assert_eq!(out.len(), 49);
        e.backtrack(0);
        for &fi in &f {
            assert_eq!(e.root(fi), fi);
        }
    }
}
