; expect: sat unsat
(set-logic QF_BV)
(declare-const x (_ BitVec 16))
(assert (bvult (bvadd x #x0001) x))
(check-sat)
(assert (not (= x #xffff)))
(check-sat)
