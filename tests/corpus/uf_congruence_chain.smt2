; expect: unsat
(set-logic QF_UF)
(declare-sort U 0)
(declare-fun f (U) U)
(declare-const a U) (declare-const b U) (declare-const c U) (declare-const d U)
(assert (= a b)) (assert (= b c)) (assert (= c d))
(assert (not (= (f (f a)) (f (f d)))))
(check-sat)
