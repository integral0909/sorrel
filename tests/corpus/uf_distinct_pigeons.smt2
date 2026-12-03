; expect: unsat
; Four distinct values cannot all be one of three constants.
(set-logic QF_UF)
(declare-sort U 0)
(declare-const c1 U) (declare-const c2 U) (declare-const c3 U)
(declare-const x1 U) (declare-const x2 U) (declare-const x3 U) (declare-const x4 U)
(assert (distinct x1 x2 x3 x4))
(assert (or (= x1 c1) (= x1 c2) (= x1 c3)))
(assert (or (= x2 c1) (= x2 c2) (= x2 c3)))
(assert (or (= x3 c1) (= x3 c2) (= x3 c3)))
(assert (or (= x4 c1) (= x4 c2) (= x4 c3)))
(check-sat)
