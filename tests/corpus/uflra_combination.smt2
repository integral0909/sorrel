; expect: unsat
; The classic Nelson-Oppen example: x <= y, y <= x + f(0), P(h(x) - h(y)), not P(0), f(0) = 0.
(set-logic QF_UFLRA)
(declare-fun f (Real) Real)
(declare-fun h (Real) Real)
(declare-fun P (Real) Bool)
(declare-const x Real) (declare-const y Real)
(assert (<= x y))
(assert (<= y (+ x (f 0))))
(assert (P (- (h x) (h y))))
(assert (not (P 0)))
(assert (= (f 0) 0))
(check-sat)
