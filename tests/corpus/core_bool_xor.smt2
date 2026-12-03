; expect: sat unsat
(set-logic QF_UF)
(declare-const a Bool) (declare-const b Bool) (declare-const c Bool)
(assert (xor a b c))
(assert (=> a b))
(check-sat)
(assert (not (xor a (xor b c))))
(check-sat)
