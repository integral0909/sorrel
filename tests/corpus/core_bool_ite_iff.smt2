; expect: unsat
(set-logic QF_UF)
(declare-const a Bool) (declare-const b Bool) (declare-const c Bool)
(assert (not (= (ite a b c) (or (and a b) (and (not a) c)))))
(check-sat)
