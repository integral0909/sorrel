; expect: sat unsat sat
(set-logic QF_UF)
(declare-const a Bool) (declare-const b Bool)
(assert (=> a b))
(check-sat-assuming (a))
(check-sat-assuming (a (not b)))
(check-sat-assuming ((not a) (not b)))
