import PscVerif.Cyclicity

open Psc.Cyclicity

example : pairFst = ![0, 0, 1] := rfl
example : pairSnd = ![1, 2, 2] := rfl

example : pairFst 0 = 0 ∧ pairFst 1 = 0 ∧ pairFst 2 = 1 ∧
    pairSnd 0 = 1 ∧ pairSnd 1 = 2 ∧ pairSnd 2 = 2 := by decide

#print axioms Psc.Cyclicity.wedge2_transpose_mul_mul
#print axioms Psc.Cyclicity.charpoly_fin_three
#print axioms Psc.Cyclicity.trace_wedge2_wedge2
#print axioms Psc.Cyclicity.det_wedge2
