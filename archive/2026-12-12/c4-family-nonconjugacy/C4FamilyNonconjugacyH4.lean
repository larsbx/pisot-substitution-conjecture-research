/- Exact finite Barge--Diamond ranks transported to the actual ordinary legal
   hulls. These endpoints retain both substitutions' archived H4 hypotheses.
   The arithmetic identification of the comparator with the greedy beta
   substitution is a separate theorem/argument. -/
import PscVerif.C4FamilyNonconjugacyER
import H4Nonhomeomorphism

set_option autoImplicit false

namespace Psc.C4FamilyNonconjugacyH4

open Function Module
open Psc.BDCohomology Psc.C4FamilyNonconjugacyER Psc.H4Nonhomeomorphism
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology
open Psc.ParameterFamilyRows (substitution)

/-- For every positive parameter, the literal family's ordinary hull and
    the three-letter ordered same-cubic companion's ordinary hull are not
    homeomorphic, conditional on H4's primitive recognizable length data.
    This implies the greedy-comparator claim only for k ≥ 2. -/
theorem literal_three_nonhomeomorph
    (k : ℕ) (hk : 1 ≤ k) (S T : LengthSubst (Fin 3))
    (hσS : S.σ = substitution k) (hσT : T.σ = betaThree k)
    (hβS : 1 < S.β) (hβT : 1 < T.β)
    {i j : ℕ}
    (hprimS : ∀ a c, ∃ t, (a,t) ∈ S.supertile c i)
    (hprimT : ∀ a c, ∃ t, (a,t) ∈ T.supertile c j)
    (hRS : Bijective (inflateH (S:=S)))
    (hRT : Bijective (inflateH (S:=T))) :
    ¬ Nonempty (LocalHull S ≃ₜ LocalHull T) := by
  apply no_homeomorph_of_BDH1_finrank_ne S T hβS hβT hprimS hprimT hRS hRT
  rw [literal_actual_rank S k hσS, three_actual_rank T k hk hσT]
  decide

/-- The exceptional k=1 comparator is the five-letter word substitution.
    Its rank-five ordinary-hull obstruction does not use a three-letter
    surrogate or require the two alphabets to have the same cardinality. -/
theorem literal_five_at_one_nonhomeomorph
    (S : LengthSubst (Fin 3)) (T : LengthSubst (Fin 5))
    (hσS : S.σ = substitution 1) (hσT : T.σ = betaFive)
    (hβS : 1 < S.β) (hβT : 1 < T.β)
    {i j : ℕ}
    (hprimS : ∀ a c, ∃ t, (a,t) ∈ S.supertile c i)
    (hprimT : ∀ a c, ∃ t, (a,t) ∈ T.supertile c j)
    (hRS : Bijective (inflateH (S:=S)))
    (hRT : Bijective (inflateH (S:=T))) :
    ¬ Nonempty (LocalHull S ≃ₜ LocalHull T) := by
  apply no_homeomorph_of_BDH1_finrank_ne S T hβS hβT hprimS hprimT hRS hRT
  rw [literal_actual_rank S 1 hσS, five_actual_rank T hσT]
  decide

end Psc.C4FamilyNonconjugacyH4
