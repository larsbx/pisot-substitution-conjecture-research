import PscVerif.C4ParameterFamilyGreedy
import PscVerif.C4FamilyNonconjugacyER

/-! Exact binding from the greedy digit-to-word construction to the model ranks.
The geometric/Čech comparison is a distinct theorem. -/
namespace Psc.C4FamilyNonconjugacyBinding

open Module Psc.BDCohomology Psc.PeriodicPartnerHull
open Psc.ParameterFamilyGreedy Psc.C4FamilyNonconjugacyER

/-- A length substitution with the actual greedy words at the given expanding
root, rather than an arbitrary same-cubic or finite-language comparator. -/
theorem three_greedy_actual_rank (S : LengthSubst (Fin 3)) (k : ℕ) (hk : 2 ≤ k)
    (hb2 : 2 < S.β) (hp : S.β ^ 3 - (k : ℝ) * S.β ^ 2 - 2 * S.β - 2 = 0)
    (hτ : S.σ = simpleParrySubstitution [k,2,2]) :
    GreedyFinite S.β [k,2,2] ∧ finrank ℚ (BDH1 (ofSubst S)) = 3 := by
  refine ⟨(greedy_ge_two_trace k hk hb2 hp).1, three_actual_rank S k (by omega) ?_⟩
  rw [hτ, simpleParryThree]
  rfl

/-- The exceptional comparator is the actual five-letter greedy substitution
at the same cubic root, and its finite model has rank five. -/
theorem five_greedy_actual_rank (S : LengthSubst (Fin 5))
    (hb2 : 2 < S.β) (hp : S.β ^ 3 - S.β ^ 2 - 2 * S.β - 2 = 0)
    (hτ : S.σ = simpleParrySubstitution [2,0,1,0,2]) :
    GreedyFinite S.β [2,0,1,0,2] ∧ finrank ℚ (BDH1 (ofSubst S)) = 5 := by
  refine ⟨(greedy_one_trace hb2 hp).1, five_actual_rank S ?_⟩
  rw [hτ, simpleParryFive]
  rfl

end Psc.C4FamilyNonconjugacyBinding
