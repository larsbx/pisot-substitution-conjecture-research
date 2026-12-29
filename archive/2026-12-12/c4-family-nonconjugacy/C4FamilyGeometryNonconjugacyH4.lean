/- The source-bound finite greedy digits, their actual simple-Parry image
   words, and both placed primitive length substitutions meet the H4
   rank obstruction. Only injective inflation/recognizability remains an
   explicit hull hypothesis in these concrete geometry endpoints. -/
import PscVerif.C4FamilyComparatorGeometry
import PscVerif.C4ParameterFamilyGreedy
import C4FamilyNonconjugacyH4
import H4PrimitiveOnto

set_option autoImplicit false

namespace Psc.C4FamilyGeometryNonconjugacyH4

open Function
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology
open Psc.ParameterFamilyGreedy Psc.C4FamilyNonconjugacyER
open Psc.C4FamilyComparatorGeometry Psc.C4FamilyNonconjugacyH4 Psc.H4PrimitiveOnto

/-- For k ≥ 2, bind the greedy digits and the exact simple-Parry image words,
    then exclude a homeomorphism between the concrete Perron-length hulls
    conditional only on injective inflation of each hull. -/
theorem greedy_three_geometry_nonhomeomorph
    (k : ℕ) (hk : 2 ≤ k) (b : ℝ) (hb2 : 2 < b)
    (hp : b ^ 3 - (k : ℝ) * b ^ 2 - 2 * b - 2 = 0)
    (hRS : Injective (inflateH (S:=literalGeometry k (by omega) b hb2 hp)))
    (hRT : Injective (inflateH (S:=threeGeometry k hk b hb2 hp))) :
    GreedyFinite b [k, 2, 2] ∧
      (threeGeometry k hk b hb2 hp).σ = simpleParrySubstitution [k, 2, 2] ∧
      ¬ Nonempty
        (LocalHull (literalGeometry k (by omega) b hb2 hp) ≃ₜ
          LocalHull (threeGeometry k hk b hb2 hp)) := by
  refine ⟨greedy_ge_two k hk hb2 hp, ?_, ?_⟩
  · change betaThree k = simpleParrySubstitution [k, 2, 2]
    exact (simpleParryThree k).symm
  · have hb : 1 < b := lt_trans (by norm_num) hb2
    have hprimS := literal_placed_primitive k (by omega) b hb2 hp
    have hprimT := three_placed_primitive k hk b hb2 hp
    exact literal_three_nonhomeomorph k (by omega) _ _ rfl rfl hb hb hprimS hprimT
      (inflateH_bijective_of_recognizable _ hb hprimS hRS)
      (inflateH_bijective_of_recognizable _ hb hprimT hRT)

private noncomputable abbrev literalOneGeometry
    (b : ℝ) (hb2 : 2 < b) (hp : b ^ 3 - b ^ 2 - 2 * b - 2 = 0) :
    LengthSubst (Fin 3) :=
  literalGeometry 1 (by decide) b hb2 (by simpa using hp)

/-- At k=1 the exact greedy digits bind the five-letter (not three-letter)
    comparator and give the conditional actual-hull nonhomeomorphism. -/
theorem greedy_five_geometry_nonhomeomorph
    (b : ℝ) (hb2 : 2 < b)
    (hp : b ^ 3 - b ^ 2 - 2 * b - 2 = 0)
    (hRS : Injective (inflateH (S:=literalOneGeometry b hb2 hp)))
    (hRT : Injective (inflateH (S:=fiveGeometry b hb2 hp))) :
    GreedyFinite b [2, 0, 1, 0, 2] ∧
      (fiveGeometry b hb2 hp).σ = simpleParrySubstitution [2, 0, 1, 0, 2] ∧
      ¬ Nonempty
        (LocalHull (literalOneGeometry b hb2 hp) ≃ₜ
          LocalHull (fiveGeometry b hb2 hp)) := by
  refine ⟨greedy_one hb2 hp, ?_, ?_⟩
  · change betaFive = simpleParrySubstitution [2, 0, 1, 0, 2]
    exact simpleParryFive.symm
  · have hb : 1 < b := lt_trans (by norm_num) hb2
    have hprimS := literal_placed_primitive 1 (by decide) b hb2 (by simpa using hp)
    have hprimT := five_placed_primitive b hb2 hp
    exact literal_five_at_one_nonhomeomorph _ _ rfl rfl hb hb hprimS hprimT
      (inflateH_bijective_of_recognizable _ hb hprimS hRS)
      (inflateH_bijective_of_recognizable _ hb hprimT hRT)

end Psc.C4FamilyGeometryNonconjugacyH4
