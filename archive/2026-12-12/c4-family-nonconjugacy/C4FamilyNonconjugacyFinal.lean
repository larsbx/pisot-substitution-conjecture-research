/- The exact common expanding root, its canonical greedy words, native
recognition of both actual ordinary hulls, and H3/H4 now compose without
recognizability or cohomology premises. The k=1 branch has five letters. -/
import PscVerif.C4FamilyNonconjugacyRoot
import PscVerif.C4FamilyLiteralRecognition
import PscVerif.C4FamilyComparatorRecognition
import C4FamilyGeometryNonconjugacyH4
import C4GenericSymbolicSuspension

set_option autoImplicit false
namespace Psc.C4FamilyNonconjugacyFinal

open Function
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology
open Psc.ParameterFamilyGreedy Psc.C4FamilyComparatorGeometry
open Psc.C4FamilyNonconjugacyRoot Psc.C4FamilyGeometryNonconjugacyH4
open Psc.GenericSymbolicLanguage Psc.GenericSymbolicSuspension

/-- Literal determinant-two words at the root produced from their incidence. -/
noncomputable def literalFamily (k : ℕ) (hk : 1 ≤ k) : LengthSubst (Fin 3) :=
  literalGeometry k hk (commonRoot k hk) (commonRoot_gt_two k hk) (commonRoot_eq k hk)

/-- Canonical greedy comparator at every k≥2. -/
noncomputable def betaFamilyThree (k : ℕ) (hk : 2 ≤ k) : LengthSubst (Fin 3) :=
  threeGeometry k hk (commonRoot k (by omega)) (commonRoot_gt_two k (by omega))
    (commonRoot_eq k (by omega))

private theorem oneRootEq : commonRoot 1 (by decide) ^ 3 - commonRoot 1 (by decide) ^ 2 -
    2 * commonRoot 1 (by decide) - 2 = 0 := by
  simpa using commonRoot_eq 1 (by decide)

/-- The exceptional greedy comparator is genuinely on five letters. -/
noncomputable def betaFamilyOne : LengthSubst (Fin 5) :=
  fiveGeometry (commonRoot 1 (by decide)) (commonRoot_gt_two 1 (by decide)) oneRootEq

/-- No caller-supplied root, recognition, primitivity, or rank assumption. -/
theorem three_case (k : ℕ) (hk : 2 ≤ k) :
    GreedyFinite (commonRoot k (by omega)) [k,2,2] ∧
    (betaFamilyThree k hk).σ = simpleParrySubstitution [k,2,2] ∧
    ¬ Nonempty (LocalHull (literalFamily k (by omega)) ≃ₜ LocalHull (betaFamilyThree k hk)) := by
  unfold literalFamily betaFamilyThree
  exact greedy_three_geometry_nonhomeomorph k hk _ _ _
    (Psc.C4FamilyLiteralRecognition.inflateH_injective k (by omega) _ _ _)
    (Psc.C4FamilyComparatorRecognition.three_geometry_injective k hk _ _ _)

/-- No three-letter surrogate is used at k=1. -/
theorem one_case :
    GreedyFinite (commonRoot 1 (by decide)) [2,0,1,0,2] ∧
    betaFamilyOne.σ = simpleParrySubstitution [2,0,1,0,2] ∧
    ¬ Nonempty (LocalHull (literalFamily 1 (by decide)) ≃ₜ LocalHull betaFamilyOne) := by
  unfold literalFamily betaFamilyOne
  exact greedy_five_geometry_nonhomeomorph _ _ oneRootEq
    (Psc.C4FamilyLiteralRecognition.inflateH_injective 1 (by decide) _ _ _)
    (Psc.C4FamilyComparatorRecognition.five_geometry_injective _ _ _)

/-- The positive-parameter cohomological obstruction, covering both cases. -/
theorem every_positive_parameter (k : ℕ) (hk : 1 ≤ k) :
    (k = 1 → ¬ Nonempty (LocalHull (literalFamily k hk) ≃ₜ LocalHull betaFamilyOne)) ∧
    (∀ hk' : 2 ≤ k, ¬ Nonempty (LocalHull (literalFamily k hk) ≃ₜ
      LocalHull (betaFamilyThree k hk'))) := by
  constructor
  · intro h
    subst k
    exact one_case.2.2
  · intro hk'
    exact (three_case k hk').2.2

/-- Topological nonconjugacy of the actual two-sided word shifts for k≥2. -/
theorem three_no_shift_conjugacy (k : ℕ) (hk : 2 ≤ k) :
    ¬ ∃ h : SymbolicHull (literalFamily k (by omega)) ≃ₜ SymbolicHull (betaFamilyThree k hk),
      ∀ x, h (shift x) = shift (h x) := by
  have hβ : 1 < commonRoot k (by omega) := lt_trans (by norm_num) (commonRoot_gt_two k (by omega))
  apply no_shiftConjugacy_of_no_hullHomeomorphism _ _ hβ hβ
    (literal_placed_primitive k (by omega) _ _ _)
    (three_placed_primitive k hk _ _ _)
  exact (three_case k hk).2.2

/-- Topological nonconjugacy at k=1 uses the actual five-letter greedy shift. -/
theorem one_no_shift_conjugacy :
    ¬ ∃ h : SymbolicHull (literalFamily 1 (by decide)) ≃ₜ SymbolicHull betaFamilyOne,
      ∀ x, h (shift x) = shift (h x) := by
  have hβ : 1 < commonRoot 1 (by decide) := lt_trans (by norm_num) (commonRoot_gt_two 1 (by decide))
  apply no_shiftConjugacy_of_no_hullHomeomorphism _ _ hβ hβ
    (literal_placed_primitive 1 (by decide) _ _ _)
    (five_placed_primitive _ _ oneRootEq)
  exact one_case.2.2

/-- Uniform final symbolic nonconjugacy at every positive integer parameter. -/
theorem every_positive_parameter_no_shift_conjugacy (k : ℕ) (hk : 1 ≤ k) :
    (k = 1 → ¬ ∃ h : SymbolicHull (literalFamily k hk) ≃ₜ SymbolicHull betaFamilyOne,
      ∀ x, h (shift x) = shift (h x)) ∧
    (∀ hk' : 2 ≤ k, ¬ ∃ h : SymbolicHull (literalFamily k hk) ≃ₜ SymbolicHull (betaFamilyThree k hk'),
      ∀ x, h (shift x) = shift (h x)) := by
  constructor
  · intro h
    subst k
    exact one_no_shift_conjugacy
  · intro hk'
    exact three_no_shift_conjugacy k hk'

end Psc.C4FamilyNonconjugacyFinal
