import PscVerif.C4FamilyComparatorNoRepeat
import PscVerif.C4FamilyComparatorMarkers

/-!
# Native comparator recognizability on the actual legal hull

Every non-final parent has its own terminal child marker at a unique
literal placed offset. The remaining all-zero parent type is isolated
in the exact legal language. The generic marker transfer theorem,
together with this isolation, recovers every parent. No external
recognizability axiom is assumed.
-/
set_option autoImplicit false

namespace Psc.C4FamilyComparatorRecognition

open Function Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.C4FamilyNonconjugacyER (betaThree betaFive)
open Psc.C4FamilyComparatorGeometry
open Psc.C4FamilyComparatorMarkers
open Psc.C4FamilyComparatorNoRepeat
open Psc.MarkerParentRecognition

/-- Every legal three-letter comparator tiling has at most one legal
desubstitution. The words are bound to the actual S.σ. -/
theorem three_inflateH_injective (S : LengthSubst (Fin 3)) (k : ℕ)
    (hσ : S.σ = betaThree k) : Injective (inflateH (S := S)) :=
  inflateH_injective_of_markers_and_no_repeat S 2
    (three_markers S k hσ) (three_no_repeat S k hσ)

/-- Actual recognizability at the five-letter exceptional comparator. -/
theorem five_inflateH_injective (S : LengthSubst (Fin 5)) (hσ : S.σ = betaFive) :
    Injective (inflateH (S := S)) :=
  inflateH_injective_of_markers_and_no_repeat S 4
    (five_markers S hσ) (five_no_repeat S hσ)

theorem three_geometry_injective (k : ℕ) (hk : 2 ≤ k) (b : ℝ) (hb2 : 2 < b)
    (hp : b ^ 3 - (k : ℝ) * b ^ 2 - 2*b - 2 = 0) :
    Injective (inflateH (S := threeGeometry k hk b hb2 hp)) :=
  three_inflateH_injective _ k rfl

theorem five_geometry_injective (b : ℝ) (hb2 : 2 < b)
    (hp : b ^ 3 - b ^ 2 - 2*b - 2 = 0) :
    Injective (inflateH (S := fiveGeometry b hb2 hp)) :=
  five_inflateH_injective _ rfl

end Psc.C4FamilyComparatorRecognition
