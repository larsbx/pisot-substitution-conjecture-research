/- The generic legal two-sided word shift, its closed unit suspension,
   and the actual ordinary placed tiling hull are bound explicitly.
   A topological shift conjugacy implies an ordinary-hull homeomorphism;
   no roof coboundary, constant physical return time, or spectral theorem
   is needed for this topological implication. -/
import C4GenericSymbolicLanguage
import C4GenericHullSuspension

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Psc.GenericSymbolicSuspension

open Function
open Psc.PeriodicPartnerHull (LengthSubst)
open Psc.PeriodicPartnerLocalTopology (LocalHull)
open Psc.GenericSymbolicSection Psc.GenericSymbolicLanguage
open Psc.UnitSuspension Psc.GenericHullSuspension

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  [TopologicalSpace α] [DiscreteTopology α]

/-- The unit suspension of the actual legal two-sided word shift
    is homeomorphic to the positive Perron-length ordinary hull. -/
noncomputable def symbolicSuspensionHomeomorph (S : LengthSubst α)
    (hβ : 1 < S.β) {i : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c i) :
    Suspension (shiftHomeomorph hβ hprim) ≃ₜ LocalHull S := by
  let e := itineraryHomeomorph hβ hprim
  have hc : ∀ x, e (nextHomeomorph (S:=S) x) = shiftHomeomorph hβ hprim (e x) := by
    intro x
    change itineraryHomeomorph hβ hprim (next x) =
      shiftHomeomorph hβ hprim (itineraryHomeomorph hβ hprim x)
    rw [shiftHomeomorph_apply, itineraryHomeomorph_next]
  exact (suspensionHomeomorph e hc).symm.trans tileSuspensionHomeomorph

variable {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ]
  [TopologicalSpace γ] [DiscreteTopology γ]

/-- Symbolic shift conjugacy induces a homeomorphism of the actual
    positive-roof ordinary legal hulls, by unit suspensions. -/
noncomputable def localHullHomeomorphOfShiftConjugacy
    (S : LengthSubst α) (T : LengthSubst γ)
    (hβS : 1 < S.β) (hβT : 1 < T.β) {i j : ℕ}
    (hprimS : ∀ a c, ∃ t, (a,t) ∈ S.supertile c i)
    (hprimT : ∀ a c, ∃ t, (a,t) ∈ T.supertile c j)
    (h : SymbolicHull S ≃ₜ SymbolicHull T)
    (hc : ∀ x, h (shift x) = shift (h x)) : LocalHull S ≃ₜ LocalHull T := by
  have he : ∀ x, h (shiftHomeomorph hβS hprimS x) =
      shiftHomeomorph hβT hprimT (h x) := by
    intro x
    rw [shiftHomeomorph_apply, shiftHomeomorph_apply]
    exact hc x
  exact (symbolicSuspensionHomeomorph S hβS hprimS).symm.trans
    ((suspensionHomeomorph h he).trans (symbolicSuspensionHomeomorph T hβT hprimT))

/-- A topological obstruction on ordinary hulls rules out actual symbolic
    shift conjugacies, not merely distinct raw word descriptions. -/
theorem no_shiftConjugacy_of_no_hullHomeomorphism
    (S : LengthSubst α) (T : LengthSubst γ)
    (hβS : 1 < S.β) (hβT : 1 < T.β) {i j : ℕ}
    (hprimS : ∀ a c, ∃ t, (a,t) ∈ S.supertile c i)
    (hprimT : ∀ a c, ∃ t, (a,t) ∈ T.supertile c j)
    (hne : ¬ Nonempty (LocalHull S ≃ₜ LocalHull T)) :
    ¬ ∃ h : SymbolicHull S ≃ₜ SymbolicHull T, ∀ x, h (shift x) = shift (h x) := by
  rintro ⟨h, hc⟩
  exact hne ⟨localHullHomeomorphOfShiftConjugacy S T hβS hβT hprimS hprimT h hc⟩

end Psc.GenericSymbolicSuspension
