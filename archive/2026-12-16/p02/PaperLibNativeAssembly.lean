import PaperLibNativeP02Measure
import PaperLibNativeSpectralTransport

namespace Psc.ExternalP02
open PaperLib.Pisot.Native Psc.ExternalStationary Psc.ExternalStationary.NativeSpectral
open Psc.PeriodicPartnerHull (LengthSubst)
open Psc.PeriodicPartnerLocalTopology (LocalHull)
open MeasureTheory
noncomputable section
variable {n : ℕ} [AlphabetSize n]
local instance : NeZero n := ⟨AlphabetSize.pos.ne'⟩
local instance (S : LengthSubst (Fin n)) : MeasurableSpace (LocalHull S) := borel _
local instance (S : LengthSubst (Fin n)) : BorelSpace (LocalHull S) := ⟨rfl⟩

/-- Use the inherited product/subtype measurable space on legal rows. -/
theorem rows_borel (S : LengthSubst (Fin n)) :
    (inferInstance : MeasurableSpace (Psc.GenericSymbolicLanguage.SymbolicHull S)) =
      borel (Psc.GenericSymbolicLanguage.SymbolicHull S) := BorelSpace.measurable_eq

/-- Both exact native actions, for every positive Perron row of the same input. -/
theorem native_pair (s : Fin n → List (Fin n)) (β : ℝ)
    (hp : ∃ k : ℕ, 0 < k ∧ ∀ i j,
      0 < (((Psc.Incidence.inc s).map (Nat.cast : ℕ → ℤ)) ^ k) i j)
    (hb : 1 < β)
    (hs : SymbolicPurePoint s ∧ (∃ ℓ, PscPerronLength s β ℓ) ∧
      ∀ ℓ, PscPerronLength s β ℓ → TilingPurePoint s ℓ) :
    (∃ ℓ, PscPerronLength s β ℓ) ∧
    ∀ ℓ (hl : PscPerronLength s β ℓ),
      NativeShiftPurePoint (geometryOfPerron s β ℓ hb hl) ∧
      NativeHullPurePoint (geometryOfPerron s β ℓ hb hl) := by
  refine ⟨hs.2.1, ?_⟩
  intro ℓ hl
  let G := geometryOfPerron s β ℓ hb hl
  obtain ⟨H, ht⟩ := actual_perron_hull_conjugacy s β ℓ hb hl hp
  exact ⟨native_shift_purePoint G.σ G (legalShiftHomeomorph G).symm
    (by
      intro x
      apply (legalShiftHomeomorph G).injective
      rw [Homeomorph.apply_symm_apply, shift_equivariant, Homeomorph.apply_symm_apply]) hs.1,
    native_hull_purePoint s ℓ G H ht (hs.2.2 ℓ hl)⟩
end
end Psc.ExternalP02
#print axioms Psc.ExternalP02.rows_borel
#print axioms Psc.ExternalP02.native_pair
