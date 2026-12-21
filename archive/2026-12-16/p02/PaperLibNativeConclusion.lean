import PaperLibNativeAssembly
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.FullConjecture

namespace Psc.ExternalStationary
open PaperLib.Pisot.Native
variable {n : ℕ} [AlphabetSize n]

-- Literal theorem from the stationary adapter. The six dictionary declarations
-- are already imported via PaperLibG1WordBinding.
theorem stationary_psc_incidence (s : Fin n → List (Fin n)) (β : ℝ)
    (hp : ∃ k : ℕ, 0 < k ∧ ∀ i j,
      0 < (((Psc.Incidence.inc s).map (Nat.cast : ℕ → ℤ)) ^ k) i j)
    (hP : Irreducible ((Psc.Incidence.inc s).map (Nat.castRingHom ℚ)).charpoly ∧
      1 < β ∧
      ((Psc.Incidence.inc s).map (Nat.castRingHom ℚ)).charpoly.eval₂
        (algebraMap ℚ ℂ) (β : ℂ) = 0 ∧
      ∀ z : ℂ, ((Psc.Incidence.inc s).map (Nat.castRingHom ℚ)).charpoly.eval₂
        (algebraMap ℚ ℂ) z = 0 → z ≠ (β : ℂ) → 0 < ‖z‖ ∧ ‖z‖ < 1) :
    SymbolicPurePoint s ∧ (∃ ℓ, PscPerronLength s β ℓ) ∧
      ∀ ℓ, PscPerronLength s β ℓ → TilingPurePoint s ℓ := by
  have hp' : IsPrimitive s := by
    unfold IsPrimitive
    rw [column_incidence_agrees]
    exact hp
  have hP' : IsIrreduciblePisot s β := by
    unfold IsIrreduciblePisot
    rw [charpoly_agrees]
    exact hP
  obtain ⟨hshift, ⟨ℓ, hℓ⟩, hflow⟩ := native_irreducible_pisot s β hp' hP'
  exact ⟨hshift, ⟨ℓ, (perron_length_agrees s β ℓ).mp hℓ⟩,
    fun l hl => hflow l ((perron_length_agrees s β l).mpr hl)⟩

end Psc.ExternalStationary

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

theorem stationary_native_pair (s : Fin n → List (Fin n)) (β : ℝ)
    (hp : ∃ k : ℕ, 0 < k ∧ ∀ i j,
      0 < (((Psc.Incidence.inc s).map (Nat.cast : ℕ → ℤ)) ^ k) i j)
    (hP : Irreducible ((Psc.Incidence.inc s).map (Nat.castRingHom ℚ)).charpoly ∧
      1 < β ∧
      ((Psc.Incidence.inc s).map (Nat.castRingHom ℚ)).charpoly.eval₂
        (algebraMap ℚ ℂ) (β : ℂ) = 0 ∧
      ∀ z : ℂ, ((Psc.Incidence.inc s).map (Nat.castRingHom ℚ)).charpoly.eval₂
        (algebraMap ℚ ℂ) z = 0 → z ≠ (β : ℂ) → 0 < ‖z‖ ∧ ‖z‖ < 1) :
    (∃ ℓ, PscPerronLength s β ℓ) ∧
    ∀ ℓ (hl : PscPerronLength s β ℓ),
      NativeShiftPurePoint (geometryOfPerron s β ℓ hP.2.1 hl) ∧
      NativeHullPurePoint (geometryOfPerron s β ℓ hP.2.1 hl) := by
  exact native_pair s β hp hP.2.1 (stationary_psc_incidence s β hp hP)
end
end Psc.ExternalP02

#print axioms Psc.ExternalStationary.stationary_psc_incidence
#print axioms Psc.ExternalP02.stationary_native_pair
