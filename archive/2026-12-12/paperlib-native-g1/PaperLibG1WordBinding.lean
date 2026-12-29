/-
# Source-exact native word/incidence dictionary

This module is the six-definition parcel of PSC's reviewed #711 bridge:
archive/2026-12-12/paperlib-stationary-psc/PaperLibStationaryPSC.lean
(blob 1fb9eb6f11cd76278c5b62bee7b73ba10fc2e276 at main ce761cb9...).
Do not import the full stationary spectral endpoint here: the G1 proof uses
only the actual word, incidence and length dictionary. The source audit
verifies the six declaration bodies against the pinned #711 source.
-/
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.Target
import PscVerif.Incidence

namespace Psc.ExternalStationary

open PaperLib.Pisot.Native
open scoped BigOperators

section Native
variable {n : ℕ} [AlphabetSize n]

/-- The upstream geometric proof uses the same column incidence as PSC. -/
theorem column_incidence_agrees (s : Fin n → List (Fin n)) :
    incidence s = (Psc.Incidence.inc s).map (Nat.cast : ℕ → ℤ) := by
  ext i j
  simp [incidence_eq_count, Psc.Incidence.inc, Matrix.map_apply]

theorem charpoly_agrees (s : Fin n → List (Fin n)) :
    rationalCharpoly s = ((Psc.Incidence.inc s).map (Nat.castRingHom ℚ)).charpoly := by
  have hm : (incidence s).map (Int.castRingHom ℚ) =
      (Psc.Incidence.inc s).map (Nat.castRingHom ℚ) := by
    ext i j
    simp [incidence_eq_count, Psc.Incidence.inc, Matrix.map_apply]
  rw [rationalCharpoly_def, hm]

theorem substitute_agrees (s : Fin n → List (Fin n)) (w : List (Fin n)) :
    substitute s w = Psc.Binomial.subst s w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change s a ++ w.flatMap s = Psc.Binomial.subst s (a :: w)
    rw [Psc.Incidence.subst_cons]
    exact congrArg (s a ++ ·) ih

theorem iterate_agrees (s : Fin n → List (Fin n)) (k : ℕ) (w : List (Fin n)) :
    iterWord s k w = (Psc.Binomial.subst s)^[k] w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterWord_succ, Function.iterate_succ_apply', ih, substitute_agrees]

/-- Legal windows use literal PSC word iterates, not a proxy language. -/
theorem legal_word_agrees (s : Fin n → List (Fin n)) (w : List (Fin n)) :
    LegalWord s w ↔ ∃ (k : ℕ) (a : Fin n) (p q : List (Fin n)),
      (Psc.Binomial.subst s)^[k] [a] = p ++ w ++ q := by
  simp only [LegalWord, iterate_agrees]

/-- The actual PSC column incidence and the positive Perron row determine lengths. -/
def PscPerronLength (s : Fin n → List (Fin n)) (β : ℝ) (ℓ : Fin n → ℝ) : Prop :=
  (∀ i, 0 < ℓ i) ∧ ∀ j, (∑ i, ℓ i * (Psc.Incidence.inc s i j : ℝ)) = β * ℓ j

theorem perron_length_agrees (s : Fin n → List (Fin n)) (β : ℝ) (ℓ : Fin n → ℝ) :
    IsPerronLength s β ℓ ↔ PscPerronLength s β ℓ := by
  simp [IsPerronLength, PscPerronLength, incidence_eq_count, Psc.Incidence.inc]

end Native

end Psc.ExternalStationary

#print axioms Psc.ExternalStationary.column_incidence_agrees
#print axioms Psc.ExternalStationary.charpoly_agrees
#print axioms Psc.ExternalStationary.substitute_agrees
#print axioms Psc.ExternalStationary.iterate_agrees
#print axioms Psc.ExternalStationary.legal_word_agrees
#print axioms Psc.ExternalStationary.perron_length_agrees
