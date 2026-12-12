/-
# Pinned PaperLib stationary PSC import and PSC incidence dictionary

Compile in PaperLib's Lean 4.36.0 environment. The canonical PSC Binomial
and Incidence modules are rebuilt from their tracked source in that same
environment. No project-specific axiom and no native proof-bank toolchain
change. The conclusion refers to the actual PaperLib shift and suspension.
-/
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.FullConjecture
import PscVerif.Incidence

namespace Psc.ExternalStationary

open PaperLib.Pisot.Native
open scoped BigOperators

/-- All finite discrete alphabets, with the exact upstream symbolic predicate. -/
theorem stationary_symbolic {α : Type*} [Fintype α] [DecidableEq α]
    [TopologicalSpace α] [DiscreteTopology α] (s : α → List α)
    (hs : _root_.SymbolicDynamics.Substitution.IsIrreduciblePisot s) :
    _root_.SymbolicDynamics.Substitution.HasPureDiscreteSpectrum s :=
  PaperLib.SymbolicDynamics.Substitution.hasPureDiscreteSpectrum_of_isIrreduciblePisot hs

/-- The upstream row convention is the transpose of PSC's actual incidence. -/
theorem row_incidence_agrees {α : Type*} [Fintype α] [DecidableEq α]
    (s : α → List α) :
    _root_.SymbolicDynamics.Substitution.incidenceMatrix s = (Psc.Incidence.inc s).transpose := by
  ext i j
  rfl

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

/-- The full stationary theorem, stated using PSC's actual incidence source and
explicit Pisot root/primitive premises and concluded on PaperLib's actual
symbolic and suspension spaces. This is not a native hull-conjugacy theorem. -/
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

end Native

/-- The transposition matters for asymmetric substitutions. -/
def asymmetric (a : Fin 2) : List (Fin 2) :=
  if a = 0 then [0,1,1] else [0]

theorem orientation_control :
    _root_.SymbolicDynamics.Substitution.incidenceMatrix asymmetric 0 1 ≠
      Psc.Incidence.inc asymmetric 0 1 := by decide

end Psc.ExternalStationary

#print axioms PaperLib.SymbolicDynamics.Substitution.pisotSubstitutionConjecture
#print axioms PaperLib.SymbolicDynamics.Substitution.pisotSubstitutionConjectureFor
#print axioms PaperLib.SymbolicDynamics.Substitution.hasPureDiscreteSpectrum_of_isIrreduciblePisot
#print axioms PaperLib.SymbolicDynamics.Substitution.pisotSubstitution_shift_and_suspension
#print axioms PaperLib.Pisot.Native.native_irreducible_pisot
#print axioms Psc.ExternalStationary.stationary_symbolic
#print axioms Psc.ExternalStationary.row_incidence_agrees
#print axioms Psc.ExternalStationary.column_incidence_agrees
#print axioms Psc.ExternalStationary.charpoly_agrees
#print axioms Psc.ExternalStationary.substitute_agrees
#print axioms Psc.ExternalStationary.iterate_agrees
#print axioms Psc.ExternalStationary.legal_word_agrees
#print axioms Psc.ExternalStationary.perron_length_agrees
#print axioms Psc.ExternalStationary.stationary_psc_incidence
#print axioms Psc.ExternalStationary.orientation_control
