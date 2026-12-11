/- Candidate only, outside the governed proof bank. Compile after RectangleOriginDraft (#692).
   The nonunit premise of #692's consumer is redundant: Theorem R gives an even determinant, and an
   irreducible characteristic polynomial makes it nonzero, so `|det| ≥ 2`. Lemma 7(2), injective `Mᵀ`
   and the cycle/dimension interface are #702's (`C4EventualRangeProjections`), not repeated here. -/
import RectangleOriginDraft

namespace Psc.ResidueAssemblyDraft
open Function Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerFixedPointHull Psc.PeriodicPartnerFixedPointParity Psc.RectangleOriginDraft

section Determinant

/-- An irreducible characteristic polynomial has nonzero constant term. -/
theorem det_ne_zero_of_irreducible {A : Matrix (Fin 3) (Fin 3) ℚ} (h : Irreducible A.charpoly) :
    A.det ≠ 0 := by
  intro h0
  have hc : A.charpoly.coeff 0 = 0 := by
    have := A.det_eq_sign_charpoly_coeff
    rw [h0] at this
    simpa using this.symm
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hc
  rcases h.isUnit_or_isUnit hq with hX | hu
  · exact Polynomial.not_isUnit_X hX
  · have h3 := A.charpoly_natDegree_eq_dim
    rw [hq, Polynomial.natDegree_mul Polynomial.X_ne_zero hu.ne_zero,
      Polynomial.natDegree_eq_zero_of_isUnit hu] at h3
    simp at h3

/-- An even determinant with irreducible characteristic polynomial has absolute value above one. -/
theorem one_lt_norm_det {S : LengthSubst (Fin 3)}
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (heven : Even (S.incidence.map (Nat.castRingHom ℤ)).det) :
    1 < ‖((S.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖ := by
  have e : (S.incidence.map (Nat.cast : ℕ → ℚ)).det =
      ((S.incidence.map (Nat.castRingHom ℤ)).det : ℚ) := by
    rw [show S.incidence.map (Nat.cast : ℕ → ℚ) =
        (Int.castRingHom ℚ).mapMatrix (S.incidence.map (Nat.castRingHom ℤ)) by ext; simp]
    exact ((Int.castRingHom ℚ).map_det _).symm
  obtain ⟨k, hk⟩ := heven
  generalize (S.incidence.map (Nat.castRingHom ℤ)).det = d at e hk
  have hd : d ≠ 0 := fun h => det_ne_zero_of_irreducible hM (by rw [e, h]; simp)
  have h2 : (2 : ℤ) ≤ |d| := by rcases abs_cases d with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rw [h1] <;> omega
  have h2' : (2 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast h2
  rw [e, show ((d : ℚ) : ℂ) = (d : ℂ) by push_cast; rfl, Complex.norm_intCast]
  linarith

/-- **No rank-two residue on the hull.** Under the twin and eventual-range inputs, a ternary
length substitution with `β > 1` does not have an irreducible incidence. Theorem R supplies an even
determinant; irreducibility makes it nonzero, so `|det| ≥ 2`, which is #692's nonunit hypothesis. -/
theorem no_rank_two_residue {S : LengthSubst (Fin 3)} (hβ : 1 < S.β)
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly) (tw : Twin S)
    (hER : EventualRange S) : False := by
  obtain ⟨-, -, -, -, -, -, hdet2, -⟩ := theoremR hβ tw hER
  exact no_twin_eventualRange_nonunit hβ hM (one_lt_norm_det hM hdet2) tw hER

end Determinant
end Psc.ResidueAssemblyDraft
