/- Candidate only, outside the governed proof bank.
   The nonunit coprimality behind #702's interval certificates (`tensor_coprime`, through
   `weight_not_peripheral_or_incidence`) fails for every unit: the incidence polynomial and that of
   the seventh tensor power share the root β, since β³α²γ² = det²·β = β. For det = 1 already at
   degree four. A refusal control; no unit rank-two statement. -/
import C4TensorSpectrum

set_option autoImplicit false

namespace Psc.C4UnitCoprimeRefusal

open Matrix Polynomial Psc.C4TensorSpectrum

variable (M : Matrix (Fin 3) (Fin 3) ℚ)

/-- Two rational polynomials with a common root in some extension field are not coprime. -/
theorem not_coprime_of_common_root {L : Type*} [Field L] [Algebra ℚ L] {p q : ℚ[X]} (z : L)
    (hp : aeval z p = 0) (hq : aeval z q = 0) : ¬ IsCoprime p q := by
  rintro ⟨u, v, h⟩
  have := congrArg (aeval z) h
  simp [hp, hq] at this

/-- The determinant is the product of the diagonalizing roots. -/
theorem det_eq_prod_roots {L : Type*} [Field L] [Algebra ℚ L] (x : Fin 3 → L)
    (Q : Matrix (Fin 3) (Fin 3) L) (hQ : IsUnit Q.det)
    (hdiag : M.map (algebraMap ℚ L) = Q * diagonal x * Q⁻¹) :
    algebraMap ℚ L M.det = x 0 * x 1 * x 2 := by
  have h := congrArg det hdiag
  rw [det_mul, det_mul, det_nonsing_inv, det_diagonal, Fin.prod_univ_three] at h
  rw [RingHom.map_det, RingHom.mapMatrix_apply, h, mul_comm Q.det, mul_assoc,
    Ring.mul_inverse_cancel _ hQ, mul_one]

/-- A tensor weight is a root of the tensor power's characteristic polynomial. -/
theorem weight_root {L : Type*} [Field L] [Algebra ℚ L] (x : Fin 3 → L)
    (Q : Matrix (Fin 3) (Fin 3) L) (hQ : IsUnit Q.det)
    (hdiag : M.map (algebraMap ℚ L) = Q * diagonal x * Q⁻¹) {n : ℕ} (i : TensorIndex n) :
    aeval (weight x n i) (tensorPower M n).charpoly = 0 := by
  classical
  rw [← eval_map_algebraMap, tensor_charpoly_split M x Q hQ hdiag n, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Degree seven: `x₀³x₁²x₂²`. -/
def seven : TensorIndex 7 := (0, 0, 0, 1, 1, 2, 2, ())

/-- Degree four: `x₀²x₁x₂`. -/
def four : TensorIndex 4 := (0, 0, 1, 2, ())

theorem weight_seven {K : Type*} [CommRing K] (x : Fin 3 → K) :
    weight x 7 seven = (x 0 * x 1 * x 2) ^ 2 * x 0 := by
  simp only [weight, seven]; ring

theorem weight_four {K : Type*} [CommRing K] (x : Fin 3 → K) :
    weight x 4 four = (x 0 * x 1 * x 2) * x 0 := by
  simp only [weight, four]; ring

/-- The shared root: for a determinant `d` with `d ^ k = 1`, the index whose weight is
`(x₀x₁x₂)ᵏ · x₀` lands back on the root `x₀` of `χ_M`. -/
theorem not_coprime_of_resonant_index (hi : Irreducible M.charpoly) {k n : ℕ} (hk : M.det ^ k = 1)
    (i : TensorIndex n)
    (hw : ∀ {K : Type} [CommRing K] (x : Fin 3 → K), weight x n i = (x 0 * x 1 * x 2) ^ k * x 0) :
    ¬ IsCoprime M.charpoly (tensorPower M n).charpoly := by
  classical
  let L := M.charpoly.SplittingField
  let : Field L := inferInstanceAs (Field M.charpoly.SplittingField)
  let : Algebra ℚ L := inferInstanceAs (Algebra ℚ M.charpoly.SplittingField)
  have hs : (M.charpoly.map (algebraMap ℚ L)).Splits := SplittingField.splits M.charpoly
  obtain ⟨x, hx, hroot⟩ := distinct_roots_of_splits M hi hs
  obtain ⟨Q, hQ, hdiag⟩ := diagonalization_of_roots M x hx hroot
  have hdet := det_eq_prod_roots M x Q hQ hdiag
  have hw' : weight x n i = x 0 := by
    rw [hw, ← hdet, ← map_pow, hk, map_one, one_mul]
  apply not_coprime_of_common_root (x 0) (hroot 0)
  rw [← hw']
  exact weight_root M x Q hQ hdiag i

/-- **Refusal at degree seven.** For every irreducible rational cubic incidence of determinant
`±1`, `χ_M` and `χ_{M^{⊗7}}` are not coprime. -/
theorem not_coprime_seven (hi : Irreducible M.charpoly) (hu : |M.det| = 1) :
    ¬ IsCoprime M.charpoly (tensorPower M 7).charpoly := by
  have hk : M.det ^ 2 = 1 := by rw [← sq_abs, hu, one_pow]
  exact not_coprime_of_resonant_index M hi hk seven (fun x => weight_seven x)

/-- **Refusal at degree four** when the determinant is `+1`. -/
theorem not_coprime_four (hi : Irreducible M.charpoly) (hd : M.det = 1) :
    ¬ IsCoprime M.charpoly (tensorPower M 4).charpoly :=
  not_coprime_of_resonant_index M hi (k := 1) (by rw [pow_one, hd]) four
    (fun x => by rw [weight_four, pow_one])

/-- The all-degree family that `certificate_of_literal_maps` derives from `tensor_coprime`
(`hcr`, with `p = χ_M`) is false for every unit: `hn : 1 < |det M|` cannot be weakened to a unit. -/
theorem not_all_degrees_coprime (hi : Irreducible M.charpoly) (hu : |M.det| = 1) :
    ¬ ∀ d ≥ 2, IsCoprime M.charpoly (tensorPower M d).charpoly :=
  fun h => not_coprime_seven M hi hu (h 7 (by norm_num))

end Psc.C4UnitCoprimeRefusal
