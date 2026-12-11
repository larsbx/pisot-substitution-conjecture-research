/- All-degree tensor weights and the nonunit field-norm obstruction.
The field is finite over Q; complex absolute value is not used. -/
import C4SpectralAlgebra
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.FieldTheory.SplittingField.Construction

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Psc.C4TensorSpectrum

open Function Matrix Polynomial Module
open scoped Kronecker IntermediateField

/-- Recursive coordinates for the complete tensor power; no Lie-sector
projection or restriction on the letters is taken. -/
def TensorIndex : ℕ → Type
  | 0 => Unit
  | n+1 => Fin 3 × TensorIndex n

instance tensorFintype (n : ℕ) : Fintype (TensorIndex n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => letI := ih; exact inferInstanceAs (Fintype (Fin 3 × TensorIndex n))

instance tensorDecEq (n : ℕ) : DecidableEq (TensorIndex n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n ih => letI := ih; exact inferInstanceAs (DecidableEq (Fin 3 × TensorIndex n))

section Tensor
variable {K : Type*} [CommRing K]

/-- The full ordered Kronecker power with one index per tensor factor. -/
noncomputable def tensorPower (M : Matrix (Fin 3) (Fin 3) K) :
    (n : ℕ) → Matrix (TensorIndex n) (TensorIndex n) K
  | 0 => 1
  | n+1 => M ⊗ₖ tensorPower M n

def weight (x : Fin 3 → K) : (n : ℕ) → TensorIndex n → K
  | 0, _ => 1
  | n+1, i => x i.1 * weight x n i.2

theorem tensor_mul (M N : Matrix (Fin 3) (Fin 3) K) (n : ℕ) :
    tensorPower (M*N) n = tensorPower M n * tensorPower N n := by
  induction n with
  | zero => simp [tensorPower]
  | succ n ih =>
    change (M*N) ⊗ₖ tensorPower (M*N) n = (M ⊗ₖ tensorPower M n) * (N ⊗ₖ tensorPower N n)
    rw [ih,mul_kronecker_mul]

theorem tensor_one (n : ℕ) : tensorPower (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (1 : Matrix (Fin 3) (Fin 3) K) ⊗ₖ tensorPower 1 n = 1
    rw [ih,one_kronecker_one]
    rfl

theorem tensor_diagonal (x : Fin 3 → K) (n : ℕ) :
    tensorPower (diagonal x) n = diagonal (weight x n) := by
  induction n with
  | zero => ext i j; cases i; cases j; simp [tensorPower,weight]
  | succ n ih =>
    change diagonal x ⊗ₖ tensorPower (diagonal x) n = diagonal (weight x (n+1))
    rw [ih,diagonal_kronecker_diagonal]
    rfl

theorem tensor_map {F : Type*} [CommRing F] (f : K →+* F)
    (M : Matrix (Fin 3) (Fin 3) K) (n : ℕ) :
    (tensorPower M n).map f = tensorPower (M.map f) n := by
  induction n with
  | zero => simp [tensorPower]
  | succ n ih =>
    ext i j : 1
    change f (M i.1 j.1 * tensorPower M n i.2 j.2) =
      f (M i.1 j.1) * tensorPower (M.map f) n i.2 j.2
    rw [map_mul,← ih]
    rfl

end Tensor

section Norm
variable {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]

/-- Absolute algebraic field norm, a rational multiplicative homomorphism. -/
noncomputable def normAbs : L →* ℚ :=
  (absHom : ℚ →*₀ ℚ).toMonoidHom.comp (Algebra.norm ℚ)

theorem normAbs_nonneg (z : L) : 0 ≤ normAbs z := abs_nonneg _

theorem normAbs_zero : normAbs (0:L) = 0 := by
  change |Algebra.norm ℚ (0:L)| = 0
  rw [Algebra.norm_zero,abs_zero]

theorem normAbs_peripheral {z : L} {k : ℕ} (hk : 0<k) (hz : z^k=1) :
    normAbs z = 1 := by
  have h := congrArg (normAbs (L:=L)) hz
  rw [map_pow,map_one] at h
  exact (pow_eq_one_iff_of_nonneg (normAbs_nonneg z) hk.ne').mp h

/-- Every root of the *actual irreducible cubic* has the same absolute
norm. Its exponent is the degree of the extension over Q(z), not a
chosen or estimated root-specific exponent. -/
theorem root_norm (M : Matrix (Fin 3) (Fin 3) ℚ)
    (hi : Irreducible M.charpoly)
    (hs : (M.charpoly.map (algebraMap ℚ L)).Splits)
    {z : L} (hz : aeval z M.charpoly = 0) :
    normAbs z = |M.det| ^ (finrank ℚ L / 3) ∧ 0 < finrank ℚ L / 3 := by
  have hmin : M.charpoly = minpoly ℚ z :=
    minpoly.eq_of_irreducible_of_monic hi hz (Matrix.charpoly_monic M)
  have hsub : finrank ℚ ℚ⟮z⟯ = 3 := by
    rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ z),← hmin,
      Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  have ht := Module.finrank_mul_finrank ℚ ℚ⟮z⟯ L
  rw [hsub] at ht
  have hpos : 0 < finrank ℚ L := Module.finrank_pos
  have he : finrank ℚ⟮z⟯ L = finrank ℚ L / 3 := by omega
  have hdeg : 0 < finrank ℚ L / 3 := by omega
  have hn := Algebra.norm_eq_prod_roots (K:=ℚ) L
    (x:=z) (show ((minpoly ℚ z).map (algebraMap ℚ L)).Splits from hmin ▸ hs)
  rw [← hmin,Polynomial.aroots_def,he] at hn
  have hd : algebraMap ℚ L M.det = ((M.charpoly.map (algebraMap ℚ L)).roots).prod := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,← Matrix.charpoly_map]
    exact Matrix.det_eq_prod_roots_charpoly_of_splits (by rwa [Matrix.charpoly_map])
  rw [← hd,← map_pow] at hn
  have hn' := (algebraMap ℚ L).injective hn
  refine ⟨?_,hdeg⟩
  change |Algebra.norm ℚ z| = _
  rw [hn',abs_pow]

theorem weight_norm (x : Fin 3 → L) (D : ℚ)
    (h : ∀ i, normAbs (x i) = D) (n : ℕ) (i : TensorIndex n) :
    normAbs (weight x n i) = D^n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    change normAbs (x i.1 * weight x n i.2) = D^(n+1)
    rw [map_mul,h,ih,pow_succ']

/-- The norm separation is uniform across *every* tensor degree ≥ 2. -/
theorem weight_not_peripheral_or_incidence
    (M : Matrix (Fin 3) (Fin 3) ℚ) (hi : Irreducible M.charpoly)
    (hs : (M.charpoly.map (algebraMap ℚ L)).Splits) (hn : 1 < |M.det|)
    (x : Fin 3 → L) (hx : ∀ i, aeval (x i) M.charpoly=0)
    {n : ℕ} (hn2 : 2≤n) (i : TensorIndex n) :
    ¬ (aeval (weight x n i) M.charpoly=0 ∨
       weight x n i=0 ∨ ∃ k : ℕ, 0<k ∧ (weight x n i)^k=1) := by
  let D := |M.det| ^ (finrank ℚ L / 3)
  have hD : 1 < D := one_lt_pow₀ hn (root_norm M hi hs (hx 0)).2.ne'
  have hweight : normAbs (weight x n i)=D^n :=
    weight_norm x D (fun j => (root_norm M hi hs (hx j)).1) n i
  have hlt : D < D^n := by
    simpa only [pow_one] using pow_lt_pow_right₀ hD (show 1<n by omega)
  intro hh
  rcases hh with h|h|⟨k,hk,h⟩
  · have hc := (root_norm M hi hs h).1
    change normAbs (weight x n i)=D at hc
    rw [hweight] at hc
    exact hlt.ne' hc
  · rw [h,normAbs_zero] at hweight
    exact (zero_lt_one.trans (hD.trans hlt)).ne' hweight.symm
  · have hc := normAbs_peripheral hk h
    rw [hweight] at hc
    exact (hD.trans hlt).ne' hc

end Norm

section Splitting
variable {L : Type*} [Field L] [Algebra ℚ L]

/-- A split irreducible cubic has three distinct roots in this finite
splitting field, not just in an algebraically closed field. -/
theorem distinct_roots_of_splits (M : Matrix (Fin 3) (Fin 3) ℚ)
    (hi : Irreducible M.charpoly)
    (hs : (M.charpoly.map (algebraMap ℚ L)).Splits) :
    ∃ x : Fin 3 → L, Injective x ∧ (∀ i, aeval (x i) M.charpoly = 0) := by
  classical
  let p := M.charpoly.map (algebraMap ℚ L)
  have hsep : p.Separable := hi.separable.map
  have hp0 : p ≠ 0 := Polynomial.map_ne_zero hi.ne_zero
  have hcard : p.roots.toFinset.card=3 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),← hs.natDegree_eq_card_roots,
      natDegree_map,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  have hmem : ∀ y : L, y∈p.roots.toFinset ↔ aeval y M.charpoly=0 := fun y => by
    rw [Multiset.mem_toFinset,mem_roots hp0,IsRoot.def]
    change (M.charpoly.map (algebraMap ℚ L)).eval y=0 ↔ _
    rw [eval_map_algebraMap]
  let e := p.roots.toFinset.equivFinOfCardEq hcard
  exact ⟨fun i=>(e.symm i:L),Subtype.val_injective.comp e.symm.injective,
    fun i=>(hmem _).mp (e.symm i).2⟩

/-- Adapt the existing diagonalization in SectorBridge to a field known
to split the cubic. The eigenvectors are actual nonzero eigenvectors. -/
theorem diagonalization_of_roots (M : Matrix (Fin 3) (Fin 3) ℚ)
    (x : Fin 3 → L) (hx : Injective x)
    (hroot : ∀ i, aeval (x i) M.charpoly=0) :
    ∃ Q : Matrix (Fin 3) (Fin 3) L, IsUnit Q.det ∧
      M.map (algebraMap ℚ L)=Q*diagonal x*Q⁻¹ := by
  classical
  let N := M.map (algebraMap ℚ L)
  have he (i : Fin 3) : Module.End.HasEigenvalue N.toLin' (x i) := by
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    rw [Matrix.charpoly_toLin',IsRoot.def]
    change (M.map (algebraMap ℚ L)).charpoly.eval (x i)=0
    rw [Matrix.charpoly_map,eval_map_algebraMap]
    exact hroot i
  choose v hv using fun i => (he i).exists_hasEigenvector
  have hli : LinearIndependent L v :=
    Module.End.eigenvectors_linearIndependent' N.toLin' x hx v hv
  let Q : Matrix (Fin 3) (Fin 3) L := Matrix.of fun r i=>v i r
  have hQ : IsUnit Q.det :=
    (Matrix.isUnit_iff_isUnit_det Q).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hli)
  have hNQ : N*Q=Q*diagonal x := by
    ext r i
    rw [mul_diagonal]
    have hvi : N *ᵥ v i = x i • v i := by
      rw [← Matrix.toLin'_apply]
      exact Module.End.mem_eigenspace_iff.mp (hv i).1
    have h := congrFun hvi r
    simp only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul] at h
    change (∑ j,N r j*v i j)=v i r*x i
    rw [h,mul_comm]
  refine ⟨Q,hQ,?_⟩
  change N=Q*diagonal x*Q⁻¹
  rw [← hNQ]
  exact (Matrix.mul_nonsing_inv_cancel_right Q N hQ).symm

/-- The characteristic polynomial of the full tensor power in a
splitting field is the product of exactly the ordered tensor weights. -/
theorem tensor_charpoly_split (M : Matrix (Fin 3) (Fin 3) ℚ)
    (x : Fin 3 → L) (Q : Matrix (Fin 3) (Fin 3) L)
    (hQ : IsUnit Q.det)
    (hdiag : M.map (algebraMap ℚ L)=Q*diagonal x*Q⁻¹) (n : ℕ) :
    ((tensorPower M n).charpoly.map (algebraMap ℚ L)) =
      ∏ i : TensorIndex n, (X-C (weight x n i)) := by
  rw [← Matrix.charpoly_map,tensor_map,hdiag,tensor_mul,tensor_mul,
    Matrix.charpoly_mul_comm (tensorPower Q n * tensorPower (diagonal x) n)
      (tensorPower Q⁻¹ n),
    ← mul_assoc,← tensor_mul,Matrix.nonsing_inv_mul Q hQ,tensor_one,one_mul,
    tensor_diagonal,Matrix.charpoly_diagonal]

end Splitting

/-- A polynomial which has no common root with a polynomial that splits
in the chosen extension is coprime already over Q. -/
theorem coprime_of_split_no_common {L : Type*} [Field L] [Algebra ℚ L]
    (p q : ℚ[X]) (hq0 : q ≠ 0) (hs : (q.map (algebraMap ℚ L)).Splits)
    (hno : ∀ z : L, aeval z q=0 → aeval z p≠0) : IsCoprime p q := by
  refine isCoprime_of_dvd p q (fun h=>hq0 h.2) ?_
  intro r hr hr0 hp hq
  have hs' := hs.of_dvd (Polynomial.map_ne_zero hq0) (Polynomial.map_dvd _ hq)
  have hdeg : (r.map (algebraMap ℚ L)).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    intro hd
    have hc := eq_C_of_natDegree_eq_zero (natDegree_eq_of_degree_eq_some hd)
    have hc0 : r.coeff 0 ≠ 0 := by
      intro hh
      exact hr0 (hc.trans (by rw [hh,C_0]))
    exact hr (Polynomial.isUnit_iff.mpr ⟨_,isUnit_iff_ne_zero.mpr hc0,hc.symm⟩)
  obtain ⟨z,hz⟩ := hs'.exists_eval_eq_zero hdeg
  rw [eval_map_algebraMap] at hz
  exact hno z (aeval_eq_zero_of_dvd_aeval_eq_zero hq hz)
    (aeval_eq_zero_of_dvd_aeval_eq_zero hp hz)

/-- **All nonunit tensor degrees are separated from every edge
polynomial with the stated literal incidence/peripheral root bound.**
The splitting field and diagonalization are constructed internally. -/
theorem tensor_coprime (M : Matrix (Fin 3) (Fin 3) ℚ)
    (hi : Irreducible M.charpoly) (hn : 1 < |M.det|) (p : ℚ[X])
    (hroot : ∀ {L : Type} [Field L] [Algebra ℚ L] (z : L),
      aeval z p=0 → aeval z M.charpoly=0 ∨ z=0 ∨ ∃ k : ℕ,0<k ∧ z^k=1)
    (n : ℕ) (hn2 : 2≤n) : IsCoprime p (tensorPower M n).charpoly := by
  classical
  let L := M.charpoly.SplittingField
  letI : Field L := inferInstanceAs (Field M.charpoly.SplittingField)
  letI : Algebra ℚ L := inferInstanceAs (Algebra ℚ M.charpoly.SplittingField)
  letI : FiniteDimensional ℚ L := inferInstanceAs (FiniteDimensional ℚ M.charpoly.SplittingField)
  have hs : (M.charpoly.map (algebraMap ℚ L)).Splits := Polynomial.SplittingField.splits M.charpoly
  obtain ⟨x,hx,hxroot⟩ := distinct_roots_of_splits M hi hs
  obtain ⟨Q,hQ,hdiag⟩ := diagonalization_of_roots M x hx hxroot
  have hsplit := tensor_charpoly_split M x Q hQ hdiag n
  apply coprime_of_split_no_common (L:=L) p (tensorPower M n).charpoly
    (Matrix.charpoly_monic _).ne_zero
  · rw [hsplit]
    exact Polynomial.Splits.prod (fun i _ => Polynomial.Splits.X_sub_C _)
  · intro z hz hp
    rw [← eval_map_algebraMap,hsplit,Polynomial.eval_prod] at hz
    obtain ⟨i,_,hi'⟩ := Finset.prod_eq_zero_iff.mp hz
    have hz' : z=weight x n i := sub_eq_zero.mp (by simpa only [eval_sub,eval_X,eval_C] using hi')
    subst z
    exact weight_not_peripheral_or_incidence M hi hs hn x hxroot hn2 i (hroot _ hp)

end Psc.C4TensorSpectrum
