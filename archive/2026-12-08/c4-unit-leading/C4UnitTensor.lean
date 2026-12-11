/- Exact resonance on the same full ordered tensor as L0. -/
import C4UnitResonance
import C4RawLeadingDefect
import GaloisTensorDraft

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Psc.C4UnitTensor
open Function Matrix Polynomial
open Psc.C4UnitResonance Psc.C4TensorSpectrum Psc.C4TruncatedTop
open Psc.C4SpectrumCore

structure UnitRoots (M : Matrix (Fin 3) (Fin 3) ℚ) where
  x : Fin 3 → ℂ
  irreducible : Irreducible M.charpoly
  distinct : Injective x
  root : ∀ i, aeval (x i) M.charpoly = 0
  expanding : 1 < ‖x 0‖
  small_one : ‖x 1‖ < 1
  small_two : ‖x 2‖ < 1
  unit_det : |M.det| = 1

theorem det_product (M : Matrix (Fin 3) (Fin 3) ℚ) (x : Fin 3 → ℂ)
    (V : Matrix (Fin 3) (Fin 3) ℂ) (hV : IsUnit V.det)
    (hdiag : M.map (algebraMap ℚ ℂ) = V * diagonal x * V⁻¹) :
    (algebraMap ℚ ℂ M.det) = x 0*x 1*x 2 := by
  have h : M.map (algebraMap ℚ ℂ) * V = V * diagonal x := by
    rw [hdiag, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hV, mul_one]
  have hh := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_mul] at hh
  change ((algebraMap ℚ ℂ).mapMatrix M).det * V.det = V.det * (diagonal x).det at hh
  rw [← RingHom.map_det,Matrix.det_diagonal,Fin.prod_univ_three] at hh
  exact mul_right_cancel₀ hV.ne_zero (by simpa [mul_comm] using hh)

variable {M : Matrix (Fin 3) (Fin 3) ℚ} (R : UnitRoots M)

theorem root_product_eq_det : R.x 0*R.x 1*R.x 2 = algebraMap ℚ ℂ M.det := by
  obtain ⟨V,hV,hdiag⟩ := diagonalization_of_roots M R.x R.distinct R.root
  exact (det_product M R.x V hV hdiag).symm

theorem product_torsion : Torsion (R.x 0*R.x 1*R.x 2) := by
  rw [root_product_eq_det R]
  have h : M.det=1 ∨ M.det= -1 := (abs_eq (by norm_num : (0:ℚ)≤1)).mp R.unit_det
  rcases h with h | h <;> exact ⟨2,by decide,by simp [h]⟩

private theorem ne01 : R.x 0 ≠ R.x 1 := fun h=>by have := R.distinct h; omega
private theorem ne02 : R.x 0 ≠ R.x 2 := fun h=>by have := R.distinct h; omega
private theorem ne12 : R.x 1 ≠ R.x 2 := fun h=>by have := R.distinct h; omega

theorem all_roots_ne_zero (i : Fin 3) : R.x i ≠ 0 := by
  obtain ⟨h0,h1,h2⟩ := roots_ne_zero (product_torsion R)
  fin_cases i <;> assumption

def counts (d : ℕ) (i : TensorIndex d) (a : Fin 3) : ℕ := (indexWord d i).count a

theorem counts_total (d : ℕ) (i : TensorIndex d) :
    counts d i 0+counts d i 1+counts d i 2=d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Fin 3 × TensorIndex d at i
    rcases i with ⟨a,i⟩
    have h := ih i
    fin_cases a <;> simp [counts,indexWord] <;> simp [counts] at h <;> omega

theorem weight_counts (x : Fin 3 → ℂ) (d : ℕ) (i : TensorIndex d) :
    weight x d i = x 0^(counts d i 0)*x 1^(counts d i 1)*x 2^(counts d i 2) := by
  induction d with
  | zero => simp [weight,counts,indexWord]
  | succ d ih =>
    change Fin 3 × TensorIndex d at i
    rcases i with ⟨a,i⟩
    change x a * weight x d i = _
    rw [ih i]
    fin_cases a <;> simp [counts,indexWord,pow_succ] <;> ring

theorem weight_pow (x : Fin 3 → ℂ) (P d : ℕ) (i : TensorIndex d) :
    weight (fun a=>x a^P) d i = (weight x d i)^P := by
  induction d with
  | zero => simp [weight]
  | succ d ih =>
    change Fin 3 × TensorIndex d at i
    rcases i with ⟨a,i⟩
    simp only [weight,ih i,mul_pow]

theorem weight_ne_zero (d : ℕ) (i : TensorIndex d) :
    weight R.x d i ≠ 0 := by
  rw [weight_counts]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (all_roots_ne_zero R 0))
    (pow_ne_zero _ (all_roots_ne_zero R 1))) (pow_ne_zero _ (all_roots_ne_zero R 2))

theorem powered_weight_torsion (P d : ℕ) (hP : 0<P) (i : TensorIndex d) :
    Torsion (weight (fun a=>R.x a^P) d i) ↔
      counts d i 0=counts d i 1 ∧ counts d i 1=counts d i 2 := by
  rw [weight_pow,weight_counts]
  exact powered_torsion_iff R.irreducible (by simp [Matrix.charpoly_natDegree_eq_dim])
    (R.root 0) (R.root 1) (R.root 2) (ne01 R) (ne02 R) (ne12 R)
    R.small_one R.small_two (product_torsion R) P _ _ _ hP

def IncidenceShape (d : ℕ) (i : TensorIndex d) (a : Fin 3) : Prop :=
  ∃ m : ℕ, ∀ b : Fin 3, counts d i b = m + if b=a then 1 else 0

/-- Exact ratio resonance relative to a powered incidence root. -/
theorem powered_weight_ratio (P d : ℕ) (hP : 0<P) (i : TensorIndex d) (a : Fin 3) :
    Torsion (weight (fun b=>R.x b^P) d i / R.x a^P) ↔ IncidenceShape d i a := by
  rw [weight_pow,← div_pow,torsion_pow_iff hP,weight_counts]
  fin_cases a
  · change Torsion (R.x 0^counts d i 0*R.x 1^counts d i 1*R.x 2^counts d i 2/R.x 0) ↔ IncidenceShape d i 0
    rw [beta_ratio_torsion R.irreducible (by simp [Matrix.charpoly_natDegree_eq_dim])
      (R.root 0) (R.root 1) (R.root 2) (ne01 R) (ne02 R) (ne12 R)
      R.small_one R.small_two (product_torsion R)]
    constructor
    · rintro ⟨ha,hb⟩
      refine ⟨counts d i 1,?_⟩
      intro b
      fin_cases b <;> simp_all
    · rintro ⟨m,hm⟩
      have h0 := hm 0
      have h1 := hm 1
      have h2 := hm 2
      simp at h0 h1 h2
      omega
  · change Torsion (R.x 0^counts d i 0*R.x 1^counts d i 1*R.x 2^counts d i 2/R.x 1) ↔ IncidenceShape d i 1
    rw [alpha_ratio_torsion R.irreducible (by simp [Matrix.charpoly_natDegree_eq_dim])
      (R.root 0) (R.root 1) (R.root 2) (ne01 R) (ne02 R) (ne12 R)
      R.small_one R.small_two (product_torsion R)]
    constructor
    · rintro ⟨ha,hb⟩
      refine ⟨counts d i 0,?_⟩
      intro b
      fin_cases b <;> simp_all
    · rintro ⟨m,hm⟩
      have h0 := hm 0
      have h1 := hm 1
      have h2 := hm 2
      simp at h0 h1 h2
      omega
  · change Torsion (R.x 0^counts d i 0*R.x 1^counts d i 1*R.x 2^counts d i 2/R.x 2) ↔ IncidenceShape d i 2
    rw [gamma_ratio_torsion R.irreducible (by simp [Matrix.charpoly_natDegree_eq_dim])
      (R.root 0) (R.root 1) (R.root 2) (ne01 R) (ne02 R) (ne12 R)
      R.small_one R.small_two (product_torsion R)]
    constructor
    · rintro ⟨ha,hb⟩
      refine ⟨counts d i 0,?_⟩
      intro b
      fin_cases b <;> simp_all
    · rintro ⟨m,hm⟩
      have h0 := hm 0
      have h1 := hm 1
      have h2 := hm 2
      simp at h0 h1 h2
      omega

theorem shape_degree {d : ℕ} {i : TensorIndex d} {a : Fin 3}
    (h : IncidenceShape d i a) : ∃ m : ℕ, d=3*m+1 := by
  obtain ⟨m,hm⟩ := h
  have he := counts_total d i
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  refine ⟨m,?_⟩
  fin_cases a <;> simp at h0 h1 h2 <;> omega

theorem shape_weight {d : ℕ} {i : TensorIndex d} {a : Fin 3} {m : ℕ}
    (h : ∀ b : Fin 3,counts d i b=m + if b=a then 1 else 0) :
    weight R.x d i = (algebraMap ℚ ℂ M.det)^m * R.x a := by
  rw [weight_counts,← root_product_eq_det R,mul_pow,mul_pow]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [h0,h1,h2]
  fin_cases a <;> simp [pow_succ] <;> ring

/-- Exact equality requires det^(m*P)=1, not merely ratio torsion. -/
theorem powered_incidence_eq (P d : ℕ) (hP : 0<P) (i : TensorIndex d) (a : Fin 3) :
    weight (fun b=>R.x b^P) d i = R.x a^P ↔
      ∃ m : ℕ,(∀ b : Fin 3,counts d i b=m + if b=a then 1 else 0) ∧
        (algebraMap ℚ ℂ M.det)^(m*P)=1 := by
  constructor
  · intro h
    have ht : Torsion (weight (fun b=>R.x b^P) d i / R.x a^P) := by
      rw [h,div_self (pow_ne_zero _ (all_roots_ne_zero R a))]
      exact ⟨1,by decide,by simp⟩
    obtain ⟨m,hm⟩ := (powered_weight_ratio R P d hP i a).mp ht
    refine ⟨m,hm,?_⟩
    rw [weight_pow,shape_weight R hm,mul_pow,← pow_mul] at h
    exact mul_right_cancel₀ (pow_ne_zero _ (all_roots_ne_zero R a)) (by simpa using h)
  · rintro ⟨m,hm,he⟩
    rw [weight_pow,shape_weight R hm,mul_pow,← pow_mul,he,one_mul]

theorem powered_diagonal (V : Matrix (Fin 3) (Fin 3) ℂ) (hV : IsUnit V.det)
    (hdiag : M.map (algebraMap ℚ ℂ)=V*diagonal R.x*V⁻¹) (P : ℕ) :
    (M^P).map (algebraMap ℚ ℂ) = V*diagonal (fun a=>R.x a^P)*V⁻¹ := by
  rw [← RingHom.mapMatrix_apply, map_pow]
  exact Psc.GaloisTensorDraft.similarity_pow _ V V⁻¹ R.x
    (Matrix.mul_nonsing_inv _ hV) (Matrix.nonsing_inv_mul _ hV) hdiag P

theorem powered_incidence_roots (V : Matrix (Fin 3) (Fin 3) ℂ) (hV : IsUnit V.det)
    (hdiag : M.map (algebraMap ℚ ℂ)=V*diagonal R.x*V⁻¹) (P : ℕ)
    (z : ℂ) (hz : aeval z (M^P).charpoly=0) :
    ∃ a : Fin 3,z=R.x a^P := by
  have he : ((M^P).charpoly.map (algebraMap ℚ ℂ)) =
      ∏ a : Fin 3,(Polynomial.X-Polynomial.C (R.x a^P)) := by
    rw [← Matrix.charpoly_map,powered_diagonal R V hV hdiag P,
      Matrix.charpoly_mul_comm (V*diagonal (fun a=>R.x a^P)) V⁻¹,
      ← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hV,one_mul,Matrix.charpoly_diagonal]
  have hr : eval z ((M^P).charpoly.map (algebraMap ℚ ℂ))=0 := by
    rwa [eval_map_algebraMap]
  rw [he,Polynomial.eval_prod] at hr
  obtain ⟨a,_,ha⟩ := Finset.prod_eq_zero_iff.mp hr
  exact ⟨a,by simpa [sub_eq_zero] using ha⟩

end Psc.C4UnitTensor
