/- Replay adapter: exact archived ordered-tensor infrastructure; replace only
the nonunit fixed-vector proof by the merged finite splitting-field norm route. -/
import C4TensorSpectrum
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Complex.Norm

namespace Psc.GaloisTensorDraft
open Polynomial Matrix
open scoped Kronecker
section Tensor
universe u
variable {α : Type u} {K : Type*} [Fintype α] [DecidableEq α] [Field K]

/-- Ordered, not symmetric, tensor words. Degree zero has a single index. Reducible, so that
`WI α (d+1)` is definitionally `α × WI α d`. -/
abbrev WI (α : Type u) (d : ℕ) : Type u := Nat.rec PUnit (fun _ T => α × T) d

/-- The finite structure of `WI α d`, by recursion on the degree. -/
def fintypeWI : (d : ℕ) → Fintype (WI α d)
  | 0 => inferInstanceAs (Fintype PUnit)
  | d+1 => letI := fintypeWI d; inferInstanceAs (Fintype (α × WI α d))

instance (d : ℕ) : Fintype (WI α d) := fintypeWI d

/-- Decidable equality on `WI α d`, by recursion on the degree. -/
def decEqWI : (d : ℕ) → DecidableEq (WI α d)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | d+1 => letI := decEqWI d; inferInstanceAs (DecidableEq (α × WI α d))

instance (d : ℕ) : DecidableEq (WI α d) := decEqWI d

/-- Concrete iterated Kronecker matrix, one factor per word position. -/
def tensor (A : Matrix α α K) : (d : ℕ) → Matrix (WI α d) (WI α d) K
  | 0 => 1
  | d+1 => A ⊗ₖ tensor A d

/-- Diagonal values of the ordered tensor. -/
def diagValue (lam : α → K) : (d : ℕ) → WI α d → K
  | 0, _ => 1
  | d+1, (a,w) => lam a * diagValue lam d w

theorem tensor_mul (A B : Matrix α α K) (d : ℕ) :
    tensor (A*B) d = tensor A d * tensor B d := by
  induction d with
  | zero => simp [tensor]
  | succ d ih => simp only [tensor, ih, Matrix.mul_kronecker_mul]; rfl

theorem tensor_one (d : ℕ) : tensor (1 : Matrix α α K) d = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [tensor, ih, Matrix.one_kronecker_one]; rfl

theorem tensor_pow (A : Matrix α α K) (d n : ℕ) :
    tensor (A^n) d = tensor A d ^ n := by
  induction n with
  | zero => simpa using (tensor_one (α := α) (K := K) d)
  | succ n ih => rw [pow_succ, tensor_mul, ih, pow_succ]

theorem tensor_diagonal (lam : α → K) (d : ℕ) :
    tensor (Matrix.diagonal lam) d = Matrix.diagonal (diagValue lam d) := by
  induction d with
  | zero => ext i j; cases i; cases j; simp [tensor, diagValue]
  | succ d ih =>
    rw [tensor, ih]
    ext ⟨a,u⟩ ⟨b,v⟩
    by_cases h : a = b <;> by_cases h' : u = v <;>
      simp [Matrix.kronecker_apply, Matrix.diagonal_apply, diagValue, h, h', Prod.ext_iff]

/-- Change of basis via explicit two-sided inverse; all eigenvalue information
is isolated in the given diagonal. -/
theorem fixed_tensor_zero (A P Q : Matrix α α K) (lam : α → K)
    (hPQ : P*Q=1) (hQP : Q*P=1)
    (hA : A = P * Matrix.diagonal lam * Q)
    (d : ℕ) (hlam : ∀ w, diagValue lam d w ≠ 1)
    (v : WI α d → K) (hv : tensor A d *ᵥ v = v) : v = 0 := by
  have hpq : tensor P d * tensor Q d = 1 := by rw [← tensor_mul, hPQ, tensor_one]
  have hqp : tensor Q d * tensor P d = 1 := by rw [← tensor_mul, hQP, tensor_one]
  let z := tensor Q d *ᵥ v
  have hf : Matrix.diagonal (diagValue lam d) *ᵥ z = z := by
    have hh := congrArg (fun t => tensor Q d *ᵥ t) hv
    rw [hA, tensor_mul, tensor_mul, tensor_diagonal] at hh
    simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hqp, one_mul, z] using hh
  have hz : z = 0 := by
    funext w
    have hh := congrFun hf w
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply] at hh
    by_contra hn
    apply hlam w
    exact (mul_right_cancel₀ hn (by simpa using hh : diagValue lam d w * z w = 1 * z w))
  calc
    v = tensor P d *ᵥ z := by simp [z, Matrix.mulVec_mulVec, hpq]
    _ = 0 := by simp [hz]
/-- Tensor change of basis is compatible with taking positive powers. -/
theorem similarity_pow (A P Q : Matrix α α K) (lam : α → K)
    (hPQ : P*Q=1) (hQP : Q*P=1) (hA : A = P * Matrix.diagonal lam * Q)
    (n : ℕ) : A^n = P * Matrix.diagonal (fun a => lam a ^ n) * Q := by
  induction n with
  | zero => simpa [Matrix.diagonal_one] using hPQ.symm
  | succ n ih =>
    rw [pow_succ, ih, hA]
    calc
      _ = P * Matrix.diagonal (fun a => lam a ^ n) * (Q*P) * Matrix.diagonal lam * Q := by noncomm_ring
      _ = _ := by
        rw [hQP, mul_one, Matrix.mul_assoc P, Matrix.diagonal_mul_diagonal]
        simp [pow_succ, Matrix.mul_assoc]

end Tensor
open Psc.C4TensorSpectrum

theorem tensor_map_generic {L : Type*} [Field L] [Algebra ℚ L]
    (M : Matrix (Fin 3) (Fin 3) ℚ) (d : ℕ) :
    (tensor M d).map (algebraMap ℚ L) = tensor (M.map (algebraMap ℚ L)) d := by
  induction d with
  | zero => ext i j; cases i; cases j; simp [tensor]
  | succ d ih =>
    ext ⟨a,u⟩ ⟨b,v⟩
    simp only [tensor, Matrix.kronecker_apply, Matrix.map_apply, map_mul]
    rw [← ih]
    rfl

theorem diagValue_norm {L : Type*} [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] (x : Fin 3 → L) (D : ℚ)
    (h : ∀ i, normAbs (x i) = D) (d : ℕ) (w : WI (Fin 3) d) :
    normAbs (diagValue x d w) = D^d := by
  induction d with
  | zero => simp [diagValue]
  | succ d ih =>
    change Fin 3 × WI (Fin 3) d at w
    rcases w with ⟨a,w⟩
    rw [diagValue, map_mul, h, ih, pow_succ']

theorem fixed_tensor_zero_nonunit (M : Matrix (Fin 3) (Fin 3) ℚ)
    (hM : Irreducible M.charpoly) (hdet : 1 < ‖(M.det : ℂ)‖)
    (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (v : WI (Fin 3) d → ℚ) (hv : tensor (M^n) d *ᵥ v = v) : v = 0 := by
  classical
  have hdetq : 1 < |M.det| := by
    rw [Complex.norm_ratCast, ← Rat.cast_abs] at hdet
    exact_mod_cast hdet
  let L := M.charpoly.SplittingField
  letI : Field L := inferInstanceAs (Field M.charpoly.SplittingField)
  letI : Algebra ℚ L := inferInstanceAs (Algebra ℚ M.charpoly.SplittingField)
  letI : FiniteDimensional ℚ L := inferInstanceAs (FiniteDimensional ℚ M.charpoly.SplittingField)
  have hs : (M.charpoly.map (algebraMap ℚ L)).Splits := Polynomial.SplittingField.splits M.charpoly
  obtain ⟨x,hx,hroot⟩ := distinct_roots_of_splits M hM hs
  obtain ⟨Q,hQ,hdiag⟩ := diagonalization_of_roots M x hx hroot
  let D : ℚ := |M.det| ^ (Module.finrank ℚ L / 3)
  have hD : 1 < D := one_lt_pow₀ hdetq (root_norm M hM hs (hroot 0)).2.ne'
  have hxD (a : Fin 3) : normAbs (x a ^ n) = D^n := by
    rw [map_pow, (root_norm M hM hs (hroot a)).1]
  have hdiag' : ∀ w : WI (Fin 3) d, diagValue (fun a => x a^n) d w ≠ 1 := by
    intro w he
    have hw := diagValue_norm (fun a => x a^n) (D^n) hxD d w
    rw [he,map_one] at hw
    exact (one_lt_pow₀ (one_lt_pow₀ hD hn.ne') hd.ne').ne' hw.symm
  have hL : tensor ((M.map (algebraMap ℚ L))^n) d *ᵥ
      (fun w => algebraMap ℚ L (v w)) = fun w => algebraMap ℚ L (v w) := by
    funext w
    have h := congrArg (fun f => algebraMap ℚ L (f w)) hv
    rw [RingHom.map_mulVec, tensor_map_generic, Matrix.map_pow] at h
    exact h
  have hz := fixed_tensor_zero _ Q Q⁻¹ (fun a => x a^n)
    (Matrix.mul_nonsing_inv _ hQ) (Matrix.nonsing_inv_mul _ hQ)
    (similarity_pow _ _ _ _ (Matrix.mul_nonsing_inv _ hQ) (Matrix.nonsing_inv_mul _ hQ) hdiag n)
    d hdiag' _ hL
  funext w
  apply (algebraMap ℚ L).injective
  simpa using congrFun hz w
end Psc.GaloisTensorDraft
