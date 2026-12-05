/-
Candidate continuation, not kernel-checked. Uses the merged repository's
SectorBridge and GaloisOrbit rather than a new field-norm development.
-/
import PscVerif.SectorBridge
import PscVerif.GaloisOrbit
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.NoncommRing

namespace Psc.GaloisTensorDraft
open Polynomial Matrix
open scoped Kronecker

section RootRelations
variable {f : ℚ[X]} {x y z : ℂ}

private def Rel (x y z : ℂ) (a b c : ℕ) : Prop := x^a * y^b * z^c = 1

private theorem transport_rel {x' y' z' : ℂ}
    (h : ∀ (q : ℚ[X]) (a b c : ℕ), aeval (x^a*y^b*z^c) q = 0 →
      aeval (x'^a*y'^b*z'^c) q = 0) :
    ∀ a b c, Rel x y z a b c → Rel x' y' z' a b c := by
  intro a b c he
  have hr : aeval (x^a*y^b*z^c) (X - 1 : ℚ[X]) = 0 := by
    simp [Rel] at he
    simp [he]
  have ht := h (X - 1) a b c hr
  simpa [Rel, sub_eq_zero] using ht

/-- For three distinct conjugates, their multiplicative relations are
closed under cyclic rotation. Only the existing transitivity endpoint is
used: either an actual 3-cycle is returned, or two transpositions compose.
No Pisot modulus hypothesis or norm extension is needed. -/
theorem cyclic_relations (hf : Irreducible f) (hdeg : f.natDegree = 3)
    (hx : aeval x f = 0) (hy : aeval y f = 0) (hz : aeval z f = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∀ a b c, Rel x y z a b c → Rel x y z c a b ∧ Rel x y z b c a := by
  obtain ⟨u,v,w,hp,hu,-,-,ht⟩ := Psc.GaloisOrbit.exists_conj
    hf hdeg hx hy hz hxy hxz hyz hx hy
  have hu' := hu rfl
  have ht' := transport_rel ht
  have h₁ : (∀ a b c, Rel x y z a b c → Rel x y z b a c) ∨
      (∀ a b c, Rel x y z a b c → Rel x y z c a b) := by
    rcases hp with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ |
      ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ <;>
      simp only [h1,h2,h3] at hu' ht'
    · exact (hxy hu').elim
    · exact (hxy hu').elim
    · left; intro a b c h; simpa [Rel, mul_comm, mul_left_comm, mul_assoc] using ht' a b c h
    · right; intro a b c h; simpa [Rel, mul_comm, mul_left_comm, mul_assoc] using ht' a b c h
    · exact (hyz hu'.symm).elim
    · exact (hyz hu'.symm).elim
  have hcycle : (∀ a b c, Rel x y z a b c → Rel x y z c a b) ∨
      (∀ a b c, Rel x y z a b c → Rel x y z b c a) := by
    rcases h₁ with hswap | hcyc
    · obtain ⟨u,v,w,hp,hu,-,-,ht⟩ := Psc.GaloisOrbit.exists_conj
        hf hdeg hx hy hz hxy hxz hyz hx hz
      have hu' := hu rfl
      have ht' := transport_rel ht
      rcases hp with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ |
        ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ <;>
        simp only [h1,h2,h3] at hu' ht'
      · exact (hxz hu').elim
      · exact (hxz hu').elim
      · exact (hyz hu').elim
      · exact (hyz hu').elim
      · right; intro a b c h; simpa [Rel, mul_comm, mul_left_comm, mul_assoc] using ht' a b c h
      · left; intro a b c h
        have hs := hswap a b c h
        simpa [Rel, mul_comm, mul_left_comm, mul_assoc] using ht' b a c hs
    · exact Or.inl hcyc
  intro a b c h
  rcases hcycle with hc | hc
  · have h' := hc a b c h
    exact ⟨h', hc c a b h'⟩
  · have h' := hc a b c h
    exact ⟨hc b c a h', h'⟩

/-- Multiply all three cyclic conjugate relations. The determinant norm
obstruction is reduced to a single positive power of the root product. -/
theorem monomial_ne_one (hf : Irreducible f) (hdeg : f.natDegree = 3)
    (hx : aeval x f = 0) (hy : aeval y f = 0) (hz : aeval z f = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdet : 1 < ‖x*y*z‖) (a b c : ℕ) (hd : 0 < a+b+c) :
    x^a*y^b*z^c ≠ 1 := by
  intro he
  obtain ⟨h₁,h₂⟩ := cyclic_relations hf hdeg hx hy hz hxy hxz hyz a b c he
  change x^c*y^a*z^b = 1 at h₁
  change x^b*y^c*z^a = 1 at h₂
  have hp : (x*y*z)^(a+b+c) = 1 := by
    calc
      _ = (x^a*y^b*z^c)*(x^c*y^a*z^b)*(x^b*y^c*z^a) := by
        simp only [mul_pow, pow_add]; ring
      _ = 1 := by rw [he,h₁,h₂]; simp
  have hlarge : 1 < ‖x*y*z‖^(a+b+c) := one_lt_pow₀ hdet hd.ne'
  rw [← norm_pow, hp, norm_one] at hlarge
  exact (lt_irrefl _ hlarge)
end RootRelations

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


section Binding
/-- Multiplicities of the three symbols in an ordered tensor index. -/
def counts : (d : ℕ) → WI (Fin 3) d → Fin 3 → ℕ
  | 0, _, _ => 0
  | d+1, (a,w), b => (if a=b then 1 else 0) + counts d w b

theorem counts_total (d : ℕ) (w : WI (Fin 3) d) :
    counts d w 0 + counts d w 1 + counts d w 2 = d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Fin 3 × WI (Fin 3) d at w
    rcases w with ⟨a,w⟩
    have h := ih w
    fin_cases a <;> simp [counts] <;> omega

theorem diagValue_counts (x : Fin 3 → ℂ) (d : ℕ) (w : WI (Fin 3) d) :
    diagValue x d w = x 0^(counts d w 0) * x 1^(counts d w 1) * x 2^(counts d w 2) := by
  induction d with
  | zero => simp [diagValue, counts]
  | succ d ih =>
    change Fin 3 × WI (Fin 3) d at w
    rcases w with ⟨a,w⟩
    rw [diagValue, ih w]
    fin_cases a <;> simp [counts, pow_add] <;> ring

/-- Scalar extension is entrywise, preserving the ordered tensor indexing. -/
theorem tensor_map_rat (M : Matrix (Fin 3) (Fin 3) ℚ) (d : ℕ) :
    (tensor M d).map (algebraMap ℚ ℂ) = tensor (M.map (algebraMap ℚ ℂ)) d := by
  induction d with
  | zero => ext i j; cases i; cases j; simp [tensor]
  | succ d ih =>
    ext ⟨a,u⟩ ⟨b,v⟩
    simp only [tensor, Matrix.kronecker_apply, Matrix.map_apply, map_mul]
    rw [← ih]
    rfl

/-- Candidate endpoint on the actual rational matrix: uses the existing
complex diagonalization and determinant/root identity. -/
theorem fixed_tensor_zero_nonunit (M : Matrix (Fin 3) (Fin 3) ℚ)
    (hM : Irreducible M.charpoly) (hdet : 1 < ‖(M.det : ℂ)‖)
    (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (v : WI (Fin 3) d → ℚ) (hv : tensor (M^n) d *ᵥ v = v) : v = 0 := by
  classical
  obtain ⟨x,hx,hr,-,P,hP,hMP⟩ := Psc.SectorBridge.exists_diagonalization (L := ℂ) M hM
  have hxy : x 0 ≠ x 1 := fun h => by have := hx h; omega
  have hxz : x 0 ≠ x 2 := fun h => by have := hx h; omega
  have hyz : x 1 ≠ x 2 := fun h => by have := hx h; omega
  have hrootprod := Psc.SectorBridge.det_eq_mul_roots M (hr 0) (hr 1) (hr 2) hxy hxz hyz
  have hdet' : 1 < ‖x 0*x 1*x 2‖ := by rwa [← hrootprod]
  have hdiag : ∀ w : WI (Fin 3) d, diagValue (fun a => x a^n) d w ≠ 1 := by
    intro w
    rw [diagValue_counts]
    simp only [← pow_mul]
    apply monomial_ne_one hM (by simp [Matrix.charpoly_natDegree_eq_dim])
      (hr 0) (hr 1) (hr 2) hxy hxz hyz hdet'
    rw [← mul_add, ← mul_add, counts_total]
    exact Nat.mul_pos hn hd
  have hC : tensor ((M.map (algebraMap ℚ ℂ))^n) d *ᵥ
      (fun w => algebraMap ℚ ℂ (v w)) = fun w => algebraMap ℚ ℂ (v w) := by
    funext w
    have h := congrArg (fun f => algebraMap ℚ ℂ (f w)) hv
    rw [RingHom.map_mulVec, tensor_map_rat, Matrix.map_pow] at h
    exact h
  have hz := fixed_tensor_zero _ P P⁻¹ (fun a => x a^n)
    (Matrix.mul_nonsing_inv _ hP) (Matrix.nonsing_inv_mul _ hP)
    (similarity_pow _ _ _ _ (Matrix.mul_nonsing_inv _ hP) (Matrix.nonsing_inv_mul _ hP) hMP n)
    d hdiag _ hC
  funext w
  apply (algebraMap ℚ ℂ).injective
  simpa using congrFun hz w
end Binding
end Psc.GaloisTensorDraft
