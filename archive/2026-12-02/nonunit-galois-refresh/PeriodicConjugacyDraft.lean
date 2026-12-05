/- Candidate only, outside the governed proof bank. Compile after GaloisTensorDraft and the
   padded-obstruction chain through RefreshBindingDraft.
   An endomorphism of the free group on three letters whose abelianized incidence is irreducible
   with determinant of absolute value greater than one has no nontrivial periodic conjugacy class. -/
import GaloisTensorDraft
import RefreshBindingDraft

namespace Psc.PeriodicConjugacyDraft
open Matrix Psc.GaloisTensorDraft Psc.RefreshBindingDraft Psc.LeadingCoefficientDraft

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The word of an ordered tensor index. -/
def toList : (d : ℕ) → WI α d → List α
  | 0, _ => []
  | d + 1, (a, x) => a :: toList d x

theorem length_toList : ∀ (d : ℕ) (x : WI α d), (toList d x).length = d
  | 0, _ => rfl
  | d + 1, (a, x) => by simp [toList, length_toList d x]

theorem exists_toList : ∀ (d : ℕ) (v : List α), v.length = d → ∃ x : WI α d, toList d x = v
  | 0, [], _ => ⟨PUnit.unit, rfl⟩
  | 0, _ :: _, h => absurd h (by simp)
  | _ + 1, [], h => absurd h (by simp)
  | d + 1, a :: v, h => by
    obtain ⟨x, hx⟩ := exists_toList d v (by simpa using h)
    exact ⟨(a, x), by simp [toList, hx]⟩

theorem sum_wordsOf_eq {M : Type*} [AddCommMonoid M] :
    ∀ (d : ℕ) (f : List α → M), ∑ u ∈ wordsOf d, f u = ∑ x : WI α d, f (toList d x)
  | 0, f => by
    rw [wordsOf, Finset.sum_singleton]
    exact (Fintype.sum_unique (fun x : PUnit => f (toList 0 x))).symm
  | d + 1, f => by
    rw [sum_wordsOf_succ]
    simp_rw [sum_wordsOf_eq d]
    exact (Fintype.sum_prod_type (fun y : α × WI α d => f (toList (d + 1) y))).symm

/-- The abelianized incidence of `φ` as a matrix: column `a` counts the letters of `φ a`. -/
noncomputable def incMat (φ : FreeGroup α →* FreeGroup α) : Matrix α α ℚ :=
  Matrix.of fun b a => inc φ b a

theorem tensor_apply (φ : FreeGroup α →* FreeGroup α) :
    ∀ (d : ℕ) (y x : WI α d), tensor (incMat φ) d y x = tw (inc φ) (toList d x) (toList d y)
  | 0, PUnit.unit, PUnit.unit => by simp [tensor, toList, tw]
  | d + 1, (b, y), (a, x) => by
    simp only [tensor, Matrix.kronecker_apply, toList, tw]
    rw [tensor_apply φ d y x]
    rfl

theorem refresh_vec (φ : FreeGroup α →* FreeGroup α) (c : List α → ℚ) (d : ℕ) (y : WI α d) :
    refresh φ c (toList d y) = (tensor (incMat φ) d *ᵥ fun x => c (toList d x)) y := by
  rw [refresh, length_toList, sum_wordsOf_eq, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [tensor_apply, mul_comm]

/-- The `p`-fold refresh is the ordered tensor of the `p`-th power of the incidence. -/
theorem refresh_iterate_vec (φ : FreeGroup α →* FreeGroup α) (c : List α → ℚ) (d p : ℕ) :
    (fun y => (refresh φ)^[p] c (toList d y)) =
      tensor (incMat φ ^ p) d *ᵥ fun x => c (toList d x) := by
  induction p with
  | zero => simp [tensor_one]
  | succ p ih =>
    funext y
    rw [Function.iterate_succ_apply', refresh_vec, ih, pow_succ', tensor_mul,
      Matrix.mulVec_mulVec]

/-- **No periodic conjugacy class.** Let `φ` be an endomorphism of the free group on three
letters whose abelianized incidence has irreducible characteristic polynomial and determinant
of absolute value greater than one. If `φ^p g` is conjugate to `g` for some `p > 0`, then
`g = 1`. -/
theorem no_periodic_conjugacy (φ : FreeGroup (Fin 3) →* FreeGroup (Fin 3))
    (hM : Irreducible (incMat φ).charpoly) (hdet : 1 < ‖((incMat φ).det : ℂ)‖)
    {p : ℕ} (hp : 0 < p) {g h : FreeGroup (Fin 3)} (hper : φ^[p] g = h * g * h⁻¹) : g = 1 := by
  by_contra hg
  obtain ⟨d, hd, -, hlow, v, hv, hc⟩ := exists_leading_degree hg
  obtain ⟨-, hit⟩ := iterate_leading φ hd hlow p
  have hfix : tensor (incMat φ ^ p) d *ᵥ (fun x => coeff g (toList d x)) =
      fun x => coeff g (toList d x) := by
    rw [← refresh_iterate_vec]
    funext y
    rw [← hit _ (length_toList d y), hper,
      coeff_conj h g (by rw [length_toList]; exact hd) (by rw [length_toList]; exact hlow)]
  have hz := fixed_tensor_zero_nonunit (incMat φ) hM hdet p d hp hd _ hfix
  obtain ⟨x, hx⟩ := exists_toList d v hv
  exact hc (by rw [← hx]; exact congrFun hz x)

end Psc.PeriodicConjugacyDraft
