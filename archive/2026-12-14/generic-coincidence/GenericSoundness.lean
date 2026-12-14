import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Basic.Real.Basic
import CoreRank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace Psc.GenericCoincidence
open Polynomial

/-- A residue computation is checked by its exact division identity, not a
floating approximation. The implication holds in every degree. -/
theorem residue_eval (f p q r : ℚ[X]) (x : ℝ)
    (hx : f.eval₂ (Rat.castHom ℝ) x = 0) (h : p = q * f + r) :
    p.eval₂ (Rat.castHom ℝ) x = r.eval₂ (Rat.castHom ℝ) x := by
  rw [h, eval₂_add, eval₂_mul, hx, mul_zero, zero_add]

theorem inverse_eval (f a b q : ℚ[X]) (x : ℝ)
    (hx : f.eval₂ (Rat.castHom ℝ) x = 0) (h : a*b = q*f+1) :
    a.eval₂ (Rat.castHom ℝ) x * b.eval₂ (Rat.castHom ℝ) x = 1 := by
  have he := residue_eval f (a*b) q 1 x hx h
  simpa only [eval₂_mul, eval₂_one] using he

/-- Horner evaluation of ascending coefficient lists at a real root. -/
def horner (x : ℝ) : List ℚ → ℝ
  | [] => 0
  | a::p => (a : ℝ) + x * horner x p

/-- Rational Horner interval, using sign-aware endpoint products (the same
four-product envelope as the shared exact interval kernel). -/
def bounds (lo hi : ℚ) : List ℚ → ℚ × ℚ
  | [] => (0,0)
  | a::p =>
    let (l,u) := bounds lo hi p
    (a + min (min (lo*l) (lo*u)) (min (hi*l) (hi*u)),
     a + max (max (lo*l) (lo*u)) (max (hi*l) (hi*u)))

private theorem product_bounds (l u lo hi x y : ℝ)
    (hl : l ≤ y) (hu : y ≤ u) (hx : lo ≤ x) (hy : x ≤ hi) :
    min (min (lo*l) (lo*u)) (min (hi*l) (hi*u)) ≤ x*y ∧
    x*y ≤ max (max (lo*l) (lo*u)) (max (hi*l) (hi*u)) := by
  constructor
  · by_cases h0 : 0 ≤ x
    · have hxy : x*l ≤ x*y := mul_le_mul_of_nonneg_left hl h0
      by_cases h1 : 0 ≤ l
      · exact (min_le_left _ _).trans ((min_le_left _ _).trans ((mul_le_mul_of_nonneg_right hx h1).trans hxy))
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans ((mul_le_mul_of_nonpos_right hy (le_of_not_ge h1)).trans hxy))
    · have hxy : x*u ≤ x*y := mul_le_mul_of_nonpos_left hu (le_of_not_ge h0)
      by_cases h1 : 0 ≤ u
      · exact (min_le_left _ _).trans ((min_le_right _ _).trans ((mul_le_mul_of_nonneg_right hx h1).trans hxy))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((mul_le_mul_of_nonpos_right hy (le_of_not_ge h1)).trans hxy))
  · by_cases h0 : 0 ≤ x
    · have hxy : x*y ≤ x*u := mul_le_mul_of_nonneg_left hu h0
      by_cases h1 : 0 ≤ u
      · exact hxy.trans ((mul_le_mul_of_nonneg_right hy h1).trans ((le_max_right _ _).trans (le_max_right _ _)))
      · exact hxy.trans ((mul_le_mul_of_nonpos_right hx (le_of_not_ge h1)).trans ((le_max_right _ _).trans (le_max_left _ _)))
    · have hxy : x*y ≤ x*l := mul_le_mul_of_nonpos_left hl (le_of_not_ge h0)
      by_cases h1 : 0 ≤ l
      · exact hxy.trans ((mul_le_mul_of_nonneg_right hy h1).trans ((le_max_left _ _).trans (le_max_right _ _)))
      · exact hxy.trans ((mul_le_mul_of_nonpos_right hx (le_of_not_ge h1)).trans ((le_max_left _ _).trans (le_max_left _ _)))

theorem bounds_sound (lo hi : ℚ) (x : ℝ) (hl : (lo:ℝ) ≤ x) (hh : x ≤ (hi:ℝ))
    (p : List ℚ) : ((bounds lo hi p).1 : ℝ) ≤ horner x p ∧
    horner x p ≤ ((bounds lo hi p).2 : ℝ) := by
  induction p with
  | nil => simp [bounds, horner]
  | cons a p ih =>
    have h := product_bounds ((bounds lo hi p).1 : ℝ) ((bounds lo hi p).2 : ℝ)
      (lo:ℝ) (hi:ℝ) x (horner x p) ih.1 ih.2 hl hh
    simp only [bounds, horner]
    push_cast
    exact ⟨add_le_add (le_refl (a:ℝ)) h.1, add_le_add (le_refl (a:ℝ)) h.2⟩

def sign (lo hi : ℚ) (p : List ℚ) : Option Int :=
  if 0 < (bounds lo hi p).1 then some 1
  else if (bounds lo hi p).2 < 0 then some (-1)
  else if (bounds lo hi p).1 = 0 ∧ (bounds lo hi p).2 = 0 then some 0
  else none

theorem sign_sound (lo hi : ℚ) (x : ℝ) (hl : (lo:ℝ) ≤ x) (hh : x ≤ (hi:ℝ))
    (p : List ℚ) (v : Int) (h : sign lo hi p = some v) :
    (v = 1 ∧ 0 < horner x p) ∨ (v = -1 ∧ horner x p < 0) ∨ (v = 0 ∧ horner x p = 0) := by
  have hb := bounds_sound lo hi x hl hh p
  unfold sign at h
  split at h
  · rename_i hp
    simp at h
    subst v
    exact Or.inl ⟨rfl, lt_of_lt_of_le (by exact_mod_cast hp) hb.1⟩
  · split at h
    · rename_i hn
      simp at h
      subst v
      exact Or.inr (Or.inl ⟨rfl, lt_of_le_of_lt hb.2 (by exact_mod_cast hn)⟩)
    · split at h
      · rename_i hz
        simp at h
        subst v
        have h1 := hz.1
        have h2 := hz.2
        rw [h1] at hb
        rw [h2] at hb
        exact Or.inr (Or.inr ⟨rfl, le_antisymm (by simpa using hb.2) (by simpa using hb.1)⟩)
      · simp at h

/-- Literal child offset is independent of alphabet cardinality. The prefix
length terms are actual finite word sums, not label-only witnesses. -/
def lengthOf {α : Type} (ℓ : α → ℝ) (w : List α) : ℝ := (w.map ℓ).sum

theorem length_append {α : Type} (ℓ : α → ℝ) (u v : List α) :
    lengthOf ℓ (u ++ v) = lengthOf ℓ u + lengthOf ℓ v := by simp [lengthOf]

theorem literal_child_offset {α : Type} (ℓ : α → ℝ) (β t b : ℝ) (u v : List α) :
    (β*b + lengthOf ℓ v) - (β*t + lengthOf ℓ u) =
      β*(b-t) + lengthOf ℓ v - lengthOf ℓ u := by ring

/-- Concrete finite row checker: an edge is membership in the actual regenerated
row, and a zero rank requires a verified diagonal exit. -/
def rankOK (n : Nat) (rows : Fin n → List (Fin n)) (goal : Fin n → Bool)
    (rank : Fin n → Nat) : Bool :=
  decide (∀ a : Fin n, (rank a = 0 → goal a = true) ∧
    (rank a ≠ 0 → ∃ b : Fin n, b ∈ rows a ∧ rank b + 1 = rank a))

theorem rankOK_sound (n : Nat) (rows : Fin n → List (Fin n)) (goal : Fin n → Bool)
    (rank : Fin n → Nat) (h : rankOK n rows goal rank = true) (a : Fin n) :
    Psc.GenericRank.Path (fun u v => v ∈ rows u) (fun u => goal u = true) a (rank a) := by
  have hh : ∀ a : Fin n, (rank a = 0 → goal a = true) ∧
    (rank a ≠ 0 → ∃ b : Fin n, b ∈ rows a ∧ rank b + 1 = rank a) := of_decide_eq_true h
  exact Psc.GenericRank.ranked_paths _ _ rank (fun a => (hh a).1) (fun a => (hh a).2) (rank a) a rfl

/-- Cross multiplication is the exact check used by the block certificate. -/
theorem block_bound (β h retained : ℝ) (D : Nat) (num den : ℚ)
    (hb : 0 < β) (hd : 0 < den)
    (hc : (den:ℝ)*retained ≤ (num:ℝ)*(β^D*h)) :
    retained / β^D ≤ ((num/den : ℚ):ℝ)*h := by
  have hd' : (0:ℝ) < den := by exact_mod_cast hd
  have hp : 0 < β^D := pow_pos hb _
  push_cast
  apply (div_le_iff₀ hp).2
  have hcross : retained * (den:ℝ) ≤ (num:ℝ) * (β^D*h) := by simpa only [mul_comm retained] using hc
  calc
    retained ≤ ((num:ℝ) * (β^D*h)) / den := (le_div_iff₀ hd').2 hcross
    _ = (num:ℝ) / den * h * β^D := by field_simp <;> ring

#print axioms residue_eval
#print axioms inverse_eval
#print axioms bounds_sound
#print axioms sign_sound
#print axioms length_append
#print axioms literal_child_offset
#print axioms rankOK_sound
#print axioms block_bound
end Psc.GenericCoincidence
