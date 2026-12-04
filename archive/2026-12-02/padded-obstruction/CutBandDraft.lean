/- Uncompiled candidate for finite cut matrices. No abstract power-series
algebra is required. Band support, product length, corner centrality, and
ordered word readout are explicit. Not a governed proof-bank module. -/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

namespace Psc.CutBandDraft
open Matrix
open scoped BigOperators
variable {R : Type*} [CommRing R]
abbrev Cut (n : ℕ) := Fin (n+1)
abbrev Mat (R : Type*) (n : ℕ) := Matrix (Cut n) (Cut n) R

/-- No entry before the kth superdiagonal. -/
def Band {n : ℕ} (k : ℕ) (A : Mat R n) : Prop :=
  ∀ i j, j.val < i.val + k → A i j = 0

theorem band_mul {n p q : ℕ} {A B : Mat R n}
    (hA : Band p A) (hB : Band q B) : Band (p+q) (A*B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : t.val < i.val+p
  · rw [hA i t ht, zero_mul]
  · rw [hB t j (by omega), mul_zero]

theorem band_one (n : ℕ) : Band 0 (1 : Mat R n) := by
  intro i j h
  have hne : i ≠ j := fun he => by subst j; omega
  simp [Matrix.one_apply, hne]

theorem band_zero_of_cap {n k : ℕ} {A : Mat R n} (hA : Band k A)
    (hk : n < k) : A = 0 := by
  ext i j
  have hj := j.isLt
  exact hA i j (by omega)

theorem band_prod {α : Type*} {n : ℕ} (H : α → Mat R n)
    (hH : ∀ a, Band 1 (H a)) (u : List α) : Band u.length (u.map H).prod := by
  induction u with
  | nil => simpa using (band_one (R := R) n)
  | cons a u ih =>
    simpa [Nat.add_comm] using band_mul (hH a) ih

theorem prod_zero_of_cap {α : Type*} {n : ℕ} (H : α → Mat R n)
    (hH : ∀ a, Band 1 (H a)) (u : List α) (hu : n < u.length) :
    (u.map H).prod = 0 := band_zero_of_cap (band_prod H hH u) hu

/-- A positive degree n leading coefficient occupies precisely the extreme corner. -/
def corner (n : ℕ) (c : R) : Mat R n := fun i j =>
  if i.val=0 ∧ j.val=n then c else 0

theorem band_top_eq_corner {n : ℕ} {A : Mat R n} (h : Band n A) :
    A = corner n (A 0 (Fin.last n)) := by
  ext i j
  unfold corner
  split_ifs with hij
  · have hi : i = 0 := Fin.ext hij.1
    have hj : j = Fin.last n := Fin.ext hij.2
    rw [hi,hj]
  · exact h i j (by have := j.isLt; omega)

theorem corner_mul_strict {n : ℕ} (c : R) {A : Mat R n} (hA : Band 1 A) :
    corner n c * A = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases h : i.val=0 ∧ t.val=n
  · rw [hA t j (by have := j.isLt; omega), mul_zero]
  · simp only [corner, if_neg h, zero_mul]

theorem strict_mul_corner {n : ℕ} (c : R) {A : Mat R n} (hA : Band 1 A) :
    A * corner n c = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases h : t.val=0 ∧ j.val=n
  · rw [hA i t (by omega), zero_mul]
  · simp only [corner, if_neg h, mul_zero]

theorem corner_commutes_unitriangular {n : ℕ} (c : R) {A : Mat R n}
    (hA : Band 1 A) :
    (1 + corner n c) * (1+A) = (1+A) * (1+corner n c) := by
  simp only [add_mul, mul_add, one_mul, mul_one, corner_mul_strict c hA,
    strict_mul_corner c hA, add_zero]
  abel

/-- Stronger support: only the kth superdiagonal may be occupied. -/
def ExactBand {n : ℕ} (k : ℕ) (A : Mat R n) : Prop :=
  ∀ i j, j.val ≠ i.val+k → A i j = 0

theorem exactBand_mul {n p q : ℕ} {A B : Mat R n}
    (hA : ExactBand p A) (hB : ExactBand q B) : ExactBand (p+q) (A*B) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : t.val = i.val+p
  · rw [hB t j (by omega), mul_zero]
  · rw [hA i t ht, zero_mul]

theorem exactBand_one (n : ℕ) : ExactBand 0 (1 : Mat R n) := by
  intro i j h
  have hne : i ≠ j := fun he => by subst j; simp at h
  simp [Matrix.one_apply, hne]

section Word
variable {α : Type*} [DecidableEq α]
/-- Single-letter shift in the target word; the row is the earlier cut. -/
def shift (v : List α) (a : α) : Mat R v.length := fun i j =>
  if j.val=i.val+1 ∧ v[i.val]? = some a then 1 else 0

theorem shift_exact (v : List α) (a : α) : ExactBand 1 (shift (R := R) v a) := by
  intro i j h
  simp [shift,h]

def wordMatrix (v u : List α) : Mat R v.length := (u.map (shift v)).prod

theorem wordMatrix_exact (v u : List α) : ExactBand u.length (wordMatrix (R := R) v u) := by
  induction u with
  | nil => simpa [wordMatrix] using (exactBand_one (R := R) v.length)
  | cons a u ih =>
    simpa [wordMatrix, Nat.add_comm] using exactBand_mul (shift_exact (R := R) v a) ih

/-- Equality with the target substring in literal order, not Parikh equality. -/
def Matches (v : List α) (i : ℕ) : List α → Prop
  | [] => True
  | a::u => v[i]? = some a ∧ Matches v (i+1) u

instance matchesDecidable (v : List α) (i : ℕ) (u : List α) : Decidable (Matches v i u) := by
  induction u generalizing i with
  | nil => exact isTrue trivial
  | cons a u ih =>
    unfold Matches
    letI := ih (i+1)
    infer_instance

/-- Full entry readout for the product of letter shifts. -/
theorem wordMatrix_entry (v u : List α) (i j : Cut v.length) :
    wordMatrix (R := R) v u i j =
      if j.val=i.val+u.length ∧ Matches v i.val u then 1 else 0 := by
  induction u generalizing i j with
  | nil =>
    by_cases h : i=j
    · subst j; simp [wordMatrix,Matches]
    · have h' : j.val ≠ i.val := fun he => h (Fin.ext he.symm)
      simp [wordMatrix,Matches,Matrix.one_apply,h,h']
  | cons a u ih =>
    by_cases hj : j.val=i.val+(a::u).length
    · let t : Cut v.length := ⟨i.val+1, by have := j.isLt; simp at hj; omega⟩
      change (shift (R := R) v a * wordMatrix (R := R) v u) i j = _
      rw [Matrix.mul_apply, Finset.sum_eq_single t]
      · rw [ih t j]
        have ht : j.val=t.val+u.length := by dsimp [t]; simp at hj; omega
        have e : i.val + 1 + u.length = i.val + (u.length + 1) := by omega
        simp only [shift, t, ht, Matches, ite_mul, mul_ite, one_mul, zero_mul, mul_zero, e,
          true_and, List.length_cons]
        split_ifs <;> simp_all
      · intro q _ hq
        have hq' : q.val ≠ i.val+1 := fun he => hq (Fin.ext he)
        simp [shift,hq']
      · simp
    · rw [wordMatrix_exact v (a::u) i j hj, if_neg (fun h => hj h.1)]
end Word
end Psc.CutBandDraft
