/-! Independent first integration slice of the padded obstruction.
The full conditional residue composition remains in the continuation packet.
This file extracts the upper-bandwidth endpoints without importing the
uncompiled signed-word and tensor drafts. -/
import CutBandDraft

namespace Psc.PaddedObstructionDraft
open Psc.CutBandDraft
open scoped BigOperators

def step {ι : Type*} {n : ℕ} (H : ι → Mat ℚ n) (a : ι) (i : ℕ) : ℚ :=
  if h : i+1 < n+1 then H a ⟨i,by omega⟩ ⟨i+1,h⟩ else 0

def pathWeight {ι : Type*} {n : ℕ} (H : ι → Mat ℚ n) (i : ℕ) : List ι → ℚ
  | [] => 1
  | a::u => step H a i * pathWeight H (i+1) u

def Upper {n : ℕ} (k : ℕ) (A : Mat ℚ n) : Prop :=
  ∀ i j, i.val+k < j.val → A i j=0

theorem upper_mul {n p q : ℕ} {A B : Mat ℚ n}
    (hA : Upper p A) (hB : Upper q B) : Upper (p+q) (A*B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : i.val+p < t.val
  · rw [hA i t ht, zero_mul]
  · rw [hB t j (by omega), mul_zero]

theorem upper_one (n : ℕ) : Upper 0 (1 : Mat ℚ n) := by
  intro i j h
  have hne : i ≠ j := fun e => by subst j; omega
  simp [Matrix.one_apply,hne]

theorem upper_prod {ι : Type*} {n : ℕ} (F : ι → Mat ℚ n)
    (hF : ∀ a, Upper 1 (F a)) (u : List ι) : Upper u.length (u.map F).prod := by
  induction u with
  | nil => exact upper_one n
  | cons a u ih => simpa [Nat.add_comm] using upper_mul (hF a) ih

theorem upper_tight_mul {n p q : ℕ} {A B : Mat ℚ n}
    (hA : Upper p A) (hB : Upper q B) (i t j : Cut n)
    (hit : t.val=i.val+p) (htj : j.val=t.val+q) : (A*B) i j=A i t*B t j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single t]
  · rfl
  · intro u _ hne
    have hv : u.val ≠ t.val := fun e => hne (Fin.ext e)
    by_cases h : t.val < u.val
    · rw [hA i u (by omega),zero_mul]
    · rw [hB u j (by omega),mul_zero]
  · simp

theorem upper_tight_prod {ι : Type*} {n : ℕ} (F : ι → Mat ℚ n)
    (hF : ∀ a, Upper 1 (F a)) (u : List ι) (i j : Cut n)
    (hij : j.val=i.val+u.length) : ((u.map F).prod) i j=pathWeight F i.val u := by
  induction u generalizing i j with
  | nil =>
    have he : j=i := Fin.ext (by simpa using hij)
    subst j; simp [pathWeight,Matrix.one_apply]
  | cons a u ih =>
    let t : Cut n := ⟨i.val+1,by have := j.isLt; simp at hij; omega⟩
    have htj : j.val=t.val+u.length := by dsimp [t]; simp at hij; omega
    simp only [List.map_cons,List.prod_cons,pathWeight]
    rw [upper_tight_mul (hF a) (upper_prod F hF u) i t j rfl htj, ih t j htj]
    simp [step,t,t.isLt]

end Psc.PaddedObstructionDraft
