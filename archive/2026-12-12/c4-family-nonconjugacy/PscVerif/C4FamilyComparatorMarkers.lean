import PscVerif.MarkerParentRecognition
import PscVerif.C4FamilyNonconjugacyER

/-! The marked parent words of the three- and five-letter comparator. All
prefix lengths below are bound to their literal zero occurrences. -/
namespace Psc.C4FamilyComparatorMarkers

open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerEvenTails (place_append)
open Psc.MarkerParentRecognition Psc.C4FamilyNonconjugacyER

set_option autoImplicit false

private theorem place_replicate_label {α : Type*} (S : LengthSubst α)
    (z : α) (n : ℕ) {x : ℝ} {q : α × ℝ}
    (hq : q ∈ S.place (List.replicate n z) x) : q.1 = z := by
  induction n generalizing x with
  | zero => simp [LengthSubst.place] at hq
  | succ n ih =>
    simp only [List.replicate_succ, LengthSubst.place, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rfl
    · exact ih hq

private theorem marker_suffix_iff {α : Type*} (S : LengthSubst α)
    {z m a : α} (hm : m ≠ z) (n : ℕ) (x p : ℝ) :
    (m,x) ∈ S.place (List.replicate n z ++ [a]) p ↔
      m=a ∧ x=p+(n:ℝ)*S.ℓ z := by
  have hno : (m,x) ∉ S.place (List.replicate n z) p := fun h =>
    hm (place_replicate_label S z n h)
  rw [LengthSubst.place_append]
  simp [hno, LengthSubst.place, nsmul_eq_mul]

section Three

variable (S : LengthSubst (Fin 3)) (k : ℕ) (hσ : S.σ = betaThree k)

include hσ

private theorem three_one_unique : UniquePlacedMarker S 1 := by
  intro a b x y hx hy
  rw [hσ] at hx hy
  fin_cases a <;> fin_cases b <;>
    simp [betaThree, marker_suffix_iff S (by decide : (1:Fin 3) ≠ 0),
      LengthSubst.place] at hx hy ⊢
  all_goals linarith

private theorem three_two_unique : UniquePlacedMarker S 2 := by
  intro a b x y hx hy
  rw [hσ] at hx hy
  fin_cases a <;> fin_cases b <;>
    simp [betaThree, marker_suffix_iff S (by decide : (2:Fin 3) ≠ 0),
      LengthSubst.place] at hx hy ⊢
  all_goals linarith

/-- All nonterminal parents in the three-letter comparator are marked. -/
theorem three_markers : ∀ a : Fin 3, a ≠ 2 →
    ∃ m x, UniquePlacedMarker S m ∧ (m,x) ∈ S.place (S.σ a) 0 := by
  intro a ha
  fin_cases a
  · refine ⟨1,(k:ℝ)*S.ℓ 0,three_one_unique S k hσ,?_⟩
    rw [hσ]
    simp [betaThree, marker_suffix_iff S (by decide : (1:Fin 3) ≠ 0)]
  · refine ⟨2,S.ℓ 0 + S.ℓ 0,three_two_unique S k hσ,?_⟩
    rw [hσ]
    simp [betaThree, LengthSubst.place]
  · exact (ha rfl).elim

/-- A zero child cannot be treated as a unique marker: its two literal
occurrences in the image of parent 1 have unequal offsets. -/
theorem three_zero_not_unique : ¬ UniquePlacedMarker S 0 := by
  intro h
  have h0 : ((0,0) : Fin 3 × ℝ) ∈ S.place (S.σ 1) 0 := by
    rw [hσ]
    simp [betaThree, LengthSubst.place]
  have h1 : ((0,S.ℓ 0) : Fin 3 × ℝ) ∈ S.place (S.σ 1) 0 := by
    rw [hσ]
    simp [betaThree, LengthSubst.place]
  exact (S.ℓ_pos 0).ne' (h 1 1 0 (S.ℓ 0) h0 h1).2.symm

end Three

section Five

variable (S : LengthSubst (Fin 5)) (hσ : S.σ = betaFive)

include hσ

private theorem five_one_unique : UniquePlacedMarker S 1 := by
  intro a b x y hx hy
  rw [hσ] at hx hy
  fin_cases a <;> fin_cases b <;>
    simp [betaFive,LengthSubst.place] at hx hy ⊢
  all_goals linarith

private theorem five_two_unique : UniquePlacedMarker S 2 := by
  intro a b x y hx hy
  rw [hσ] at hx hy
  fin_cases a <;> fin_cases b <;>
    simp [betaFive,LengthSubst.place] at hx hy ⊢
  all_goals linarith

private theorem five_three_unique : UniquePlacedMarker S 3 := by
  intro a b x y hx hy
  rw [hσ] at hx hy
  fin_cases a <;> fin_cases b <;>
    simp [betaFive,LengthSubst.place] at hx hy ⊢
  all_goals linarith

private theorem five_four_unique : UniquePlacedMarker S 4 := by
  intro a b x y hx hy
  rw [hσ] at hx hy
  fin_cases a <;> fin_cases b <;>
    simp [betaFive,LengthSubst.place] at hx hy ⊢
  all_goals linarith

/-- All nonterminal parents in the exceptional five-letter comparator are
marked. No numerical offset approximation occurs. -/
theorem five_markers : ∀ a : Fin 5, a ≠ 4 →
    ∃ m x, UniquePlacedMarker S m ∧ (m,x) ∈ S.place (S.σ a) 0 := by
  intro a ha
  fin_cases a
  · refine ⟨1,S.ℓ 0+S.ℓ 0,five_one_unique S hσ,?_⟩
    rw [hσ]
    simp [betaFive,LengthSubst.place]
  · refine ⟨2,0,five_two_unique S hσ,?_⟩
    rw [hσ]
    simp [betaFive,LengthSubst.place]
  · refine ⟨3,S.ℓ 0,five_three_unique S hσ,?_⟩
    rw [hσ]
    simp [betaFive,LengthSubst.place]
  · refine ⟨4,0,five_four_unique S hσ,?_⟩
    rw [hσ]
    simp [betaFive,LengthSubst.place]
  · exact (ha rfl).elim

/-- The exceptional comparator likewise has a repeated zero at two exact
distinct offsets in the image of parent 0. -/
theorem five_zero_not_unique : ¬ UniquePlacedMarker S 0 := by
  intro h
  have h0 : ((0,0) : Fin 5 × ℝ) ∈ S.place (S.σ 0) 0 := by
    rw [hσ]
    simp [betaFive, LengthSubst.place]
  have h1 : ((0,S.ℓ 0) : Fin 5 × ℝ) ∈ S.place (S.σ 0) 0 := by
    rw [hσ]
    simp [betaFive, LengthSubst.place]
  exact (S.ℓ_pos 0).ne' (h 0 0 0 (S.ℓ 0) h0 h1).2.symm

end Five

end Psc.C4FamilyComparatorMarkers
