import PscVerif.C4FamilyComparatorGeometry
import Mathlib.Data.List.Chain

/-!
# No consecutive unmarked parents in the actual comparator hulls

The three-letter comparator never has a legal seam 22. The five-letter
exception never has 33 and therefore never has 44. The argument works on
every literal iterate, by an adjacent-pair invariant, and then on placed
supertile seams and arbitrary legal tilings. This supplies the no-repeat
condition for local recognizability by terminal markers.
-/
set_option autoImplicit false

namespace Psc.C4FamilyComparatorNoRepeat

open Function
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerFixedPointHull (legalSeams mem_legalSeams_of_origin)
open Psc.C4FamilyNonconjugacyER (betaThree betaFive)
open Psc.BDCohomology (pairs pairs_mem_legalSeams)

private abbrev Avoid {α : Type*} (z a b : α) : Prop := a ≠ z ∨ b ≠ z

private theorem chain_flatMap {α : Type*} (S : LengthSubst α)
    {P R : α → α → Prop} {w : List α} (hw : w.IsChain P)
    (hi : ∀ a, (S.σ a).IsChain R)
    (hs : ∀ a b, P a b → ∀ x ∈ (S.σ a).getLast?, ∀ y ∈ (S.σ b).head?, R x y) :
    (w.flatMap S.σ).IsChain R := by
  rw [List.flatMap_def]
  apply (List.isChain_flatten ?_).2
  · constructor
    · intro l hl
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl
      exact hi a
    · exact List.isChain_map_of_isChain S.σ hs hw
  · intro h
    obtain ⟨a, _, ha⟩ := List.mem_map.mp h
    exact S.ne_nil a ha

private theorem no_label_chain {α : Type*} {z : α} {w : List α}
    (h : ∀ a ∈ w, a ≠ z) : w.IsChain (Avoid z) := by
  induction w with
  | nil => exact List.IsChain.nil
  | cons a w ih =>
    apply List.IsChain.cons
    · exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    · intro b _
      exact Or.inl (h a (by simp))

private theorem three_interiors (S : LengthSubst (Fin 3)) (k : ℕ)
    (hσ : S.σ = betaThree k) : ∀ a, (S.σ a).IsChain (Avoid 2) := by
  intro a
  fin_cases a
  · apply no_label_chain
    intro d hd
    simp [hσ, betaThree] at hd
    rcases hd with h | h
    · exact h.2 ▸ (by decide : (0 : Fin 3) ≠ 2)
    · exact h ▸ (by decide : (1 : Fin 3) ≠ 2)
  · rw [hσ]
    change ([0,0,2] : List (Fin 3)).IsChain (Avoid 2)
    simp [List.isChain_cons_cons, Avoid]
  · rw [hσ]
    change ([0,0] : List (Fin 3)).IsChain (Avoid 2)
    simp [Avoid]

private theorem three_seams (S : LengthSubst (Fin 3)) (k : ℕ)
    (hσ : S.σ = betaThree k) :
    ∀ a b, Avoid 2 a b → ∀ x ∈ (S.σ a).getLast?, ∀ y ∈ (S.σ b).head?, Avoid 2 x y := by
  intro a b _ x _ y hy
  right
  fin_cases b
  · cases k with
    | zero =>
      simp [hσ, betaThree] at hy
      subst y
      decide
    | succ k =>
      simp [hσ, betaThree, List.replicate_succ] at hy
      subst y
      decide
  · simp [hσ, betaThree] at hy
    subst y
    decide
  · simp [hσ, betaThree] at hy
    subst y
    decide

private theorem three_all_words (S : LengthSubst (Fin 3)) (k : ℕ)
    (hσ : S.σ = betaThree k) :
    ∀ n c, (S.iterWord n c).IsChain (Avoid 2) := by
  intro n c
  induction n with
  | zero => simp [LengthSubst.iterWord]
  | succ n ih =>
    change ((fun w => w.flatMap S.σ)^[n+1] [c]).IsChain (Avoid 2)
    rw [Function.iterate_succ_apply']
    exact chain_flatMap S ih (three_interiors S k hσ) (three_seams S k hσ)

private theorem five_interiors_three (S : LengthSubst (Fin 5)) (hσ : S.σ = betaFive) :
    ∀ a, (S.σ a).IsChain (Avoid 3) := by
  intro a
  fin_cases a <;> simp [hσ, betaFive, List.isChain_cons_cons, Avoid]

private theorem five_interiors_four (S : LengthSubst (Fin 5)) (hσ : S.σ = betaFive) :
    ∀ a, (S.σ a).IsChain (Avoid 4) := by
  intro a
  fin_cases a <;> simp [hσ, betaFive, List.isChain_cons_cons, Avoid]

private theorem five_seams_three (S : LengthSubst (Fin 5)) (hσ : S.σ = betaFive) :
    ∀ a b, Avoid 3 a b → ∀ x ∈ (S.σ a).getLast?, ∀ y ∈ (S.σ b).head?, Avoid 3 x y := by
  rw [hσ]
  decide

private theorem five_seams_four (S : LengthSubst (Fin 5)) (hσ : S.σ = betaFive) :
    ∀ a b, Avoid 3 a b → ∀ x ∈ (S.σ a).getLast?, ∀ y ∈ (S.σ b).head?, Avoid 4 x y := by
  rw [hσ]
  decide

private theorem five_all_words_three (S : LengthSubst (Fin 5)) (hσ : S.σ = betaFive) :
    ∀ n c, (S.iterWord n c).IsChain (Avoid 3) := by
  intro n c
  induction n with
  | zero => simp [LengthSubst.iterWord]
  | succ n ih =>
    change ((fun w => w.flatMap S.σ)^[n+1] [c]).IsChain (Avoid 3)
    rw [Function.iterate_succ_apply']
    exact chain_flatMap S ih (five_interiors_three S hσ) (five_seams_three S hσ)

private theorem five_all_words_four (S : LengthSubst (Fin 5)) (hσ : S.σ = betaFive) :
    ∀ n c, (S.iterWord n c).IsChain (Avoid 4) := by
  intro n c
  cases n with
  | zero => simp [LengthSubst.iterWord]
  | succ n =>
    change ((fun w => w.flatMap S.σ)^[n+1] [c]).IsChain (Avoid 4)
    rw [Function.iterate_succ_apply']
    exact chain_flatMap S (five_all_words_three S hσ n c)
      (five_interiors_four S hσ) (five_seams_four S hσ)

/-- Adjacent equal labels would force a forbidden adjacent pair in the
placed word: positive lengths prevent any intervening or overlapping tile. -/
private theorem avoid_abutting {α : Type*} (S : LengthSubst α) (z : α)
    (w : List α) (x y : ℝ) (hw : w.IsChain (Avoid z))
    (ha : (z, y-S.ℓ z) ∈ S.place w x) (hb : (z, y) ∈ S.place w x) : False := by
  induction w generalizing x y with
  | nil => simp [LengthSubst.place] at ha
  | cons d w ih =>
    simp only [LengthSubst.place, List.mem_cons] at ha hb
    rcases ha with hae | hat
    · have hdz : z = d := congrArg Prod.fst hae
      subst d
      have hye : y-S.ℓ z = x := congrArg Prod.snd hae
      rcases hb with hbe | hbt
      · have := congrArg Prod.snd hbe
        linarith [S.ℓ_pos z]
      · have hy : x + S.ℓ z = y := by linarith
        rw [hy] at hbt
        cases w with
        | nil => simp [LengthSubst.place] at hbt
        | cons e r =>
          simp only [LengthSubst.place, List.mem_cons] at hbt
          rcases hbt with he | ht
          · have hez : z = e := congrArg Prod.fst he
            subst e
            have hh := (List.isChain_cons_cons.mp hw).1
            exact hh.elim (fun h => h rfl) (fun h => h rfl)
          · have hm := (S.place_mem_bounds ht).1
            linarith [S.ℓ_pos e]
    · rcases hb with hbe | hbt
      · have hy : y = x := congrArg Prod.snd hbe
        have hm := (S.place_mem_bounds hat).1
        linarith [S.ℓ_pos d, S.ℓ_pos z]
      · exact ih (x + S.ℓ d) y hw.tail hat hbt

private theorem no_repeat_seam_of_words {α : Type*} [Fintype α]
    (S : LengthSubst α) (z : α)
    (h : ∀ n c, (S.iterWord n c).IsChain (Avoid z)) : (z,z) ∉ legalSeams S := by
  classical
  intro hmem
  simp only [legalSeams, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  obtain ⟨c, n, y, ha, hb⟩ := hmem
  rw [S.supertile_eq_place] at ha hb
  exact avoid_abutting S z (S.iterWord n c) 0 y (h n c) ha hb

theorem three_forbid_seam (S : LengthSubst (Fin 3)) (k : ℕ) (hσ : S.σ = betaThree k) :
    ((2,2) : Fin 3 × Fin 3) ∉ legalSeams S :=
  no_repeat_seam_of_words S 2 (three_all_words S k hσ)

/-- The exceptional prohibition 33 is the exact input used to exclude 44. -/
theorem five_forbid_middle_seam (S : LengthSubst (Fin 5)) (hσ : S.σ = betaFive) :
    ((3,3) : Fin 5 × Fin 5) ∉ legalSeams S :=
  no_repeat_seam_of_words S 3 (five_all_words_three S hσ)

theorem five_forbid_seam (S : LengthSubst (Fin 5)) (hσ : S.σ = betaFive) :
    ((4,4) : Fin 5 × Fin 5) ∉ legalSeams S :=
  no_repeat_seam_of_words S 4 (five_all_words_four S hσ)

private theorem no_repeat_hull_of_seam {α : Type*} [Fintype α]
    (S : LengthSubst α) (z : α) (h : (z,z) ∉ legalSeams S)
    (T : S.Hull) (x : ℝ) (ha : (z, x-S.ℓ z) ∈ T.1) (hb : (z,x) ∈ T.1) : False := by
  have hL : (z, -S.ℓ z) ∈ (translate x T).1 := by
    change (z, -S.ℓ z + x) ∈ T.1
    simpa [sub_eq_add_neg, add_comm] using ha
  have hR : (z, 0) ∈ (translate x T).1 := by
    change (z, 0+x) ∈ T.1
    simpa using hb
  exact h (mem_legalSeams_of_origin S hL hR)

theorem three_no_repeat (S : LengthSubst (Fin 3)) (k : ℕ) (hσ : S.σ = betaThree k) :
    ∀ (T : S.Hull) (x : ℝ), (2,x-S.ℓ 2) ∈ T.1 → (2,x) ∈ T.1 → False :=
  no_repeat_hull_of_seam S 2 (three_forbid_seam S k hσ)

theorem five_no_repeat (S : LengthSubst (Fin 5)) (hσ : S.σ = betaFive) :
    ∀ (T : S.Hull) (x : ℝ), (4,x-S.ℓ 4) ∈ T.1 → (4,x) ∈ T.1 → False :=
  no_repeat_hull_of_seam S 4 (five_forbid_seam S hσ)

/-- Independent positive controls: the invariant is not a blanket ban on
repeated letters. Both substitutions really have the legal seam 00. -/
theorem three_zero_repeat_legal (S : LengthSubst (Fin 3)) (k : ℕ)
    (hσ : S.σ = betaThree k) : ((0,0) : Fin 3 × Fin 3) ∈ legalSeams S := by
  apply pairs_mem_legalSeams S 1
  simp [hσ, betaThree, pairs]

theorem five_zero_repeat_legal (S : LengthSubst (Fin 5)) (hσ : S.σ = betaFive) :
    ((0,0) : Fin 5 × Fin 5) ∈ legalSeams S := by
  apply pairs_mem_legalSeams S 0
  simp [hσ, betaFive, pairs]

end Psc.C4FamilyComparatorNoRepeat
