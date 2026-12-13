import PscVerif.C4ParameterFamilyGreedy
import PscVerif.C4FamilyNonconjugacyER
import PscVerif.PeriodicPartnerHullPatches

/-!
# Positive length realizations and placed primitivity for the greedy comparators

The canonical β-substitution words used in the finite Barge--Diamond
calculation are derived from the finite greedy digits. At the literal
expanding root we construct genuine positive `LengthSubst` objects, with
their exact ordered images, length eigenvectors, and common placed
primitivity levels. This module does not assert recognizability.
-/
set_option autoImplicit false

namespace Psc.C4FamilyComparatorGeometry

open Function
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.ParameterFamilyGreedy Psc.C4FamilyNonconjugacyER
open Psc.ParameterFamilyRows (substitution)
open Psc.ParameterFamilyWords (ones)

/-- The three-letter comparator is the simple-Parry construction from the
actual digits at every k ≥ 2. -/
theorem three_words (k : ℕ) :
    simpleParrySubstitution [k, 2, 2] = betaThree k := by
  exact simpleParryThree k

/-- At k=1, the actual greedy digits produce a five-letter comparator. -/
theorem five_words : simpleParrySubstitution [2, 0, 1, 0, 2] = betaFive := by
  exact simpleParryFive

/-- Source-bound literal length geometry (the same lengths and words as in
`ParameterFamilyTiling.geometry`, with its expanding root as a parameter). -/
noncomputable def literalGeometry (k : ℕ) (_hk : 1 ≤ k) (b : ℝ) (hb2 : 2 < b)
    (hp : b ^ 3 - (k : ℝ) * b ^ 2 - 2 * b - 2 = 0) : LengthSubst (Fin 3) where
  σ := substitution k
  ne_nil a := by fin_cases a <;> simp [substitution]
  ℓ := ![b, b^2, b+2]
  ℓ_pos a := by fin_cases a <;> simp <;> positivity
  β := b
  eigen a := by
    fin_cases a <;> simp [substitution, ones, nsmul_eq_mul] <;> nlinarith

/-- The three-letter greedy comparator as a genuine positive length substitution. -/
noncomputable def threeGeometry (k : ℕ) (hk : 2 ≤ k) (b : ℝ) (hb2 : 2 < b)
    (hp : b ^ 3 - (k : ℝ) * b ^ 2 - 2 * b - 2 = 0) : LengthSubst (Fin 3) where
  σ := betaThree k
  ne_nil a := by fin_cases a <;> simp [betaThree]
  ℓ := ![1, b-k, 2/b]
  ℓ_pos a := by
    obtain ⟨hbk, _, _⟩ := bounds_ge_two k hk hb2 hp
    have hb0 : 0 < b := by linarith
    fin_cases a <;> simp <;> first | positivity | linarith
  β := b
  eigen a := by
    obtain ⟨_, _, heq⟩ := bounds_ge_two k hk hb2 hp
    have hlast : b * (2/b) = 2 := by field_simp
    fin_cases a <;> simp [betaThree, nsmul_eq_mul] <;> linarith

/-- The exceptional five-letter greedy comparator and its positive lengths. -/
noncomputable def fiveGeometry (b : ℝ) (hb2 : 2 < b)
    (hp : b ^ 3 - b ^ 2 - 2 * b - 2 = 0) : LengthSubst (Fin 5) where
  σ := betaFive
  ne_nil a := by fin_cases a <;> simp [betaFive]
  ℓ := ![1, b-2, b^2-2*b, -b^2+2*b+1, 2/b]
  ℓ_pos a := by
    obtain ⟨hlo, hhi⟩ := bounds_one hb2 hp
    have hb0 : 0 < b := by linarith
    have hr2 : 0 < b^2-2*b := by nlinarith [mul_pos hb0 (sub_pos.mpr hb2)]
    have hr2lt : b^2-2*b < 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hhi.le) (show 0 ≤ b-2 by linarith)]
    have hr3 : 0 < -b^2+2*b+1 := by linarith
    fin_cases a <;> simp <;> first | positivity | linarith
  β := b
  eigen a := by
    have hb0 : 0 < b := by linarith
    have hr4 : b^2-b-2 = 2/b := by
      apply (eq_div_iff (ne_of_gt hb0)).2
      nlinarith only [hp]
    have hlast : b * (2/b) = 2 := by field_simp
    fin_cases a <;> simp [betaFive] <;> nlinarith only [hp, hr4, hlast]

@[simp] theorem literal_image (k : ℕ) (hk : 1 ≤ k) (b : ℝ) (hb2 : 2 < b)
    (hp : b ^ 3 - (k : ℝ) * b ^ 2 - 2 * b - 2 = 0) :
    (literalGeometry k hk b hb2 hp).σ = substitution k := rfl

@[simp] theorem three_image (k : ℕ) (hk : 2 ≤ k) (b : ℝ) (hb2 : 2 < b)
    (hp : b ^ 3 - (k : ℝ) * b ^ 2 - 2 * b - 2 = 0) :
    (threeGeometry k hk b hb2 hp).σ = betaThree k := rfl

@[simp] theorem five_image (b : ℝ) (hb2 : 2 < b) (hp : b ^ 3 - b ^ 2 - 2 * b - 2 = 0) :
    (fiveGeometry b hb2 hp).σ = betaFive := rfl

/-- Greedy digits and geometry are tied to the same expanding root. -/
theorem three_greedy_geometry (k : ℕ) (hk : 2 ≤ k) (b : ℝ) (hb2 : 2 < b)
    (hp : b ^ 3 - (k : ℝ) * b ^ 2 - 2 * b - 2 = 0) :
    GreedyFinite b [k,2,2] ∧
    (threeGeometry k hk b hb2 hp).σ = simpleParrySubstitution [k,2,2] ∧
    1 < (threeGeometry k hk b hb2 hp).β := by
  exact ⟨greedy_ge_two k hk hb2 hp, (three_words k).symm, by change 1 < b; linarith⟩

theorem five_greedy_geometry (b : ℝ) (hb2 : 2 < b) (hp : b ^ 3 - b ^ 2 - 2 * b - 2 = 0) :
    GreedyFinite b [2,0,1,0,2] ∧
    (fiveGeometry b hb2 hp).σ = simpleParrySubstitution [2,0,1,0,2] ∧
    1 < (fiveGeometry b hb2 hp).β := by
  exact ⟨greedy_one hb2 hp, five_words.symm, by change 1 < b; linarith⟩

/-! ## Common placed primitivity levels -/

private theorem word_occurrence_placed {α : Type*} (S : LengthSubst α)
    {n : ℕ} {a c : α} (h : a ∈ S.iterWord n c) :
    ∃ t, (a,t) ∈ S.supertile c n := by
  have hlabels (w : List α) (x : ℝ) : (S.place w x).map Prod.fst = w := by
    induction w generalizing x with
    | nil => rfl
    | cons b w ih => simp [LengthSubst.place, ih]
  rw [← hlabels (S.iterWord n c) 0] at h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact ⟨p.2, by rwa [S.supertile_eq_place]⟩

private theorem one_word {α : Type*} (S : LengthSubst α) (c : α) :
    S.iterWord 1 c = S.σ c := by simp [LengthSubst.iterWord]

private theorem word_step {α : Type*} (S : LengthSubst α) {n : ℕ} {a d c : α}
    (h1 : d ∈ S.iterWord n c) (h2 : a ∈ S.σ d) : a ∈ S.iterWord (n+1) c := by
  unfold LengthSubst.iterWord
  rw [Function.iterate_succ_apply', List.mem_flatMap]
  exact ⟨d, h1, h2⟩

/-- Literal word primitivity, for any realization of the same ordered images. -/
theorem literal_primitive_of_words (S : LengthSubst (Fin 3)) (k : ℕ) (hk : 1 ≤ k)
    (hσ : S.σ = substitution k) :
    ∀ a c, ∃ t, (a,t) ∈ S.supertile c 2 := by
  have h1 : (1 : Fin 3) ∈ ones k := by simp [ones, show k ≠ 0 by omega]
  have hall : ∀ d : Fin 3, d ∈ S.σ 1 := by
    intro d
    fin_cases d <;> simp [hσ, substitution, h1]
  intro a c
  apply word_occurrence_placed
  apply word_step S (d := 1)
  · rw [one_word]
    fin_cases c <;> simp [hσ, substitution, h1]
  · exact hall a

/-- The three-letter comparator reaches every letter from every letter at level 3. -/
theorem three_primitive_of_words (S : LengthSubst (Fin 3)) (k : ℕ) (hk : 1 ≤ k)
    (hσ : S.σ = betaThree k) :
    ∀ a c, ∃ t, (a,t) ∈ S.supertile c 3 := by
  have hzero : ∀ c, (0 : Fin 3) ∈ S.σ c := by
    intro c
    fin_cases c <;> simp [hσ, betaThree, show k ≠ 0 by omega]
  have h01 : (1 : Fin 3) ∈ S.σ 0 := by simp [hσ, betaThree]
  have h12 : (2 : Fin 3) ∈ S.σ 1 := by simp [hσ, betaThree]
  intro a c
  have h01c : (0 : Fin 3) ∈ S.iterWord 1 c := by rw [one_word]; exact hzero c
  have h02c : (0 : Fin 3) ∈ S.iterWord 2 c := word_step S h01c (hzero 0)
  have h12c : (1 : Fin 3) ∈ S.iterWord 2 c := word_step S h01c h01
  apply word_occurrence_placed
  fin_cases a
  · exact word_step S h02c (hzero 0)
  · exact word_step S h02c h01
  · exact word_step S h12c h12

/- Exhaustive kernel computation over the fixed exceptional alphabet and
complete sixth substituted words. -/
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem five_word_primitive :
    ∀ a c : Fin 5, a ∈ (fun w => w.flatMap betaFive)^[6] [c] := by decide

theorem five_primitive_of_words (S : LengthSubst (Fin 5)) (hσ : S.σ = betaFive) :
    ∀ a c, ∃ t, (a,t) ∈ S.supertile c 6 := by
  intro a c
  apply word_occurrence_placed
  simpa [LengthSubst.iterWord, hσ] using five_word_primitive a c

theorem literal_placed_primitive (k : ℕ) (hk : 1 ≤ k) (b : ℝ) (hb2 : 2 < b)
    (hp : b ^ 3 - (k : ℝ) * b ^ 2 - 2 * b - 2 = 0) :
    ∀ a c, ∃ t, (a,t) ∈ (literalGeometry k hk b hb2 hp).supertile c 2 :=
  literal_primitive_of_words _ k hk rfl

theorem three_placed_primitive (k : ℕ) (hk : 2 ≤ k) (b : ℝ) (hb2 : 2 < b)
    (hp : b ^ 3 - (k : ℝ) * b ^ 2 - 2 * b - 2 = 0) :
    ∀ a c, ∃ t, (a,t) ∈ (threeGeometry k hk b hb2 hp).supertile c 3 :=
  three_primitive_of_words _ k (by omega) rfl

theorem five_placed_primitive (b : ℝ) (hb2 : 2 < b)
    (hp : b ^ 3 - b ^ 2 - 2 * b - 2 = 0) :
    ∀ a c, ∃ t, (a,t) ∈ (fiveGeometry b hb2 hp).supertile c 6 :=
  five_primitive_of_words _ rfl

end Psc.C4FamilyComparatorGeometry
