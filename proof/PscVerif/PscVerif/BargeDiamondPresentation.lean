/-
# The presentation of a length substitution

Step 4 (`BargeDiamondTheoremR`) linked Theorem R's `cycle` bound to `dim BDH1 ≥ 4` for any
model `D` that *presents* `S`: same images, language the legal seams. This module builds that
presentation, so the hypotheses `hσ` and `hL` are discharged.

* `pairs_mem_legalSeams`: two consecutive letters of an image word `σ c` abut in the level-one
  supertile of `c`, so they form a legal seam;
* `flap_mem_legalSeams`: inflating a legal seam `ba` one level puts the last tile of `σ b`
  against the first tile of `σ a`, so the flap of a legal seam is legal;
* `ofSubst S`: the model with `σ := S.σ` and `L := legalSeams S`;
* `eventualRange_cycle_iff`, `four_le_finrank_BDH1`: step 4 for `ofSubst S`, with only the
  connectivity and nonsingularity hypotheses left.
-/
import PscVerif.BargeDiamondTheoremR

namespace Psc.BDCohomology

open Module Function Psc.GraphCohomology Psc.PeriodicPartnerFixedPointParity
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerFixedPointHull

variable {α : Type*} (S : LengthSubst α)

/-- Each consecutive pair of a placed word abuts: the left tile ends where the right begins. -/
theorem place_pairs : ∀ (w : List α) (x : ℝ), ∀ p ∈ pairs w,
    ∃ y, (p.1, y - S.ℓ p.1) ∈ S.place w x ∧ (p.2, y) ∈ S.place w x
  | [], _, p, hp => by simp [pairs] at hp
  | [_], _, p, hp => by simp [pairs] at hp
  | b :: a :: r, x, p, hp => by
    simp only [pairs, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨x + S.ℓ b, by simp [LengthSubst.place], by simp [LengthSubst.place]⟩
    · obtain ⟨y, h1, h2⟩ := place_pairs (a :: r) (x + S.ℓ b) p hp
      exact ⟨y, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

/-- The first letter of a word is placed at its start. -/
theorem place_head {w : List α} (hw : w ≠ []) (x : ℝ) : (w.head hw, x) ∈ S.place w x := by
  obtain ⟨a, w, rfl⟩ := List.exists_cons_of_ne_nil hw
  simp [LengthSubst.place]

theorem supertile_succ (c : α) (m : ℕ) :
    S.supertile c (m + 1) = S.inflate (S.supertile c m) := by
  simp only [LengthSubst.supertile, iterate_succ_apply']

theorem supertile_one (c : α) : S.supertile c 1 = {q | q ∈ S.place (S.σ c) 0} := by
  ext q
  simp [LengthSubst.supertile, LengthSubst.inflate]

variable [Fintype α]

/-- The interior seams of an image word are legal. -/
theorem pairs_mem_legalSeams (c : α) : ∀ p ∈ pairs (S.σ c), p ∈ legalSeams S := by
  classical
  intro p hp
  obtain ⟨y, h1, h2⟩ := place_pairs S (S.σ c) 0 p hp
  simp only [legalSeams, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨c, 1, y, by rw [supertile_one]; exact h1, by rw [supertile_one]; exact h2⟩

/-- The flap of a legal seam is legal: inflate its witness one level. -/
theorem flap_mem_legalSeams {p : α × α} (hp : p ∈ legalSeams S) :
    (S.lastLetter p.1, S.firstLetter p.2) ∈ legalSeams S := by
  classical
  simp only [legalSeams, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  obtain ⟨c, m, x, hb, ha⟩ := hp
  refine ⟨c, m + 1, S.β * x, ?_, ?_⟩
  · rw [supertile_succ]
    refine ⟨_, hb, ?_⟩
    have h := S.place_last (S.ne_nil p.1) (S.β * (x - S.ℓ p.1))
    rw [S.eigen] at h
    convert h using 2
    · rfl
    · simp only [LengthSubst.lastLetter]; ring
  · rw [supertile_succ]
    exact ⟨_, ha, place_head S (S.ne_nil p.2) _⟩

variable [DecidableEq α]

/-- The Barge–Diamond model presenting `S`: its images and its legal seams. -/
noncomputable def ofSubst : Data α where
  σ := S.σ
  ne := S.ne_nil
  L := legalSeams S
  interior := pairs_mem_legalSeams S
  flap := fun _ hp => flap_mem_legalSeams S hp

@[simp] theorem ofSubst_σ : (ofSubst S).σ = S.σ := rfl

@[simp] theorem ofSubst_L : (ofSubst S).L = legalSeams S := rfl

section Fin3

variable (S : LengthSubst (Fin 3))

/-- **Step 4, presentation discharged.** Under H3's connectivity and nonsingularity hypotheses,
Theorem R's `cycle` bound for `S` holds exactly when its model has dimension at least four. -/
theorem ofSubst_cycle_iff (hc : Connected (bdSrc (ofSubst S)) (bdTgt (ofSubst S)))
    (hM : Injective (incT (ofSubst S)))
    (hER : Connected (erSrc S.lastLetter S.firstLetter (legalSeams S))
      (erTgt S.lastLetter S.firstLetter (legalSeams S))) :
    (periodicLetters S.lastLetter).card + (periodicLetters S.firstLetter).card ≤
        (eventualEdges S.lastLetter S.firstLetter (legalSeams S)).card ↔
      4 ≤ finrank ℚ (BDH1 (ofSubst S)) :=
  eventualRange_cycle_iff (ofSubst S) S rfl rfl hc hM hER

/-- On Theorem R's residue the model of `S` has dimension at least four. -/
theorem ofSubst_four_le_finrank_BDH1 (hc : Connected (bdSrc (ofSubst S)) (bdTgt (ofSubst S)))
    (hM : Injective (incT (ofSubst S)))
    (hER : Connected (erSrc S.lastLetter S.firstLetter (legalSeams S))
      (erTgt S.lastLetter S.firstLetter (legalSeams S)))
    (hR : EventualRange S) : 4 ≤ finrank ℚ (BDH1 (ofSubst S)) :=
  four_le_finrank_BDH1 (ofSubst S) S rfl rfl hc hM hER hR

end Fin3

end Psc.BDCohomology

