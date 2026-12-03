/-
# Connectivity of the Barge–Diamond complex of a length substitution

H3 and step 4 assume that the Barge–Diamond complex is connected (`hc`). For the presentation
`ofSubst S` this follows from a mild primitivity condition: some iterated image `σᵏ(c)`
contains every letter.

* A tile edge joins the start of `a` to its end; a flap `ba ∈ L` joins the end of `b` to the
  start of `a`. So a legal seam `ba` links the starts of `b` and `a` (`seam_linked`).
* Consecutive letters of `σᵏ(c)` abut in `supertile c k`, so they are legal seams
  (`pairs_iterWord_mem_legalSeams`), and all letters of `σᵏ(c)` are linked (`word_linked`).
* If `σᵏ(c)` contains every letter, every vertex is linked to the start of its first letter
  (`ofSubst_connected`).

`ofSubst_cycle_iff'` and `ofSubst_four_le_finrank_BDH1'` restate step 4 with `hc` replaced by
this condition; injectivity of `Mᵀ` and connectivity of the eventual-range graph remain.
-/
import PscVerif.BargeDiamondPresentation
import PscVerif.PeriodicPartnerHullPatches

namespace Psc.BDCohomology

open Module Function Psc.GraphCohomology Psc.PeriodicPartnerFixedPointParity
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerFixedPointHull

variable {α : Type*} [Fintype α] (S : LengthSubst α)

/-- Consecutive letters of an iterated image are legal seams, witnessed in `supertile c k`. -/
theorem pairs_iterWord_mem_legalSeams (k : ℕ) (c : α) :
    ∀ p ∈ pairs (S.iterWord k c), p ∈ legalSeams S := by
  classical
  intro p hp
  obtain ⟨y, h1, h2⟩ := place_pairs S (S.iterWord k c) 0 p hp
  simp only [legalSeams, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨c, k, y, by rw [S.supertile_eq_place]; exact h1, by rw [S.supertile_eq_place]; exact h2⟩

variable [DecidableEq α]

/-- Two vertices of the complex of `D` joined by a path. -/
abbrev Linked (D : Data α) : BDVertex α → BDVertex α → Prop :=
  Relation.EqvGen fun u v => ∃ e, bdSrc D e = u ∧ bdTgt D e = v

theorem tile_linked (D : Data α) (a : α) : Linked D (.inl a) (.inr a) :=
  .rel _ _ ⟨.inl a, rfl, rfl⟩

/-- A seam `ba` of the language links the starts of `b` and `a`. -/
theorem seam_linked (D : Data α) {p : α × α} (hp : p ∈ D.L) :
    Linked D (.inl p.1) (.inl p.2) :=
  (tile_linked D p.1).trans _ _ _ (.rel _ _ ⟨.inr ⟨p, hp⟩, rfl, rfl⟩)

/-- If all consecutive pairs of a word are seams, every letter's start is linked to the
first letter's start. -/
theorem word_linked (D : Data α) : ∀ (w : List α) (hw : w ≠ []), (∀ p ∈ pairs w, p ∈ D.L) →
    ∀ a ∈ w, Linked D (.inl (w.head hw)) (.inl a)
  | [x], _, _, a, ha => by
    rw [List.mem_singleton.mp ha]
    exact .refl _
  | x :: y :: r, _, hL, a, ha => by
    have hxy : Linked D (.inl x) (.inl y) := seam_linked D (hL (x, y) (by simp [pairs]))
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .refl _
    · exact hxy.trans _ _ _ (word_linked D (y :: r) (List.cons_ne_nil _ _)
        (fun p hp => hL p (by simp [pairs, hp])) a ha)

/-- **Connectivity.** If some iterated image contains every letter, the Barge–Diamond complex
of `S` is connected. -/
theorem ofSubst_connected (hfull : ∃ k c, ∀ a, a ∈ S.iterWord k c) :
    Connected (bdSrc (ofSubst S)) (bdTgt (ofSubst S)) := by
  obtain ⟨k, c, hall⟩ := hfull
  have hw := Psc.PeriodicPartnerEvenTails.iterWord_ne_nil (L := S) k c
  have hstart : ∀ a, Linked (ofSubst S) (.inl ((S.iterWord k c).head hw)) (.inl a) :=
    fun a => word_linked (ofSubst S) _ hw (pairs_iterWord_mem_legalSeams S k c) a (hall a)
  have hvert : ∀ v, Linked (ofSubst S) (.inl ((S.iterWord k c).head hw)) v
    | .inl a => hstart a
    | .inr a => (hstart a).trans _ _ _ (tile_linked _ a)
  exact fun v w => (hvert v).symm.trans _ _ _ (hvert w)

section Fin3

variable (S : LengthSubst (Fin 3))

/-- **Step 4, connectivity discharged.** If some iterated image contains every letter, then
under injective `Mᵀ` and a connected eventual-range graph, Theorem R's `cycle` bound for `S`
holds exactly when its model has dimension at least four. -/
theorem ofSubst_cycle_iff' (hfull : ∃ k c, ∀ a, a ∈ S.iterWord k c)
    (hM : Injective (incT (ofSubst S)))
    (hER : Connected (erSrc S.lastLetter S.firstLetter (legalSeams S))
      (erTgt S.lastLetter S.firstLetter (legalSeams S))) :
    (periodicLetters S.lastLetter).card + (periodicLetters S.firstLetter).card ≤
        (eventualEdges S.lastLetter S.firstLetter (legalSeams S)).card ↔
      4 ≤ finrank ℚ (BDH1 (ofSubst S)) :=
  ofSubst_cycle_iff S (ofSubst_connected S hfull) hM hER

/-- On Theorem R's residue the model of `S` has dimension at least four. -/
theorem ofSubst_four_le_finrank_BDH1' (hfull : ∃ k c, ∀ a, a ∈ S.iterWord k c)
    (hM : Injective (incT (ofSubst S)))
    (hER : Connected (erSrc S.lastLetter S.firstLetter (legalSeams S))
      (erTgt S.lastLetter S.firstLetter (legalSeams S)))
    (hR : EventualRange S) : 4 ≤ finrank ℚ (BDH1 (ofSubst S)) :=
  ofSubst_four_le_finrank_BDH1 S (ofSubst_connected S hfull) hM hER hR

end Fin3

end Psc.BDCohomology

