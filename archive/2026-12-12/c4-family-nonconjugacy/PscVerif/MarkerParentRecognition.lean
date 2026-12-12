import PscVerif.PeriodicPartnerHullLeft
import PscVerif.PeriodicPartnerEvenTails

/-! Native recognizability via a unique placed child marker. A single unmarked
parent type is allowed if its parent occurrences cannot be adjacent. -/
namespace Psc.MarkerParentRecognition

open Function Set Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerEvenTails (start_after)

set_option autoImplicit false

variable {α : Type*} (S : LengthSubst α)

/-- The marker label has one parent label and one literal offset within that
parent's image. The offset is not an assumed geometric cut. -/
def UniquePlacedMarker (m : α) : Prop :=
  ∀ (a b : α) (x y : ℝ), (m,x) ∈ S.place (S.σ a) 0 →
    (m,y) ∈ S.place (S.σ b) 0 → a = b ∧ x = y

private theorem recenter_child {p q : α × ℝ}
    (hq : q ∈ S.place (S.σ p.1) (S.β * p.2)) :
    (q.1, q.2 - S.β * p.2) ∈ S.place (S.σ p.1) 0 := by
  rw [show S.β * p.2 = 0 + S.β * p.2 by ring,
    S.place_add, List.mem_map] at hq
  obtain ⟨r, hr, he⟩ := hq
  have heq : (q.1, q.2 - S.β * p.2) = r := by
    apply Prod.ext
    · exact (congrArg Prod.fst he).symm
    · have hs := congrArg Prod.snd he
      change r.2 + S.β * p.2 = q.2 at hs
      change q.2 - S.β * p.2 = r.2
      linarith
  rwa [heq]

private theorem shift_marker (p : α × ℝ) {m : α} {x : ℝ}
    (h : (m,x) ∈ S.place (S.σ p.1) 0) :
    (m, S.β * p.2 + x) ∈ S.place (S.σ p.1) (S.β * p.2) := by
  rw [show S.β * p.2 = 0 + S.β * p.2 by ring, S.place_add, List.mem_map]
  exact ⟨(m,x), h, by simp [add_comm]⟩

/-- A common literal placed marker determines both the parent label and start,
regardless of the tiling sets from which the two parent occurrences came. -/
theorem parent_eq_of_unique_marker [Nonempty α] {p p' q : α × ℝ}
    (hu : UniquePlacedMarker S q.1)
    (hq : q ∈ S.place (S.σ p.1) (S.β * p.2))
    (hq' : q ∈ S.place (S.σ p'.1) (S.β * p'.2)) : p = p' := by
  have h := hu p.1 p'.1 _ _ (recenter_child S hq) (recenter_child S hq')
  apply Prod.ext h.1
  have he : S.β * p.2 = S.β * p'.2 := by linarith [h.2]
  exact mul_left_cancel₀ S.β_pos.ne' he

/-- Equality of inflated sets transfers every parent having a genuinely
unique literal child marker. No recognizability or tiling premise is used. -/
theorem marked_parent_transfer [Nonempty α] {T U : Set (α × ℝ)}
    (h : S.inflate T = S.inflate U) {p : α × ℝ} (hp : p ∈ T)
    (hm : ∃ m x, UniquePlacedMarker S m ∧
      (m,x) ∈ S.place (S.σ p.1) 0) : p ∈ U := by
  obtain ⟨m,x,hm,hx⟩ := hm
  let q : α × ℝ := (m, S.β * p.2 + x)
  have hq : q ∈ S.place (S.σ p.1) (S.β * p.2) := shift_marker S p hx
  have hqT : q ∈ S.inflate T := ⟨p,hp,hq⟩
  rw [h] at hqT
  obtain ⟨p', hp', hq'⟩ := hqT
  have he : p = p' := parent_eq_of_unique_marker S hm hq hq'
  simpa only [he] using hp'

/-- The only potentially unmarked letter may occur, but cannot be immediately
preceded by another copy of itself in a legal parent tiling. -/
def NoAdjacentUnmarked (z : α) : Prop :=
  ∀ (T : S.Hull) (x : ℝ), (z,x-S.ℓ z) ∈ T.1 → (z,x) ∉ T.1

variable [Fintype α] [DecidableEq α] [Nonempty α]

private theorem subset_of_markers_and_no_repeat (z : α)
    (hmark : ∀ a, a ≠ z → ∃ m x, UniquePlacedMarker S m ∧ (m,x) ∈ S.place (S.σ a) 0)
    (hno : NoAdjacentUnmarked S z) {T U : S.Hull}
    (h : S.inflate T.1 = S.inflate U.1) : T.1 ⊆ U.1 := by
  rintro ⟨a,x⟩ hp
  by_cases ha : a = z
  · subst a
    obtain ⟨b,hb⟩ := endsAt_of_startsAt_finite (S := S) (T := T) (y := x) (b := z) hp
    by_cases hbz : b = z
    · subst b
      exact (hno T x hb hp).elim
    · have hprevU : (b,x-S.ℓ b) ∈ U.1 :=
        marked_parent_transfer S h hb (hmark b hbz)
      obtain ⟨c,hc⟩ := start_after (L := S) U.2.1 hprevU
      have hc' : (c,x) ∈ U.1 := by
        have he : x - S.ℓ b + S.ℓ b = x := by ring
        simpa only [he] using hc
      by_cases hcz : c = z
      · simpa only [hcz] using hc'
      · have hcT : (c,x) ∈ T.1 := marked_parent_transfer S h.symm hc' (hmark c hcz)
        have he := (T.2.1 x).unique
          ⟨hcT, le_rfl, lt_add_of_pos_right _ (S.ℓ_pos c)⟩
          ⟨hp, le_rfl, lt_add_of_pos_right _ (S.ℓ_pos z)⟩
        exact (hcz (congrArg Prod.fst he)).elim
  · exact marked_parent_transfer S h hp (hmark a ha)

/-- Actual legal inflation is injective when marker parents and the isolated
unmarked parent cover all parent labels. -/
theorem inflateH_injective_of_markers_and_no_repeat (z : α)
    (hmark : ∀ a, a ≠ z → ∃ m x, UniquePlacedMarker S m ∧ (m,x) ∈ S.place (S.σ a) 0)
    (hno : NoAdjacentUnmarked S z) : Injective (inflateH (S := S)) := by
  intro T U h
  have h' := congrArg Subtype.val h
  apply Subtype.ext
  exact subset_antisymm
    (subset_of_markers_and_no_repeat S z hmark hno h')
    (subset_of_markers_and_no_repeat S z hmark hno h'.symm)

end Psc.MarkerParentRecognition
