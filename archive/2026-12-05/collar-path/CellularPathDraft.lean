/- Archived candidate. Exact ramp calculus for the tip-collapse path comparison.
   No replacement of the geometric bonding map in its inverse limit. -/
import PscVerif.BargeDiamondRelative
import PscVerif.PeriodicPartnerHull
import Mathlib.Tactic.Linarith

namespace Psc.CellularPathDraft
open Psc.BDCohomology Psc.PeriodicPartnerHull

/-- Normalized affine traversal, constant before and after the active interval. -/
def ramp (lo hi x : ℝ) : ℝ := max 0 (min 1 ((x-lo)/(hi-lo)))

theorem ramp_zero {lo hi x : ℝ} (h : lo < hi) (hx : x ≤ lo) : ramp lo hi x = 0 := by
  have hz : (x-lo)/(hi-lo) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by linarith)
  unfold ramp
  exact max_eq_left ((min_le_right 1 _).trans hz)

theorem ramp_one {lo hi x : ℝ} (h : lo < hi) (hx : hi ≤ x) : ramp lo hi x = 1 := by
  have ho : 1 ≤ (x-lo)/(hi-lo) := (le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith)
  simp [ramp, min_eq_left ho]

/-- Active child-core interval: [start+δ,start+length−δ]. -/
def tileRamp (δ len start x : ℝ) : ℝ := ramp (start+δ) (start+len-δ) x

/-- Active flap interval: [cut−r,cut+r]. -/
def flapRamp (r cut x : ℝ) : ℝ := ramp (cut-r) (cut+r) x

variable {α : Type*} (ℓ : α → ℝ) (r δ : ℝ)
variable (tile : α → ℝ) (flap : α × α → ℝ)

/-- A real primitive of the clipped traversals along the literal placed word.
    One contribution per occurrence, not per distinct letter or seam. -/
def primitive : List α → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | [a], s, x => tile a * tileRamp δ (ℓ a) s x
  | a::b::w, s, x => tile a * tileRamp δ (ℓ a) s x +
      flap (a,b) * flapRamp r (s+ℓ a) x +
      primitive (b::w) (s+ℓ a) x

/-- At the left outer enlarged-collar cut all traversals are unstarted. -/
theorem primitive_zero (hr : 0 < r) (hrδ : r ≤ δ) (hℓ : ∀ a, 2*δ < ℓ a)
    (w : List α) (s x : ℝ) (hx : x ≤ s+δ) :
    primitive ℓ r δ tile flap w s x = 0 := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    have hlen := hℓ a
    have htile : tileRamp δ (ℓ a) s x = 0 := ramp_zero (by linarith) hx
    cases w with
    | nil => simp [primitive, htile]
    | cons b w =>
      have hf : flapRamp r (s+ℓ a) x = 0 := ramp_zero (by linarith) (by linarith)
      have ht := ih (s+ℓ a) (by linarith)
      simp [primitive,htile,hf,ht]

/-- Every occurrence contributes its full weight by the right enlarged-collar cut. -/
theorem primitive_full (hr : 0 < r) (hrδ : r ≤ δ) (hℓ : ∀ a, 2*δ < ℓ a)
    (w : List α) (s x : ℝ) (hx : s+(w.map ℓ).sum-δ ≤ x) :
    primitive ℓ r δ tile flap w s x = (w.map tile).sum + ((pairs w).map flap).sum := by
  have hn : ∀ v : List α, 0 ≤ (v.map ℓ).sum := by
    intro v
    induction v with
    | nil => simp
    | cons a v ih => simp only [List.map_cons,List.sum_cons]; linarith [hℓ a]
  induction w generalizing s with
  | nil => simp [primitive,pairs]
  | cons a w ih =>
    have hlen := hℓ a
    have hx' : s+ℓ a+(w.map ℓ).sum-δ ≤ x := by
      simp only [List.map_cons,List.sum_cons] at hx
      linarith
    have htile : tileRamp δ (ℓ a) s x = 1 := ramp_one (by linarith) (by linarith [hn w])
    cases w with
    | nil => simp [primitive,pairs,htile]
    | cons b w =>
      have hb := hℓ b
      have htail : ℓ b ≤ ((b::w).map ℓ).sum := by simp only [List.map_cons,List.sum_cons]; linarith [hn w]
      have hf : flapRamp r (s+ℓ a) x = 1 := ramp_one (by linarith) (by linarith)
      have ht := ih (s+ℓ a) (by linarith)
      simp only [primitive,htile,hf,mul_one,ht,List.map_cons,List.sum_cons,pairs]
      ring

/-- On a tile edge the actual scaled origin sweeps the complete literal child path. -/
theorem tile_path_sum (hr : 0 < r) (hrδ : r ≤ δ) (hℓ : ∀ a, 2*δ < ℓ a)
    (w : List α) :
    primitive ℓ r δ tile flap w 0 ((w.map ℓ).sum-δ) -
      primitive ℓ r δ tile flap w 0 δ =
        (w.map tile).sum + ((pairs w).map flap).sum := by
  rw [primitive_full ℓ r δ tile flap hr hrδ hℓ w 0 _ (by linarith),
      primitive_zero ℓ r δ tile flap hr hrδ hℓ w 0 δ (by linarith),sub_zero]

/-- On a flap edge only the child seam contributes: its adjacent core tips are constant. -/
theorem flap_path_sum (hr : 0 < r) (hrδ : r ≤ δ) (hℓ : ∀ a, 2*δ < ℓ a) (b a : α) :
    primitive ℓ r δ tile flap [b,a] (-ℓ b) δ -
      primitive ℓ r δ tile flap [b,a] (-ℓ b) (-δ) = flap (b,a) := by
  have hb := hℓ b
  have ha := hℓ a
  have hbl : tileRamp δ (ℓ b) (-ℓ b) (-δ) = 1 := ramp_one (by linarith) (by linarith)
  have hbr : tileRamp δ (ℓ b) (-ℓ b) δ = 1 := ramp_one (by linarith) (by linarith)
  have hfl : flapRamp r (-ℓ b+ℓ b) (-δ) = 0 := ramp_zero (by linarith) (by linarith)
  have hfr : flapRamp r (-ℓ b+ℓ b) δ = 1 := ramp_one (by linarith) (by linarith)
  have hal : tileRamp δ (ℓ a) (-ℓ b+ℓ b) (-δ) = 0 := ramp_zero (by linarith) (by linarith)
  have har : tileRamp δ (ℓ a) (-ℓ b+ℓ b) δ = 0 := ramp_zero (by linarith) (by linarith)
  simp only [primitive,hbl,hbr,hfl,hfr,hal,har,mul_one,mul_zero,add_zero]
  ring

/-- Every edge integral binds to the existing graph cochain formula. Rational cochains
    are read in ℝ, while the geometric coordinates need not be rational. -/
theorem bdMap_tile_path [Fintype α] [DecidableEq α] (D : Data α)
    (c : BDEdge D → ℚ) (hr : 0 < r) (hrδ : r ≤ δ) (hℓ : ∀ a, 2*δ < ℓ a) (a : α) :
    primitive ℓ r δ (fun b => (c (.inl b) : ℝ)) (fun p => (flapVal D c p : ℝ))
      (D.σ a) 0 (((D.σ a).map ℓ).sum-δ) -
    primitive ℓ r δ (fun b => (c (.inl b) : ℝ)) (fun p => (flapVal D c p : ℝ))
      (D.σ a) 0 δ = (bdMap₁ D c (.inl a) : ℝ) := by
  rw [tile_path_sum ℓ r δ _ _ hr hrδ hℓ]
  change ((D.σ a).map fun b => (c (.inl b) : ℝ)).sum +
      ((pairs (D.σ a)).map fun p => (flapVal D c p : ℝ)).sum = _
  have castList {ι : Type*} (f : ι → ℚ) (w : List ι) :
      (w.map fun a => (f a : ℝ)).sum = ((w.map f).sum : ℝ) := by
    induction w with
    | nil => simp
    | cons a w ih => simp [ih]
  rw [castList,castList]
  simp [bdMap₁]

/-- Flap weights include the literal endpoint map, whether the output flap is transient or periodic. -/
theorem bdMap_flap_path [Fintype α] [DecidableEq α] (D : Data α)
    (c : BDEdge D → ℚ) (hr : 0 < r) (hrδ : r ≤ δ) (hℓ : ∀ a, 2*δ < ℓ a)
    (e : ↥D.L) :
    let b := D.last e.1.1
    let a := D.first e.1.2
    primitive ℓ r δ (fun b => (c (.inl b) : ℝ)) (fun p => (flapVal D c p : ℝ))
       [b,a] (-ℓ b) δ -
    primitive ℓ r δ (fun b => (c (.inl b) : ℝ)) (fun p => (flapVal D c p : ℝ))
       [b,a] (-ℓ b) (-δ) = (bdMap₁ D c (.inr e) : ℝ) := by
  dsimp only
  rw [flap_path_sum ℓ r δ _ _ hr hrδ hℓ]
  rfl

end Psc.CellularPathDraft
