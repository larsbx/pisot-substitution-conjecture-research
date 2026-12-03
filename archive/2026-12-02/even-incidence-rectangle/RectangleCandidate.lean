/- Candidate replay only; outside the governed proof bank. The concrete detector,
literal word factorization and geometric rectangle contract are still open in Lean. -/
import PscVerif.PeriodicPartnerEvenTails
import PscVerif.PeriodicPartnerHullTheoremR
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

namespace Psc.MatrixRectangleDraft
section Ring
variable {R : Type*} [Ring R] {α : Type*}

/-- First-order product expansion with a central scalar. -/
theorem prod_first_order (c : R) (hc : ∀ x : R, x * c = c * x)
    (f : α → R) (w : List α) :
    ∃ z : R, (w.map (fun a => 1 + c * f a)).prod =
      1 + c * (w.map f).sum + c * c * z := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons a w ih =>
    obtain ⟨z, hz⟩ := ih
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    generalize (w.map f).sum = t at hz ⊢
    refine ⟨z + f a * t + c * (f a * z), ?_⟩
    rw [hz]
    calc
      _ = 1 + c * f a + c * t + c * c * z +
          c * (f a * c) * t + c * (f a * c * c) * z := by noncomm_ring
      _ = _ := by rw [hc (f a * c), hc (f a)]; noncomm_ring

theorem even_sum_product (k : R) (hk : ∀ x : R, x * k = k * x)
    (f : α → R) (w : List α) (y : R) (hy : (w.map f).sum = 2 * y) :
    ∃ z : R, (w.map (fun a => 1 + (2 * k) * f a)).prod =
      1 + (2 * (2 * k)) * z := by
  have hc : ∀ x : R, x * (2 * k) = (2 * k) * x := by
    intro x
    calc
      _ = 2 * (x * k) := by noncomm_ring
      _ = _ := by rw [hk x]; noncomm_ring
  obtain ⟨z, hz⟩ := prod_first_order (2 * k) hc f w
  refine ⟨y + k * z, ?_⟩
  rw [hz, hy]
  noncomm_ring
end Ring

section Group
variable {G : Type*} [Group G]

def orbit (s : G →* G) : ℕ → G → G
  | 0 => id
  | n+1 => fun g => s (orbit s n g)

theorem orbit_conjugate (s : G →* G) (g l : G)
    (h : s g = l * g * l⁻¹) (n : ℕ) :
    ∃ a : G, orbit s n g = a * g * a⁻¹ := by
  induction n with
  | zero => exact ⟨1, by simp [orbit]⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨s a * l, ?_⟩
    simp only [orbit, ha, map_mul, map_inv, h]
    group

theorem eq_one_of_separating_iterates {ι : Type*} {H : ι → Type*}
    [∀ i, Group (H i)] (ρ : ∀ i, G →* H i) (s : G →* G)
    (hsep : ∀ g : G, (∀ i, ρ i g = 1) → g = 1)
    (hkill : ∀ i g, ∃ n, ρ i (orbit s n g) = 1)
    (g l : G) (h : s g = l * g * l⁻¹) : g = 1 := by
  apply hsep g
  intro i
  obtain ⟨n, hn⟩ := hkill i g
  obtain ⟨a, ha⟩ := orbit_conjugate s g l h n
  rw [ha, map_mul, map_mul, map_inv] at hn
  calc
    ρ i g = (ρ i a)⁻¹ * ((ρ i a) * (ρ i g) * (ρ i a)⁻¹) * (ρ i a) := by group
    _ = 1 := by rw [hn]; group
end Group

theorem rectangle_cut (l r : Fin 2 → ℝ) (p q : Fin 2 → ℝ)
    (h : ∀ i j, l i + p i + q j = r j) :
    ∃ z, (∀ i, l i + p i = z) ∧ (∀ j, r j - q j = z) := by
  refine ⟨l 0 + p 0, ?_, ?_⟩
  · intro i
    have hi := h i 0
    have h0 := h 0 0
    linarith
  · intro j
    have hj := h 0 j
    linarith
end Psc.MatrixRectangleDraft

namespace Psc.PeriodicPartnerHull
open Function Set LengthSubst Psc.PeriodicPartnerDynamics
namespace RectangleGeometryDraft
variable {α : Type*} [Nonempty α] {S : LengthSubst α}

theorem eq_of_left_positive {T U : Set (α × ℝ)}
    (hT : S.inflate T = T) (hU : S.inflate U = U) (hβ : 1 < S.β)
    {z : ℝ} (hz : 0 < z) (h : S.AgreeOn (Iio z) T U) : T = U := by
  have hall : ∀ n : ℕ, S.AgreeOn (Iio (S.β ^ n * z)) T U := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have h' : S.AgreeOn (Iio (S.β ^ (n+1) * z)) (S.inflate T) (S.inflate U) :=
        ih.inflate (fun x hx => by
          change x / S.β < S.β ^ n * z
          apply (div_lt_iff₀ S.β_pos).2
          simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hx)
      simpa only [hT, hU] using h'
  ext p
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (p.2 / z) hβ
  exact hall n p ⟨p.2, ⟨le_rfl, by linarith [S.ℓ_pos p.1]⟩, (div_lt_iff₀ hz).mp hn⟩

theorem eq_of_right_negative {T U : Set (α × ℝ)}
    (hT : S.inflate T = T) (hU : S.inflate U = U) (hβ : 1 < S.β)
    {z : ℝ} (hz : z < 0) (h : S.AgreeOn (Ioi z) T U) : T = U := by
  have hall : ∀ n : ℕ, S.AgreeOn (Ioi (S.β ^ n * z)) T U := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have h' : S.AgreeOn (Ioi (S.β ^ (n+1) * z)) (S.inflate T) (S.inflate U) :=
        ih.inflate (fun x hx => by
          change S.β ^ n * z < x / S.β
          apply (lt_div_iff₀ S.β_pos).2
          simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hx)
      simpa only [hT, hU] using h'
  ext p
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (-p.2 / -z) hβ
  have hn' := (div_lt_iff₀ (neg_pos.mpr hz)).mp hn
  have hp : S.β ^ n * z < p.2 := by linarith
  exact hall n p ⟨p.2, ⟨le_rfl, by linarith [S.ℓ_pos p.1]⟩, hp⟩

theorem separator_zero (T : Fin 2 → Fin 2 → Set (α × ℝ))
    (hf : ∀ i j, S.inflate (T i j) = T i j) (hβ : 1 < S.β)
    {z : ℝ} (hl : S.AgreeOn (Iio z) (T 0 0) (T 0 1))
    (hr : S.AgreeOn (Ioi z) (T 0 0) (T 1 0))
    (hdl : T 0 0 ≠ T 0 1) (hdr : T 0 0 ≠ T 1 0) : z = 0 := by
  rcases lt_trichotomy z 0 with hn | he | hp
  · exact False.elim (hdr (eq_of_right_negative (hf 0 0) (hf 1 0) hβ hn hr))
  · exact he
  · exact False.elim (hdl (eq_of_left_positive (hf 0 0) (hf 0 1) hβ hp hl))
end RectangleGeometryDraft

open Psc.PeriodicPartnerReflection
open Psc.PeriodicPartnerFixedPointHull Psc.PeriodicPartnerFixedPointParity
open Psc.PeriodicPartnerFixedPointClassification
open Psc.PeriodicPartnerSelection
namespace TwinRectangleEndpointDraft
variable {S : LengthSubst (Fin 3)}

def RectangleOrigin (S : LengthSubst (Fin 3)) : Prop :=
  ∀ U : Fin 2 → Fin 2 → S.Hull,
    (∀ i j, U i j ∈ periodicPts (inflateH (S := S))) →
    (∀ i, LeftAsymptotic AgreeLeft (U i 0) (U i 1)) →
    (∀ j, RightAsymptotic AgreeRight (U 0 j) (U 1 j)) →
    U 0 0 ≠ U 0 1 → U 0 0 ≠ U 1 0 → VertexAtOrigin EndsAt (U 0 0)

theorem no_complete_twin_rectangle (hβ : 1 < S.β) (tw : Twin S)
    (hrect : RectangleOrigin S) (a b : Fin 2 → Fin 3)
    (ha : a 0 ≠ a 1) (hb : b 0 ≠ b 1)
    (he : ∀ i j, (b i, a j) ∈ eventualEdges S.lastLetter S.firstLetter (legalSeams S)) : False := by
  classical
  choose T hp hl hr using fun i j => seam_tiling hβ (he i j)
  let U : Fin 2 → Fin 2 → S.Hull := fun i j => tw.ι (T i j)
  have hperiod : ∀ i j, U i j ∈ periodicPts (inflateH (S := S)) := by
    intro i j
    obtain ⟨n, hn, hfix⟩ := hp i j
    refine ⟨n, hn, ?_⟩
    change (inflateH (S := S))^[n] (tw.ι (T i j)) = tw.ι (T i j)
    rw [(tw.commute.iterate_left n) (T i j), hfix]
  have hleft : ∀ i, LeftAsymptotic AgreeLeft (U i 0) (U i 1) := by
    intro i
    exact tw.left_asym ⟨0, left_periodic_ray hβ (hp i 0) (hp i 1) (hl i 0) (hl i 1)⟩
  have hright : ∀ j, RightAsymptotic AgreeRight (U 0 j) (U 1 j) := by
    intro j
    exact tw.right_asym ⟨0, periodic_ray_of_startsAt hβ (hp 0 j) (hp 1 j) (hr 0 j) (hr 1 j)⟩
  have hdl : U 0 0 ≠ U 0 1 := by
    intro h
    have ht : T 0 0 = T 0 1 := tw.involutive.injective h
    apply ha
    exact startsAt_unique (T := T 0 0) (y := 0) (hr 0 0) (ht.symm ▸ hr 0 1)
  have hdr : U 0 0 ≠ U 1 0 := by
    intro h
    have ht : T 0 0 = T 1 0 := tw.involutive.injective h
    apply hb
    have h1 : EndsAt (T 0 0) 0 (b 0) := by simpa [EndsAt] using hl 0 0
    have h2 : EndsAt (T 1 0) 0 (b 1) := by simpa [EndsAt] using hl 1 0
    exact endsAt_unique h1 (ht.symm ▸ h2)
  exact tw.vertex_disjoint (T 0 0) ⟨b 0, by simpa [EndsAt] using hl 0 0⟩
    (hrect U hperiod hleft hright hdl hdr)
end TwinRectangleEndpointDraft
end Psc.PeriodicPartnerHull

#print axioms Psc.MatrixRectangleDraft.prod_first_order
#print axioms Psc.MatrixRectangleDraft.even_sum_product
#print axioms Psc.MatrixRectangleDraft.orbit_conjugate
#print axioms Psc.MatrixRectangleDraft.eq_one_of_separating_iterates
#print axioms Psc.MatrixRectangleDraft.rectangle_cut
#print axioms Psc.PeriodicPartnerHull.RectangleGeometryDraft.eq_of_left_positive
#print axioms Psc.PeriodicPartnerHull.RectangleGeometryDraft.eq_of_right_negative
#print axioms Psc.PeriodicPartnerHull.RectangleGeometryDraft.separator_zero
#print axioms Psc.PeriodicPartnerHull.TwinRectangleEndpointDraft.no_complete_twin_rectangle
