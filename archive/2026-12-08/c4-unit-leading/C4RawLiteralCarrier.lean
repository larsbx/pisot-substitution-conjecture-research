/- Exact ordered child occurrence adapter for L0 at arbitrary degree. -/
import C4RawLeadingDefect

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Psc.C4RawLiteralCarrier
open Function Matrix MonoidAlgebra
open Psc.PeriodicPartnerGradedLift Psc.PeriodicPartnerStackWordRigidity
open Psc.C4TruncatedTop Psc.C4TensorSpectrum Psc.C4CollaredSpectrum
open Psc.C4TensorAction Psc.C4StrictLeadingDefect Psc.C4WordLift
open Psc.C4RawLeadingDefect Psc.Binomial Psc.StrictSystem Psc.C4StrictLiteralBinding

theorem lower_of_above {d : ℕ} {u v : List Letter} (h : Above d (raw u - raw v)) :
    ∀ w : List Letter, w.length < d → u.sublists'.count w = v.sublists'.count w := by
  intro w hw
  have hh := h (FreeMonoid.ofList w) (by simpa using hw)
  rw [coeff_sub, Finsupp.sub_apply, raw_coeff, raw_coeff, sub_eq_zero] at hh
  exact_mod_cast hh

variable {C : Type} (left right : C → List Letter)

def Lower (d : ℕ) : Prop :=
  ∀ c w, w.length < d → (left c).sublists'.count w = (right c).sublists'.count w

/-- Common lower degrees survive concatenation of the actual ordered
children. Each occurrence is counted, even if its value repeats. -/
theorem concat_above {d : ℕ} (hlow : Lower left right d) (w : List C) :
    Above d (raw (w.flatMap left) - raw (w.flatMap right)) := by
  induction w with
  | nil => simpa only [List.flatMap_nil, sub_self] using above_zero (α := Letter) d
  | cons a w ih =>
    simp only [List.flatMap_cons, raw_append]
    have h :
        raw (left a) * raw (w.flatMap left) - raw (right a) * raw (w.flatMap right) =
        (raw (left a) - raw (right a)) * raw (w.flatMap left) +
        raw (right a) * (raw (w.flatMap left) - raw (w.flatMap right)) := by noncomm_ring
    rw [h]
    exact (((raw_above_of_lower (hlow a)).mul (above_deg_zero _)).mono (by omega)).add
      (((above_deg_zero (raw (right a))).mul ih).mono (by omega))

theorem q_raw_flatMap (d : ℕ) (g : C → List Letter) (w : List C) :
    q d (raw (w.flatMap g)) = pathProduct (fun c => q d (raw (g c))) w := by
  induction w with
  | nil => exact map_one _
  | cons a w ih =>
    change q d (raw (g a ++ w.flatMap g)) = q d (raw (g a)) * _
    rw [raw_append, map_mul, ih]
    rfl

/-- At a common positive first layer, defects add over the literal list. -/
theorem concat_defect {d : ℕ} (hd : 0 < d) (hlow : Lower left right d) (w : List C) :
    defect d (w.flatMap left) (w.flatMap right) =
      (w.map fun c => defect d (left c) (right c)).sum := by
  let b : C → Trunc d := fun c => q d (raw (right c))
  let a : C → Trunc d := fun c => q d (raw (left c))
  let δ : C → TensorIndex d → ℚ := fun c => defect d (left c) (right c)
  have he : a = fun c => b c + top d (δ c) := by
    funext c
    dsimp only [a,b,δ]
    rw [defect_top (hlow c), map_sub]
    abel
  have hadd := pathProduct_add_correction b δ (top d)
    (fun c x => top_left d (raw (right c)) (raw_constant (right c)) x)
    (fun c x => top_right d (raw (right c)) (raw_constant (right c)) x)
    (top_square_zero d hd) w
  rw [← he] at hadd
  apply top_injective d
  rw [defect_top (lower_of_above (concat_above left right hlow w)), map_sub,
    q_raw_flatMap, q_raw_flatMap]
  change pathProduct a w - pathProduct b w = top d ((w.map δ).sum)
  rw [hadd]
  abel

/-- Finite first separating degree, with no global cutoff. -/
theorem first_degree (hbal : ∀ c a, (left c).count a = (right c).count a)
    (hne : ∃ c, left c ≠ right c) :
    ∃ d : ℕ, 2 ≤ d ∧ Lower left right d ∧
      ∃ c, defect d (left c) (right c) ≠ 0 := by
  classical
  let Visible (d : ℕ) : Prop := ∃ c, ∃ w : List Letter, w.length = d ∧
    (left c).sublists'.count w ≠ (right c).sublists'.count w
  have hex : ∃ d, Visible d := by
    obtain ⟨c,hc⟩ := hne
    by_contra! h
    apply hc
    apply word_separation X (fun a => by simpa [X] using above_zero (α:=Letter) 2)
      (left c) (right c) (max (left c).length (right c).length)
      (le_max_left _ _) (le_max_right _ _)
    intro w _
    have he : (left c).sublists'.count w = (right c).sublists'.count w := by
      by_contra! hh
      exact h w.length ⟨c,w,rfl,hh⟩
    change (raw (left c)).coeff _ = (raw (right c)).coeff _
    rw [raw_coeff, raw_coeff, he]
  let d := Nat.find hex
  obtain ⟨c,w,hw,hwne⟩ := Nat.find_spec hex
  have hd : 2 ≤ d := by
    by_contra! h
    cases w with
    | nil => exact hwne (by simp [count_empty])
    | cons a t =>
      have ht : t = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hw; omega)
      subst t
      exact hwne (by rw [count_one,count_one,hbal])
  refine ⟨d,hd,?_,c,?_⟩
  · intro p v hv
    by_contra! hh
    exact Nat.find_min hex hv ⟨p,v,rfl,hh⟩
  · obtain ⟨i,hi⟩ := indexWord_surj_length w hw
    intro hz
    have he := congrFun hz i
    change (↑((left c).sublists'.count (indexWord d i)) : ℚ) -
      (↑((right c).sublists'.count (indexWord d i)) : ℚ) = 0 at he
    rw [hi,sub_eq_zero] at he
    exact hwne (by exact_mod_cast he)

variable [Fintype C] [DecidableEq C]

noncomputable def rawMap (d : ℕ) : (C → ℚ) →ₗ[ℚ] (TensorIndex d → ℚ) :=
  columnMap (fun c => defect d (left c) (right c))

theorem rawMap_basis (d : ℕ) (c : C) :
    rawMap left right d (Pi.basisFun ℚ C c) = defect d (left c) (right c) :=
  columnMap_basis _ c

theorem rawMap_ne_zero {d : ℕ} (h : ∃ c, defect d (left c) (right c) ≠ 0) :
    rawMap left right d ≠ 0 := by
  obtain ⟨c,hc⟩ := h
  intro he
  apply hc
  rw [← rawMap_basis left right d c, he, LinearMap.zero_apply]

omit [Fintype C] [DecidableEq C] in
/-- L0 on the actual lists, including all occurrences. -/
theorem ordered_columns (σ : Letter → List Letter) (f : C → List C) {d : ℕ}
    (hd : 0 < d) (hlow : Lower left right d)
    (hl : ∀ c,(f c).flatMap left = (left c).flatMap σ)
    (hr : ∀ c,(f c).flatMap right = (right c).flatMap σ) (c : C) :
    ((f c).map fun p => defect d (left p) (right p)).sum =
      (tensorPower (wordMatrix σ) d).toLin' (defect d (left c) (right c)) := by
  rw [← concat_defect left right hd hlow, hl, hr, substitute_defect σ (hlow c)]

theorem rawMap_intertwines (σ : Letter → List Letter) (f : C → List C) {d : ℕ}
    (hd : 0 < d) (hlow : Lower left right d)
    (hl : ∀ c,(f c).flatMap left = (left c).flatMap σ)
    (hr : ∀ c,(f c).flatMap right = (right c).flatMap σ) :
    ∀ x, rawMap left right d (edgeOp ℚ f x) =
      (tensorPower (wordMatrix σ) d).toLin' (rawMap left right d x) :=
  columnMap_intertwines σ f _ (ordered_columns left right σ f hd hlow hl hr)

section Strict
variable {σ : Letter → List Letter} {B : Finset Pair} (h : StrictSystem σ B)

/-- Actual strict carrier first layer. The ordered red list is reused. -/
theorem literal_first :
    ∃ d : ℕ, 2 ≤ d ∧
      Lower (fun p : States B => p.val.1) (fun p => p.val.2) d ∧
      rawMap (fun p : States B => p.val.1) (fun p => p.val.2) d ≠ 0 ∧
      ∀ x, rawMap (fun p : States B => p.val.1) (fun p => p.val.2) d
          (edgeOp ℚ (children h) x) =
        (tensorPower (wordMatrix σ) d).toLin'
          (rawMap (fun p : States B => p.val.1) (fun p => p.val.2) d x) := by
  classical
  obtain ⟨p,hp⟩ := h.nonempty
  obtain ⟨d,hd,hlow,hne⟩ := first_degree (fun p : States B => p.val.1) (fun p => p.val.2)
    (fun p => h.equiv1 p p.property) ⟨⟨p,hp⟩,h.noncoincident p hp⟩
  exact ⟨d,hd,hlow,rawMap_ne_zero _ _ hne,
    rawMap_intertwines _ _ σ (children h) (by omega) hlow (child_top h) (child_bottom h)⟩

end Strict
end Psc.C4RawLiteralCarrier
