/- Archived candidate, not a governed proof-bank module.
    Compile after CutBandDraft and UpperBandDraft from PR #683.
    This file isolates the signed-run matrix detector.  Compression of a
    reduced signed word to runs and the coefficient/tensor correspondence
    are separate obligations. -/
import UpperBandDraft

namespace Psc.SignedRunDetectorDraft
open Psc.CutBandDraft Psc.PaddedObstructionDraft
open Matrix

section Ring
variable {R : Type*} [Ring R]

/-- In a square-zero direction, a repeated positive factor is linear. -/
theorem pow_one_add_sqzero (X : R) (hx : X * X = 0) (n : ℕ) :
    (1 + X) ^ n = 1 + (n : R) * X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      (1 + (n : R) * X) * (1 + X) =
          1 + ((n : R) + 1) * X + (n : R) * (X * X) := by noncomm_ring
      _ = _ := by rw [hx]; simp

/-- Two-sided inverse for a signed letter. -/
theorem sqzero_inverse (X : R) (hx : X * X = 0) :
    (1 + X) * (1 - X) = 1 ∧ (1 - X) * (1 + X) = 1 := by
  constructor
  · calc
      (1 + X) * (1 - X) = 1 - X * X := by noncomm_ring
      _ = 1 := by rw [hx]; simp
  · calc
      (1 - X) * (1 + X) = 1 - X * X := by noncomm_ring
      _ = 1 := by rw [hx]; simp

/-- Negative runs are powers of the actual inverse factor. -/
theorem pow_one_sub_sqzero (X : R) (hx : X * X = 0) (n : ℕ) :
    (1 - X) ^ n = 1 - (n : R) * X := by
  have hneg : (-X) * (-X) = 0 := by simpa using hx
  simpa [sub_eq_add_neg] using pow_one_add_sqzero (-X) hneg n
end Ring

section Runs
variable {α : Type*} [DecidableEq α]

/-- No adjacent target labels agree. Written in literal cut indices. -/
def NoRepeat (v : List α) : Prop :=
  ∀ i a, ¬ (v[i]? = some a ∧ v[i+1]? = some a)

/-- A letter shift in a run-label target has square zero. -/
theorem shift_sqzero (v : List α) (h : NoRepeat v) (a : α) :
    shift (R := ℚ) v a * shift v a = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : t.val = i.val + 1 ∧ v[i.val]? = some a
  · have hn : ¬ (j.val = t.val + 1 ∧ v[t.val]? = some a) := by
      intro hj
      exact h i.val a ⟨ht.2, by simpa [ht.1] using hj.2⟩
    simp only [shift]
    rw [if_pos ht, if_neg hn, mul_zero]
  · simp only [shift]
    rw [if_neg ht, zero_mul]

/-- A run factor with its signed exponent as rational weight. -/
def factor (v : List α) (r : α × ℚ) : Mat ℚ v.length :=
  1 + r.2 • shift v r.1

theorem factor_upper (v : List α) (r : α × ℚ) : Upper 1 (factor v r) := by
  intro i j hij
  have hne : i ≠ j := by intro he; subst j; omega
  have hs : j.val ≠ i.val + 1 := by omega
  simp [factor, Matrix.one_apply, hne, shift, hs]

/-- Exact first superdiagonal weight at a matching literal cut. -/
theorem factor_step (v : List α) (r : α × ℚ) (i : ℕ)
    (hi : i < v.length) (hm : v[i]? = some r.1) :
    step (factor v) r i = r.2 := by
  have hb : i + 1 < v.length + 1 := by omega
  have hne : (⟨i, by omega⟩ : Cut v.length) ≠ ⟨i+1,hb⟩ := by
    intro he
    have hv := congrArg Fin.val he
    simp at hv
  simp [step, hb, factor, Matrix.one_apply, hne, shift, hm]

/-- The path picks the exponent once per run, in the given order. -/
theorem path_matches (v : List α) (rs : List (α × ℚ)) (i : ℕ)
    (hb : i + rs.length ≤ v.length)
    (hm : Matches v i (rs.map Prod.fst)) :
    pathWeight (factor v) i rs = (rs.map Prod.snd).prod := by
  induction rs generalizing i with
  | nil => simp [pathWeight]
  | cons r rs ih =>
    have hi : i < v.length := by simp only [List.length_cons] at hb; omega
    have hb' : i + 1 + rs.length ≤ v.length := by
      simp only [List.length_cons] at hb; omega
    change v[i]? = some r.1 ∧ Matches v (i+1) (rs.map Prod.fst) at hm
    simp only [pathWeight, List.map_cons, List.prod_cons]
    rw [factor_step v r i hi hm.1, ih (i+1) hb' hm.2]

/-- Full corner readout: length and literal match are explicit premises. -/
theorem run_corner (v : List α) (rs : List (α × ℚ))
    (hlen : rs.length = v.length) (hm : Matches v 0 (rs.map Prod.fst)) :
    ((rs.map (factor v)).prod) 0 (Fin.last v.length) =
      (rs.map Prod.snd).prod := by
  rw [upper_tight_prod (factor v) (factor_upper v) rs 0 (Fin.last v.length)
    (by simp [hlen])]
  exact path_matches v rs 0 (by simp [hlen]) hm

/-- A nonempty matched run list with nonzero weights is separated from the
identity.  No assumptions about incidence, tilings or coincidence rank. -/
theorem run_detects (v : List α) (rs : List (α × ℚ))
    (hlen : rs.length = v.length) (hv : 0 < v.length)
    (hm : Matches v 0 (rs.map Prod.fst))
    (hn : ∀ r ∈ rs, r.2 ≠ 0) :
    (rs.map (factor v)).prod ≠ (1 : Mat ℚ v.length) := by
  have hp : (rs.map Prod.snd).prod ≠ 0 := by
    have aux : ∀ xs : List (α × ℚ), (∀ r ∈ xs, r.2 ≠ 0) →
        (xs.map Prod.snd).prod ≠ 0 := by
      intro xs
      induction xs with
      | nil => simp
      | cons r xs ih =>
        intro h
        simp only [List.map_cons, List.prod_cons]
        exact mul_ne_zero (h r (by simp)) (ih (by
          intro t ht
          exact h t (by simp [ht])))
    exact aux rs hn
  intro he
  have hc := run_corner v rs hlen hm
  rw [he] at hc
  have hne : (0 : Cut v.length) ≠ Fin.last v.length := by
    intro e
    have he' := congrArg Fin.val e
    simp at he'
    omega
  have hz : (rs.map Prod.snd).prod = 0 := by
    simpa [Matrix.one_apply, hne] using hc.symm
  exact hp hz
end Runs
end Psc.SignedRunDetectorDraft
