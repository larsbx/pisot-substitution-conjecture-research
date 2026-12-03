/- Archived H4 candidate: source-bound BD presentation. Kernel replay pending. -/
import PscVerif.BargeDiamondTheoremR

namespace Psc.BDCohomology

open Function Set Psc.PeriodicPartnerHull Psc.PeriodicPartnerFixedPointHull

variable {α : Type*} [Fintype α] [DecidableEq α] (S : LengthSubst α)

/-- Consecutive letters of a placed word meet at a common cut. -/
theorem pairs_place_seam (w : List α) (t : ℝ) (p : α × α)
    (hp : p ∈ pairs w) : ∃ x : ℝ,
      (p.1, x - S.ℓ p.1) ∈ S.place w t ∧ (p.2, x) ∈ S.place w t := by
  induction w generalizing t with
  | nil => simp [pairs] at hp
  | cons a w ih =>
    cases w with
    | nil => simp [pairs] at hp
    | cons b w =>
      simp only [pairs, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨t + S.ℓ a, by simp [LengthSubst.place], by simp [LengthSubst.place]⟩
      · obtain ⟨x, hx, hy⟩ := ih (t + S.ℓ a) hp
        exact ⟨x, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩

/-- The first letter starts at the specified position. -/
theorem bd_place_first (w : List α) (hw : w ≠ []) (t : ℝ) :
    (w.head hw, t) ∈ S.place w t := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a w => simp [LengthSubst.place]

/-- Every interior pair of an image belongs to the geometric legal seam language. -/
theorem interior_mem_legalSeams (a : α) (p : α × α) (hp : p ∈ pairs (S.σ a)) :
    p ∈ legalSeams S := by
  classical
  obtain ⟨x, hx, hy⟩ := pairs_place_seam S (S.σ a) 0 p hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, 1, x, ?_, ?_⟩
  · change (p.1, x - S.ℓ p.1) ∈ S.inflate {(a, 0)}
    exact ⟨(a, 0), by simp, by simpa using hx⟩
  · change (p.2, x) ∈ S.inflate {(a, 0)}
    exact ⟨(a, 0), by simp, by simpa using hy⟩

/-- The geometric seam language is closed under the endpoint map. -/
theorem flap_mem_legalSeams (p : α × α) (hp : p ∈ legalSeams S) :
    (S.lastLetter p.1, firstLetter S p.2) ∈ legalSeams S := by
  classical
  obtain ⟨_, c, n, x, hb, ha⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, n + 1, S.β * x, ?_, ?_⟩
  · change (S.lastLetter p.1, S.β * x - S.ℓ (S.lastLetter p.1)) ∈
      S.inflate^[n + 1] {(c, 0)}
    rw [Function.iterate_succ_apply']
    refine ⟨(p.1, x - S.ℓ p.1), hb, ?_⟩
    have h := S.place_last (S.ne_nil p.1) (S.β * (x - S.ℓ p.1))
    rw [S.eigen] at h
    have he : S.β * (x - S.ℓ p.1) + S.β * S.ℓ p.1 - S.ℓ (S.lastLetter p.1) =
        S.β * x - S.ℓ (S.lastLetter p.1) := by ring
    change (S.lastLetter p.1, S.β * (x - S.ℓ p.1) + S.β * S.ℓ p.1 -
      S.ℓ (S.lastLetter p.1)) ∈ S.place (S.σ p.1) (S.β * (x - S.ℓ p.1)) at h
    rwa [he] at h
  · change (firstLetter S p.2, S.β * x) ∈ S.inflate^[n + 1] {(c, 0)}
    rw [Function.iterate_succ_apply']
    exact ⟨(p.2, x), ha, bd_place_first S (S.σ p.2) (S.ne_nil p.2) (S.β * x)⟩

/-- No arbitrary language is supplied by the caller. -/
noncomputable def hullData : Data α where
  σ := S.σ
  ne := S.ne_nil
  L := legalSeams S
  interior := interior_mem_legalSeams S
  flap := flap_mem_legalSeams S

@[simp] theorem hullData_sigma : (hullData S).σ = S.σ := rfl
@[simp] theorem hullData_language : (hullData S).L = legalSeams S := rfl
@[simp] theorem hullData_last : (hullData S).last = S.lastLetter := rfl
@[simp] theorem hullData_first : (hullData S).first = firstLetter S := rfl

end Psc.BDCohomology

#print axioms Psc.BDCohomology.pairs_place_seam
#print axioms Psc.BDCohomology.bd_place_first
#print axioms Psc.BDCohomology.interior_mem_legalSeams
#print axioms Psc.BDCohomology.flap_mem_legalSeams
#print axioms Psc.BDCohomology.hullData
#print axioms Psc.BDCohomology.hullData_sigma
#print axioms Psc.BDCohomology.hullData_language
#print axioms Psc.BDCohomology.hullData_last
#print axioms Psc.BDCohomology.hullData_first
