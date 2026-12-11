import PscVerif.PeriodicPartnerRealizationFinite

/-! Uniform separation of starts of overlapping tiles in a concrete torus fibre.
This uses the bounded integer lifts, not any coincidence-rank or twin assumption. -/
namespace Psc.C4FibreGap
open Function Matrix Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerRealizationFinite
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable {S : LengthSubst α} (P : PisotData S) (hR : Bijective (inflateH (S := S)))

theorem origin_gap : ∃ δ : ℝ, 0 < δ ∧ ∀ T U : S.Hull,
    torusRealize P hR T = torusRealize P hR U →
    |(origin T).2 - (origin U).2| < δ → (origin T).2 = (origin U).2 := by
  obtain ⟨K, hK⟩ := exists_realVec_bound P hR
  let A : Set (α → ℝ) := {v | v ∈ lattice α ∧ ‖v‖ ≤ 2 * K}
  let D : Set ℝ := (fun v => S.ℓ ⬝ᵥ v) '' A
  have hD : D.Finite := (finite_lattice_ball (α := α) (2 * K)).image _
  have hc : IsClosed (D \ {0}) := (hD.sdiff).isClosed
  have hz : (0 : ℝ) ∈ (D \ {0})ᶜ := by simp
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hc.isOpen_compl 0 hz
  refine ⟨δ, hδ, fun T U h hsmall => ?_⟩
  let v := realVec P hR U - realVec P hR T
  have hv : v ∈ A := ⟨(QuotientAddGroup.eq_iff_sub_mem).mp h.symm,
    (norm_sub_le _ _).trans (by linarith [hK U, hK T])⟩
  have hx : S.ℓ ⬝ᵥ v = (origin T).2 - (origin U).2 := by
    simp only [v, dotProduct_sub, dot_realVec]
    ring
  have hd : (origin T).2 - (origin U).2 ∈ D := ⟨v, hv, hx⟩
  have hball : (origin T).2 - (origin U).2 ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Metric.mem_ball, Real.dist_eq] using hsmall
  by_contra hn
  exact (hb hball) ⟨hd, by simpa using sub_ne_zero.mpr hn⟩

theorem overlapping_start_gap (hβ : 1 < S.β) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (T U : S.Hull) (p q : α × ℝ),
      torusRealize P hR T = torusRealize P hR U →
      p ∈ T.1 → q ∈ U.1 → (S.supp p ∩ S.supp q).Nonempty →
      |p.2 - q.2| < δ → p.2 = q.2 := by
  obtain ⟨δ, hδ, hg⟩ := origin_gap P hR
  refine ⟨δ, hδ, fun T U p q hf hp hq ⟨z, hzP, hzQ⟩ hs => ?_⟩
  have hpt : (p.1, p.2 - z) ∈ (translate z T).1 := by
    change (p.1, p.2 - z + z) ∈ T.1
    simpa using hp
  have hqt : (q.1, q.2 - z) ∈ (translate z U).1 := by
    change (q.1, q.2 - z + z) ∈ U.1
    simpa using hq
  have hzp : 0 ∈ S.supp (p.1, p.2 - z) := by
    change p.2 - z ≤ 0 ∧ 0 < p.2 - z + S.ℓ p.1
    exact ⟨by linarith [hzP.1], by linarith [hzP.2]⟩
  have hzq : 0 ∈ S.supp (q.1, q.2 - z) := by
    change q.2 - z ≤ 0 ∧ 0 < q.2 - z + S.ℓ q.1
    exact ⟨by linarith [hzQ.1], by linarith [hzQ.2]⟩
  have hoP : origin (translate z T) = (p.1, p.2 - z) := tileAt_eq hpt hzp
  have hoQ : origin (translate z U) = (q.1, q.2 - z) := tileAt_eq hqt hzq
  have hf' : torusRealize P hR (translate z T) = torusRealize P hR (translate z U) := by
    rw [torusRealize_translate P hR hβ, torusRealize_translate P hR hβ, hf]
  have he := hg _ _ hf' (by rw [hoP, hoQ]; change |p.2-z-(q.2-z)| < δ; convert hs using 2; ring)
  rw [hoP, hoQ] at he
  change p.2 - z = q.2 - z at he
  linarith

end Psc.C4FibreGap
