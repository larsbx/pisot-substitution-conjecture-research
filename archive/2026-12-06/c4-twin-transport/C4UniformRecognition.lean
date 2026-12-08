import C4StableUniqueness
import PscVerif.PeriodicPartnerDesubContinuity
import Mathlib.Topology.UniformSpace.HeineCantor

namespace Psc.C4UniformRecognition
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerDesubContinuity
open Psc.PeriodicPartnerHullCompact Psc.PeriodicPartnerOriginContinuity
variable {S : LengthSubst (Fin 3)} (hR : Bijective (inflateH (S := S)))

/-- The compact exact transversal consists of tilings with a tile start at zero. -/
def transversal (S : LengthSubst (Fin 3)) : Set S.Hull :=
  ⋃ a : Fin 3, {T | origin T = (a, 0)}

theorem compact_transversal : IsCompact (transversal S) :=
  isCompact_iUnion fun a => isCompact_origin_fibre (a,0)

/-- A single exact recognition window determines the parent tile at the
origin, including when the origin is not a tile vertex. -/
theorem uniform_desub_origin (hβ : 1 < S.β) :
    ∃ C : ℝ, 0 < C ∧ ∀ T U : S.Hull, Agree C T U →
      origin (desub hR T) = origin (desub hR U) := by
  let L : ℝ := ∑ a : Fin 3, S.ℓ a
  have hL (a : Fin 3) : S.ℓ a ≤ L := Finset.single_le_sum
    (fun b _ => (S.ℓ_pos b).le) (Finset.mem_univ a)
  have hLp : 0 < L := (S.ℓ_pos 0).trans_le (hL 0)
  obtain ⟨m,hm⟩ := exists_nat_gt L
  have huc := (compact_transversal (S := S)).uniformContinuousOn_of_continuous
    (continuous_desub hR).continuousOn
  obtain ⟨δ,hδ,hδspec⟩ := Metric.uniformContinuousOn_iff.mp huc
    ((1/2 : ℝ)^m) (by positivity)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1/2 : ℝ) < 1)
  refine ⟨(n:ℝ)+L+1, by positivity, fun T U h => ?_⟩
  have hO := origin_eq_of_agree_one (agree_mono h (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  let p := origin T
  have hpT : p ∈ T.1 := (tileAt_spec T 0).1
  have hpU : p ∈ U.1 := by
    change origin T ∈ U.1
    rw [hO]
    exact (tileAt_spec U 0).1
  have hz : 0 ∈ S.supp p := (tileAt_spec T 0).2
  have hp0 : p.2 ≤ 0 := hz.1
  have hpL : -L < p.2 := by linarith [hz.2,hL p.1]
  let A := translate p.2 T
  let B := translate p.2 U
  have hta : tileAt T p.2 = p := tileAt_eq hpT ⟨le_rfl, by linarith [S.ℓ_pos p.1]⟩
  have htb : tileAt U p.2 = p := tileAt_eq hpU ⟨le_rfl, by linarith [S.ℓ_pos p.1]⟩
  have ha : A ∈ transversal S := by
    apply mem_iUnion.mpr
    exact ⟨p.1, by dsimp [A]; rw [origin_translate,hta,sub_self]⟩
  have hb : B ∈ transversal S := by
    apply mem_iUnion.mpr
    exact ⟨p.1, by dsimp [B]; rw [origin_translate,htb,sub_self]⟩
  have hAB : Agree (n : ℝ) A B := by
    apply h.shift
    intro z hz
    exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hpar := agree_of_dist_lt (hδspec A ha B hb ((dist_le_of_agree hAB).trans_lt hn))
  have hpar' : Agree (m:ℝ) (translate (p.2/S.β) (desub hR T))
      (translate (p.2/S.β) (desub hR U)) := by
    simpa only [A,B,desub_translate] using hpar
  let q := origin (desub hR T)
  have hq : q ∈ (desub hR T).1 ∧ 0 ∈ S.supp q := tileAt_spec (desub hR T) 0
  have hqt : (q.1,q.2-p.2/S.β) ∈ (translate (p.2/S.β) (desub hR T)).1 := by
    change (q.1,q.2-p.2/S.β+p.2/S.β) ∈ (desub hR T).1
    simpa using hq.1
  have ht : -(p.2/S.β) ∈ Ioo (-(m:ℝ)) (m:ℝ) := by
    constructor
    · have : p.2/S.β ≤ 0 := div_nonpos_of_nonpos_of_nonneg hp0 S.β_pos.le
      linarith
    · have hh : -p.2 < (m:ℝ)*S.β := by nlinarith
      rw [← neg_div]
      exact (div_lt_iff₀ S.β_pos).mpr hh
  have hs : -(p.2/S.β) ∈ S.supp (q.1,q.2-p.2/S.β) := by
    change q.2-p.2/S.β ≤ -(p.2/S.β) ∧ -(p.2/S.β) < q.2-p.2/S.β+S.ℓ q.1
    exact ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have hqu := (hpar' _ ⟨_,hs,ht⟩).mp hqt
  change (q.1,q.2-p.2/S.β+p.2/S.β) ∈ (desub hR U).1 at hqu
  rw [sub_add_cancel] at hqu
  exact (tileAt_eq hqu hq.2).symm

/-- Agreement on a larger child interval gives agreement on its parent
interval, losing only one uniform recognition margin. -/
theorem desub_agree_margin (hβ : 1 < S.β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ) (T U : S.Hull),
      Agree (S.β*r+C) T U → Agree r (desub hR T) (desub hR U) := by
  obtain ⟨C,hC,hrec⟩ := uniform_desub_origin hR hβ
  refine ⟨C,hC,fun r T U h p ⟨z,hzp,hz⟩ => ?_⟩
  have hag : Agree C (translate (S.β*z) T) (translate (S.β*z) U) := by
    apply h.shift
    intro y hy
    constructor <;> nlinarith [hy.1,hy.2,hz.1,hz.2,S.β_pos]
  have ho := hrec _ _ hag
  rw [desub_translate,desub_translate,mul_div_cancel_left₀ _ S.β_pos.ne',
    origin_translate,origin_translate] at ho
  have he : tileAt (desub hR T) z = tileAt (desub hR U) z := by
    have h1 := congrArg (fun p : Fin 3 × ℝ => p.1) ho
    have h2 := congrArg (fun p : Fin 3 × ℝ => p.2) ho
    exact Prod.ext h1 (by dsimp at h2; linarith)
  constructor
  · intro hp
    rw [← tileAt_eq hp hzp,he]
    exact (tileAt_spec _ _).1
  · intro hp
    rw [← tileAt_eq hp hzp,← he]
    exact (tileAt_spec _ _).1

end Psc.C4UniformRecognition
