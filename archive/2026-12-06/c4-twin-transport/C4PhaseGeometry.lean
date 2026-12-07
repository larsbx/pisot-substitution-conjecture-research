import C4HullRankWall

namespace Psc.C4PhaseGeometry
open Function Set Filter Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerLocalRealization Psc.C4ClosedFibre
open Psc.C4RankTwoAnchor Psc.C4StableUniqueness Psc.CoincidenceRank

variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

/-- Separation applies to all sufficiently close tile starts, since two
positive-length tiles with close starts necessarily overlap. -/
theorem uniform_vertex_gap (hβ : 1 < S.β) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (T U : LocalHull S) (p q : Fin 3 × ℝ),
      realizeLocal P hR T = realizeLocal P hR U →
      p ∈ T.toHull.1 → q ∈ U.toHull.1 →
      |p.2-q.2| < δ → p.2=q.2 := by
  obtain ⟨d,hd,hgap⟩ := Psc.C4FibreGap.overlapping_start_gap P hR hβ
  refine ⟨min d (minLen S),lt_min hd minLen_pos,fun T U p q hf hp hq hs => ?_⟩
  have hsmall := hs.trans_le (min_le_right d (minLen S))
  have hov : (S.supp p ∩ S.supp q).Nonempty := by
    refine ⟨max p.2 q.2,⟨le_max_left _ _,max_lt ?_ ?_⟩,
      ⟨le_max_right _ _,max_lt ?_ ?_⟩⟩ <;>
      linarith [(abs_lt.mp hsmall).1,(abs_lt.mp hsmall).2,
        minLen_le (S := S) p.1,minLen_le (S := S) q.1,S.ℓ_pos p.1,S.ℓ_pos q.1]
  exact hgap T.toHull U.toHull p q (congrArg (fun z : Solenoid S => z.1 0) hf)
    hp hq hov (hs.trans_le (min_le_left _ _))

/-- The origin lies at least ε away from both cuts of its covering tile. -/
def Buffered (ε : ℝ) (T : LocalHull S) : Prop :=
  (origin T.toHull).2 ≤ -ε ∧ ε ≤ (origin T.toHull).2 + S.ℓ (origin T.toHull).1

theorem vertex_of_not_buffered {ε : ℝ} (hε : 0 < ε) (T : LocalHull S)
    (h : ¬ Buffered ε T) :
    ∃ p ∈ T.toHull.1, |p.2| ≤ ε := by
  have ho := tileAt_spec T.toHull 0
  let p := origin T.toHull
  have hp : p ∈ T.toHull.1 ∧ 0 ∈ S.supp p := ho
  by_cases hs : p.2 ≤ -ε
  · have hn : p.2+S.ℓ p.1 < ε := lt_of_not_ge (fun he => h ⟨hs,he⟩)
    let q := tileAt T.toHull (p.2+S.ℓ p.1)
    have hq : q.2 = p.2+S.ℓ p.1 := tileAt_next hp.1
    refine ⟨q,(tileAt_spec _ _).1,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith [hp.2.2]
  · exact ⟨p,hp.1,abs_le.mpr ⟨(lt_of_not_ge hs).le,hp.2.1.trans hε.le⟩⟩

/-- Two samples separated by 3ε cannot both hit the union of the seam
neighborhoods, given a vertex separation exceeding 5ε. -/
theorem buffered_samples (hβ : 1 < S.β) (h : UniquePartner (StableRel P hR)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ T : LocalHull S,
      (Buffered ε T ∧ Buffered ε (partner h T)) ∨
      (Buffered ε (PeriodicPartnerLocalTopology.translate S (3*ε) T) ∧
        Buffered ε (partner h (PeriodicPartnerLocalTopology.translate S (3*ε) T))) := by
  obtain ⟨δ,hδ,hgap⟩ := uniform_vertex_gap P hR hβ
  let ε := δ/10
  have he : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε,he,fun T => ?_⟩
  let U := partner h T
  have hf : realizeLocal P hR T = realizeLocal P hR U := (partner_spec h T 0).1
  have hcomm := (stable_partner_fields P hR hβ h).2.2.2.2 (3*ε) T
  change (PeriodicPartnerLocalTopology.translate S (3*ε) U) =
    partner h (PeriodicPartnerLocalTopology.translate S (3*ε) T) at hcomm
  rw [← hcomm]
  by_contra! hn
  have choose_vertex (A B : LocalHull S) (hb : Buffered ε A → ¬ Buffered ε B) :
      ∃ p : Fin 3 × ℝ, (p ∈ A.toHull.1 ∨ p ∈ B.toHull.1) ∧ |p.2|≤ε := by
    by_cases ha : Buffered ε A
    · obtain ⟨p,hp,hs⟩ := vertex_of_not_buffered he B (hb ha)
      exact ⟨p,Or.inr hp,hs⟩
    · obtain ⟨p,hp,hs⟩ := vertex_of_not_buffered he A ha
      exact ⟨p,Or.inl hp,hs⟩
  obtain ⟨p,hp,hps⟩ := choose_vertex T U hn.1
  obtain ⟨q,hq,hqs⟩ := choose_vertex
    (PeriodicPartnerLocalTopology.translate S (3*ε) T)
    (PeriodicPartnerLocalTopology.translate S (3*ε) U) hn.2
  let q' := (q.1,q.2+3*ε)
  have hq' : q' ∈ T.toHull.1 ∨ q' ∈ U.toHull.1 := hq
  have hnear : |p.2-q'.2| < δ := by
    dsimp [q',ε] at *
    exact abs_lt.mpr ⟨by linarith [(abs_le.mp hps).1,(abs_le.mp hqs).2],
      by linarith [(abs_le.mp hps).2,(abs_le.mp hqs).1]⟩
  have hneq : p.2 ≠ q'.2 := by
    dsimp [q']
    intro heq
    linarith [(abs_le.mp hps).2,(abs_le.mp hqs).1]
  apply hneq
  rcases hp with hp | hp <;> rcases hq' with hq' | hq'
  · exact hgap T T p q' rfl hp hq' hnear
  · exact hgap T U p q' hf hp hq' hnear
  · exact hgap U T p q' hf.symm hp hq' hnear
  · exact hgap U U p q' rfl hp hq' hnear

/-- A buffered origin tile persists through a small ordinary patch,
with its label unchanged and start displaced by the chart translation. -/
theorem origin_of_buffered_patch {ε : ℝ}
    {T U : LocalHull S} (hU : Buffered ε U)
    {r : ℝ} (hr : |r| < ε) (hA : Agree 1 T.toHull (LengthSubst.translate (-r) U.toHull)) :
    origin T.toHull = ((origin U.toHull).1,(origin U.toHull).2+r) := by
  let p := origin U.toHull
  have hp : p ∈ U.toHull.1 := (tileAt_spec U.toHull 0).1
  have hs : 0 ∈ S.supp (p.1,p.2+r) := by
    change p.2+r ≤ 0 ∧ 0 < p.2+r+S.ℓ p.1
    exact ⟨by linarith [hU.1,(abs_lt.mp hr).2],by linarith [hU.2,(abs_lt.mp hr).1]⟩
  have ht : (p.1,p.2+r) ∈ (LengthSubst.translate (-r) U.toHull).1 := by
    change (p.1,p.2+r+-r) ∈ U.toHull.1
    simpa using hp
  exact tileAt_eq ((hA _ ⟨0,hs,by norm_num⟩).mpr ht) hs

/-- The order of the two origin tiles, comparing labels first. -/
def Before (p q : Fin 3 × ℝ) : Prop :=
  p.1 < q.1 ∨ (p.1=q.1 ∧ p.2<q.2)

theorem before_or_reverse {p q : Fin 3 × ℝ} (hne : p ≠ q) :
    Before p q ∨ Before q p := by
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy p.2 q.2 with h' | h' | h'
    · exact Or.inl (Or.inr ⟨h,h'⟩)
    · exact False.elim (hne (Prod.ext h h'))
    · exact Or.inr (Or.inr ⟨h.symm,h'⟩)
  · exact Or.inr (Or.inl h)

theorem before_asymm {p q : Fin 3 × ℝ} (h : Before p q) : ¬ Before q p := by
  rintro (h' | ⟨h',h''⟩)
  · rcases h with h | ⟨h,_⟩ <;> omega
  · rcases h with h | ⟨_,h⟩
    · omega
    · linarith

end Psc.C4PhaseGeometry
