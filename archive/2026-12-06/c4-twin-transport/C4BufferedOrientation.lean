import C4PhaseGeometry
import Mathlib.Topology.UrysohnsLemma

namespace Psc.C4BufferedOrientation
open Function Set Filter Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerLocalRealization Psc.C4ClosedFibre
open Psc.C4RankTwoAnchor Psc.C4StableUniqueness Psc.CoincidenceRank
open Psc.C4PhaseGeometry

variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

/-- Orientation is robust through independently small ordinary patch shifts:
when labels agree, the strict fibre gap prevents the order reversing. -/
theorem before_of_patch_pair (hβ : 1 < S.β) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ A B T U : LocalHull S,
      realizeLocal P hR T = realizeLocal P hR U →
      Buffered ε T → Buffered ε U →
      T ∈ patch S A τ 1 → U ∈ patch S B τ 1 →
      Before (origin T.toHull) (origin U.toHull) →
      Before (origin A.toHull) (origin B.toHull) := by
  obtain ⟨δ,hδ,hgap⟩ := uniform_vertex_gap P hR hβ
  let τ := min ε (δ/4)
  refine ⟨τ,lt_min hε (by positivity),fun A B T U hf ht hu hT hU hor => ?_⟩
  obtain ⟨r,hr,hA⟩ := hT
  obtain ⟨s,hs,hB⟩ := hU
  have ha := origin_of_buffered_patch (T:=A) ht (hr.trans_le (min_le_left _ _)) (by simpa using hA)
  have hb := origin_of_buffered_patch (T:=B) hu (hs.trans_le (min_le_left _ _)) (by simpa using hB)
  rw [ha,hb]
  rcases hor with hl | ⟨hl,hstart⟩
  · exact Or.inl hl
  · have hsep : δ ≤ |(origin T.toHull).2-(origin U.toHull).2| := by
      by_contra! hn
      exact (ne_of_lt hstart) (hgap T U _ _ hf
        (tileAt_spec T.toHull 0).1 (tileAt_spec U.toHull 0).1 hn)
    rw [abs_of_neg (sub_neg.mpr hstart)] at hsep
    have hr' := abs_lt.mp (hr.trans_le (min_le_right _ _))
    have hs' := abs_lt.mp (hs.trans_le (min_le_right _ _))
    exact Or.inr ⟨hl,by change (origin T.toHull).2+r < (origin U.toHull).2+s; linarith⟩

/-- The two buffered orientation domains on the ordinary hull. -/
def Positive (h : UniquePartner (StableRel P hR)) (ε : ℝ) : Set (LocalHull S) :=
  {T | Buffered ε T ∧ Buffered ε (partner h T) ∧
    Before (origin T.toHull) (origin (partner h T).toHull)}

def Negative (h : UniquePartner (StableRel P hR)) (ε : ℝ) : Set (LocalHull S) :=
  {T | Buffered ε T ∧ Buffered ε (partner h T) ∧
    Before (origin (partner h T).toHull) (origin T.toHull)}

theorem partner_positive_iff_negative (hβ : 1 < S.β)
    (h : UniquePartner (StableRel P hR)) (ε : ℝ) (T : LocalHull S) :
    partner h T ∈ Positive P hR h ε ↔ T ∈ Negative P hR h ε := by
  have he := (stable_partner_fields P hR hβ h).2.1 T
  change (Buffered ε (partner h T) ∧ Buffered ε (partner h (partner h T)) ∧
    Before (origin (partner h T).toHull) (origin (partner h (partner h T)).toHull)) ↔ _
  rw [he]
  change (_ ∧ _ ∧ _) ↔ (Buffered ε T ∧ Buffered ε (partner h T) ∧ _)
  tauto

theorem partner_negative_iff_positive (hβ : 1 < S.β)
    (h : UniquePartner (StableRel P hR)) (ε : ℝ) (T : LocalHull S) :
    partner h T ∈ Negative P hR h ε ↔ T ∈ Positive P hR h ε := by
  rw [← partner_positive_iff_negative P hR hβ h ε (partner h T),
    (stable_partner_fields P hR hβ h).2.1 T]

theorem buffered_in_domain (h : UniquePartner (StableRel P hR)) {ε : ℝ}
    {T : LocalHull S} (hT : Buffered ε T) (hU : Buffered ε (partner h T)) :
    T ∈ Positive P hR h ε ∨ T ∈ Negative P hR h ε := by
  have hn : origin T.toHull ≠ origin (partner h T).toHull := by
    intro he
    exact (partner_spec h T 0).2 _ (tileAt_spec T.toHull 0).1
      (by change origin T.toHull ∈ (partner h T).toHull.1; rw [he]; exact (tileAt_spec (partner h T).toHull 0).1)
  rcases before_or_reverse hn with h | h
  · exact Or.inl ⟨hT,hU,h⟩
  · exact Or.inr ⟨hT,hU,h⟩

/-- Buffered orientation has disjoint closures in the ordinary hull,
even though the unbuffered orientation need not be continuous at a seam. -/
theorem disjoint_closure_domains (hβ : 1 < S.β)
    (h : UniquePartner (StableRel P hR)) {ε : ℝ} (hε : 0 < ε) :
    Disjoint (closure (Positive P hR h ε)) (closure (Negative P hR h ε)) := by
  obtain ⟨τ,hτ,hbefore⟩ := before_of_patch_pair P hR hβ hε
  have hc := (stable_partner_fields P hR hβ h).1
  apply disjoint_left.mpr
  intro T hp hn
  let W := patch S T τ 1 ∩ partner h ⁻¹' patch S (partner h T) τ 1
  have hW : W ∈ 𝓝 T := by
    apply ((isOpen_patch S _ _ _).inter ((isOpen_patch S _ _ _).preimage hc)).mem_nhds
    exact ⟨mem_patch_self _ hτ _,mem_patch_self _ hτ _⟩
  obtain ⟨A,hA,hpos⟩ := mem_closure_iff_nhds.mp hp W hW
  obtain ⟨B,hB,hneg⟩ := mem_closure_iff_nhds.mp hn W hW
  have he := hbefore T (partner h T) A (partner h A) (partner_spec h A 0).1
    hpos.1 hpos.2.1 hA.1 hA.2 hpos.2.2
  have he' := hbefore (partner h T) T (partner h B) B (partner_spec h B 0).1.symm
    hneg.2.1 hneg.1 hB.2 hB.1 hneg.2.2
  exact before_asymm he he'

/-- A continuous odd real observable, nonzero at all buffered pairs.
The value is precisely ±1 on the buffered domains. -/
theorem exists_odd_observable (hβ : 1 < S.β)
    (h : UniquePartner (StableRel P hR)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(LocalHull S,ℝ), (∀ T, f (partner h T) = -f T) ∧
      ∀ T, Buffered ε T → Buffered ε (partner h T) → f T ≠ 0 := by
  let : CompactSpace (LocalHull S) :=
    Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  obtain ⟨g,hg0,hg1,_⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_closure (s := Positive P hR h ε))
    (isClosed_closure (s := Negative P hR h ε))
    (disjoint_closure_domains P hR hβ h hε)
  let f : C(LocalHull S,ℝ) := ⟨fun T => g T-g (partner h T),
    g.continuous.sub (g.continuous.comp (stable_partner_fields P hR hβ h).1)⟩
  refine ⟨f,fun T => ?_,fun T ht hu => ?_⟩
  · change g (partner h T)-g (partner h (partner h T)) = -(g T-g (partner h T))
    rw [(stable_partner_fields P hR hβ h).2.1 T]
    ring
  · change g T-g (partner h T) ≠ 0
    rcases buffered_in_domain P hR h ht hu with hp | hn
    · have h0 : g T = 0 := hg0 (subset_closure hp)
      have h1 : g (partner h T) = 1 :=
        hg1 (subset_closure ((partner_negative_iff_positive P hR hβ h ε T).mpr hp))
      rw [h0,h1]
      norm_num
    · have h1 : g T = 1 := hg1 (subset_closure hn)
      have h0 : g (partner h T) = 0 :=
        hg0 (subset_closure ((partner_positive_iff_negative P hR hβ h ε T).mpr hn))
      rw [h0,h1]
      norm_num

end Psc.C4BufferedOrientation
