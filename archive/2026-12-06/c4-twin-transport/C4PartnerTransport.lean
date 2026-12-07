import C4ClosedFibre
import PscVerif.PeriodicPartnerHullPatches

namespace Psc.C4PartnerTransport
open Function Set Filter Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalRealization
open Psc.CoincidenceRank Psc.C4ClosedFibre
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

/-- Ordinary minimality from the literal primitive-supertile condition. -/
theorem dense_translate (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a, t) ∈ S.supertile c e) (T : LocalHull S) :
    DenseRange (fun t : ℝ => PeriodicPartnerLocalTopology.translate S t T) := by
  have hExact : DenseRange (fun t : ℝ => LengthSubst.translate t T.toHull) := by
    intro U
    rw [mem_closure_iff_nhds]
    intro W hW
    obtain ⟨n, hn⟩ := (S.mem_nhds_iff_exists_agreement_subset U W).mp hW
    obtain ⟨t, ht⟩ := S.window_occurs hβ.le hprim T.toHull U n
    exact ⟨_, hn ht, mem_range_self t⟩
  have hOnto : Surjective (ofExact S) := fun U => ⟨U.toHull, by cases U; rfl⟩
  exact hOnto.denseRange.comp hExact (continuous_ofExact S)

/-- One disjoint fibre pair gives a disjoint fibre partner everywhere, using
compactness and minimality. The existence of the first pair is still required. -/
theorem exists_partner_of_anchor (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a, t) ∈ S.supertile c e)
    {A B : LocalHull S} (hAB : Rel P hR A B) (T : LocalHull S) :
    ∃ U, Rel P hR T U := by
  let : CompactSpace (LocalHull S) :=
    Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  let R : Set (LocalHull S × LocalHull S) := {z | Rel P hR z.1 z.2}
  have hc : IsClosed (Prod.fst '' R) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_rel P hR hβ)
  have hT : T ∈ Prod.fst '' R := by
    apply hc.closure_subset_iff.mpr ?_ (dense_translate hβ hprim A T)
    rintro _ ⟨t, rfl⟩
    exact ⟨(PeriodicPartnerLocalTopology.translate S t A, PeriodicPartnerLocalTopology.translate S t B), rel_translate P hR hβ t hAB, rfl⟩
  obtain ⟨z, hz, he⟩ := hT
  change Rel P hR z.1 z.2 at hz
  exact ⟨z.2, by rw [← he]; exact hz⟩

theorem rel_symm {T U : LocalHull S} (h : Rel P hR T U) : Rel P hR U T :=
  ⟨h.1.symm, fun p hu ht => h.2 p ht hu⟩

/-- In rank two a third member cannot make a triangle of disjoint pairs. -/
theorem no_disjoint_triangle (hβ : 1 < S.β)
    (hrank : @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 2)
    {T U V : LocalHull S} (hTU : Rel P hR T U) (hTV : Rel P hR T V) :
    ¬ Rel P hR U V := by
  intro hUV
  let := hullUniformity S
  obtain h | h := proximal_of_rank_two hrank hTU.1 hTV.1 (nonproximal P hR hβ hTU)
  · exact nonproximal P hR hβ (rel_symm P hR hTV) h
  · exact nonproximal P hR hβ (rel_symm P hR hUV) h

/-- Once uniqueness is obtained, the closed relation gives continuity of the
actual partner, by compact projection, not by an assumed continuous twin. -/
theorem continuous_partner (hβ : 1 < S.β) (h : UniquePartner (Rel P hR)) :
    Continuous (partner h) := by
  let : CompactSpace (LocalHull S) :=
    Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  rw [continuous_iff_isClosed]
  intro K hK
  let R : Set (LocalHull S × LocalHull S) := {z | Rel P hR z.1 z.2}
  have hc : IsClosed (Prod.fst '' (R ∩ Prod.snd ⁻¹' K)) :=
    isClosedMap_fst_of_compactSpace _ ((isClosed_rel P hR hβ).inter
      (hK.preimage continuous_snd))
  have he : partner h ⁻¹' K = Prod.fst '' (R ∩ Prod.snd ⁻¹' K) := by
    ext T
    constructor
    · intro ht
      exact ⟨(T, partner h T), ⟨partner_spec h T, ht⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hk⟩, rfl⟩
      change partner h z.1 ∈ K
      rw [partner_eq h hz]
      exact hk
  rw [he]
  exact hc

theorem partner_translate (hβ : 1 < S.β) (h : UniquePartner (Rel P hR)) (t : ℝ) :
    Function.Commute (PeriodicPartnerLocalTopology.translate S t) (partner h) :=
  partner_commute h (rel_translate P hR hβ t)

end Psc.C4PartnerTransport
