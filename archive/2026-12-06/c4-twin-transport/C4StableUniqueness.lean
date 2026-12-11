import C4RankTwoAnchor

namespace Psc.C4StableUniqueness
open Function Set Filter Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalRealization
open Psc.CoincidenceRank Psc.C4ClosedFibre Psc.C4PartnerTransport Psc.C4RankTwoAnchor
open Psc.PeriodicPartnerEventualCoincidence
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

theorem val_inflate_iterate (n : ℕ) (T : S.Hull) :
    (inflateH^[n] T).1 = S.inflate^[n] T.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    change S.inflate (inflateH^[n] T).1 = _
    rw [ih]

/-- Two forward-disjoint partners must have dense eventual coincidence.
Otherwise magnifying an interval free of coincidence produces three
pairwise disjoint members in one fibre, contradicting rank two. -/
theorem dense_eventual_of_stable_partners (hβ : 1 < S.β)
    (hrank : @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 2)
    {T U V : LocalHull S} (hTU : StableRel P hR T U)
    (hTV : StableRel P hR T V) :
    Dense (eventual S U.toHull.1 V.toHull.1) := by
  by_contra hd
  obtain ⟨v,hv⟩ : ∃ v, v ∉ closure (eventual S U.toHull.1 V.toHull.1) := by
    simpa [Dense] using hd
  obtain ⟨a,ha,hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl v hv
  let F (n : ℕ) (X : LocalHull S) := PeriodicPartnerLocalTopology.translate S
    (S.β ^ n * v) ((PeriodicPartnerLocalTopology.inflate S)^[n] X)
  let f (n : ℕ) := (F n T, F n U, F n V)
  let : CompactSpace (LocalHull S) :=
    Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  obtain ⟨z,hz⟩ := exists_clusterPt_of_compactSpace (Filter.map f atTop)
  have hZ : MapClusterPt z atTop f := hz
  have hab (n : ℕ) : Rel P hR (F n T) (F n U) :=
    rel_translate P hR hβ _ (hTU n)
  have hac (n : ℕ) : Rel P hR (F n T) (F n V) :=
    rel_translate P hR hβ _ (hTV n)
  have hAB : Rel P hR z.1 z.2.1 := by
    have hc := (isClosed_rel P hR hβ).preimage
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd) :
        Continuous (fun z : LocalHull S × LocalHull S × LocalHull S => (z.1,z.2.1)))
    exact hc.mem_of_mapClusterPt hZ (Eventually.of_forall hab)
  have hAC : Rel P hR z.1 z.2.2 := by
    have hc := (isClosed_rel P hR hβ).preimage
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd) :
        Continuous (fun z : LocalHull S × LocalHull S × LocalHull S => (z.1,z.2.2)))
    exact hc.mem_of_mapClusterPt hZ (Eventually.of_forall hac)
  apply no_disjoint_triangle P hR hβ hrank hAB hAC
  refine ⟨hAB.1.symm.trans hAC.1, ?_⟩
  intro p hp hq
  obtain ⟨W,hW,hWspec⟩ := common_tile_neighborhood P hR hβ (z.2.1,z.2.2) p hp hq
  have hfreq : ∃ᶠ n : ℕ in atTop, (F n U,F n V) ∈ W :=
    hZ.frequently (continuous_snd.continuousAt.preimage_mem_nhds hW)
  let M := |p.2| + 1 + S.ℓ p.1 / 2
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (M/a) hβ
  obtain ⟨n,hn,hw⟩ := frequently_atTop.mp hfreq N
  obtain ⟨q,hqU,hqV,hqnear,hlabel⟩ := hWspec _ hw ((hab n).1.symm.trans (hac n).1)
  let x := v + (q.2 + S.ℓ q.1 / 2) / S.β ^ n
  have hx : x ∈ Metric.ball v a := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hbound : |q.2 + S.ℓ q.1 / 2| < M := by
      have ht := abs_add_le q.2 (S.ℓ q.1 / 2)
      have hqbound := abs_add_le (q.2-p.2) p.2
      rw [show q.2-p.2+p.2=q.2 by ring] at hqbound
      rw [abs_of_pos (half_pos (S.ℓ_pos q.1)), hlabel] at ht
      dsimp [M]
      rw [hlabel]
      linarith
    have hpw : 0 < S.β ^ n := pow_pos S.β_pos _
    have hma : M < a * S.β ^ n := by
      have hh := (div_lt_iff₀ ha).mp (hN.trans_le (pow_le_pow_right₀ hβ.le hn))
      simpa [mul_comm] using hh
    dsimp [x]
    rw [add_sub_cancel_left, abs_div, abs_of_pos hpw]
    exact (div_lt_iff₀ hpw).mpr (by linarith [mul_comm a (S.β ^ n)])
  have hqU' : (q.1,q.2+S.β^n*v) ∈ S.inflate^[n] U.toHull.1 := by
    change (q.1,q.2+S.β^n*v) ∈ (((PeriodicPartnerLocalTopology.inflate S)^[n] U).toHull).1 at hqU
    rwa [toHull_iterate,val_inflate_iterate] at hqU
  have hqV' : (q.1,q.2+S.β^n*v) ∈ S.inflate^[n] V.toHull.1 := by
    change (q.1,q.2+S.β^n*v) ∈ (((PeriodicPartnerLocalTopology.inflate S)^[n] V).toHull).1 at hqV
    rwa [toHull_iterate,val_inflate_iterate] at hqV
  have hlocal : S.β^n*x ∈ Ioo (q.2+S.β^n*v) (q.2+S.β^n*v+S.ℓ q.1) := by
    have he : S.β^n*x = S.β^n*v + (q.2+S.ℓ q.1/2) := by
      dsimp [x]
      rw [mul_add, mul_div_cancel₀ _ (pow_ne_zero _ S.β_pos.ne')]
    rw [he]
    exact ⟨by linarith [S.ℓ_pos q.1], by linarith [S.ℓ_pos q.1]⟩
  have hev := mem_eventual_of_tile_interior S hqU' hqV' hlocal
  exact (hball hx) (subset_closure hev)

/-- Unique forward-disjoint partners follow from the remaining stack
separation theorem (dense eventual coincidence in a fibre implies equality).
The stack-separation premise remains explicit. -/
theorem stable_unique_of_stack_separation (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)
    (hrank : @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 2)
    (hstack : ∀ U V : LocalHull S, realizeLocal P hR U = realizeLocal P hR V →
      Dense (eventual S U.toHull.1 V.toHull.1) → U = V) :
    UniquePartner (StableRel P hR) := by
  intro T
  obtain ⟨U,hU⟩ := exists_stable_partner_rank_two P hR hβ hprim hrank T
  refine ⟨U,hU,fun V hV => ?_⟩
  exact hstack V U ((hV 0).1.symm.trans (hU 0).1)
    (dense_eventual_of_stable_partners P hR hβ hrank hV hU)

theorem stable_symm {T U : LocalHull S} (h : StableRel P hR T U) :
    StableRel P hR U T := fun n => rel_symm P hR (h n)

theorem stable_irrefl (T : LocalHull S) : ¬ StableRel P hR T T :=
  fun h => rel_irrefl P hR T (h 0)

theorem stable_inflate {T U : LocalHull S} (h : StableRel P hR T U) :
    StableRel P hR (PeriodicPartnerLocalTopology.inflate S T)
      (PeriodicPartnerLocalTopology.inflate S U) := by
  intro n
  simpa only [iterate_succ_apply] using h (n+1)

/-- Once the stack theorem supplies uniqueness, the actual stable partner is
continuous, free, involutive and commutes with both inflation and translation. -/
theorem stable_partner_fields (hβ : 1 < S.β) (h : UniquePartner (StableRel P hR)) :
    Continuous (partner h) ∧ Involutive (partner h) ∧
    (∀ T, partner h T ≠ T) ∧
    Function.Commute (PeriodicPartnerLocalTopology.inflate S) (partner h) ∧
    (∀ t, Function.Commute (PeriodicPartnerLocalTopology.translate S t) (partner h)) := by
  refine ⟨?_, partner_involutive h (stable_symm P hR),
    partner_ne h (stable_irrefl P hR), partner_commute h (stable_inflate P hR),
    fun t => partner_commute h (stable_translate P hR hβ t)⟩
  let : CompactSpace (LocalHull S) :=
    Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  rw [continuous_iff_isClosed]
  intro K hK
  let R : Set (LocalHull S × LocalHull S) := {z | StableRel P hR z.1 z.2}
  have hc : IsClosed (Prod.fst '' (R ∩ Prod.snd ⁻¹' K)) :=
    isClosedMap_fst_of_compactSpace _ ((stable_isClosed P hR hβ).inter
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

end Psc.C4StableUniqueness
