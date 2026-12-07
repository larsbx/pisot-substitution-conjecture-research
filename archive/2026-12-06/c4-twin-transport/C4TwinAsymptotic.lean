import C4ActualRankWall

namespace Psc.C4TwinAsymptotic
open Function Set Filter Topology Uniformity
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerLocalRealization Psc.PeriodicPartnerRealizationContinuity
open Psc.PeriodicPartnerRealizationOnto Psc.PeriodicPartnerOrdinaryProximal
open Psc.PeriodicPartnerProximal Psc.PeriodicPartnerOriginContinuity
open Psc.CoincidenceRank Psc.C4RankTwoAnchor Psc.C4StableUniqueness Psc.C4PhaseGeometry
open Psc.PeriodicPartnerDynamics Psc.PeriodicPartnerReflection
open scoped Topology

variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

/-- Every ordinary entourage contains all sufficiently large exact common
windows. Compactness makes the radius uniform over the hull. -/
theorem exact_window_entourage (W : Set (LocalHull S × LocalHull S))
    (hW : W ∈ @UniformSpace.uniformity _ (hullUniformity S)) :
    ∃ N : ℕ, ∀ A B : LocalHull S, Agree (N:ℝ) A.toHull B.toHull → (A,B) ∈ W := by
  classical
  let : CompactSpace (LocalHull S) := localHull_compactSpace
  change W ∈ 𝓝ˢ (diagonal (LocalHull S)) at hW
  have hlocal (T : LocalHull S) : ∃ ε > 0, ε ≤ 1 ∧ ∃ n : ℕ,
      patch S T ε n ×ˢ patch S T ε n ⊆ W := by
    have hT : W ∈ 𝓝 (T,T) := mem_nhdsSet_iff_forall.mp hW _ rfl
    obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp hT
    obtain ⟨ε,hε,n,hn⟩ := (PeriodicPartnerLocalTopology.mem_nhds_iff S T (A∩B)).mp
      (inter_mem hA hB)
    refine ⟨min ε 1,lt_min hε zero_lt_one,min_le_right _ _,n,?_⟩
    have hp : patch S T (min ε 1) n ⊆ patch S T ε n := by
      rintro V ⟨t,ht,ha⟩
      exact ⟨t,ht.trans_le (min_le_left _ _),ha⟩
    intro z hz
    exact hAB ⟨(hn (hp hz.1)).1,(hn (hp hz.2)).2⟩
  choose ε hε hε1 n hn using hlocal
  have hcover : (univ : Set (LocalHull S)) ⊆ ⋃ T,patch S T (ε T) (n T) := by
    intro T hT
    exact mem_iUnion.mpr ⟨T,mem_patch_self T (hε T) _⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _
    (fun T => isOpen_patch S T (ε T) (n T)) hcover
  let N := s.sup n+1
  refine ⟨N,fun A B hAB => ?_⟩
  obtain ⟨T,hT⟩ := mem_iUnion.mp (hs (mem_univ A))
  obtain ⟨hTs,hAp⟩ := mem_iUnion.mp hT
  have hBp := mem_patch_of_agree S (hε1 T) hAp
    (show (n T:ℝ)+1 ≤ (N:ℝ) from by
      exact_mod_cast Nat.add_le_add_right (Finset.le_sup hTs) 1) hAB
  exact hn T ⟨hAp,hBp⟩

/-- For two members of one concrete fibre, sufficiently small ordinary
patch shifts are forced to be the same. Thus ordinary closeness implies
literal agreement on a fixed window, even at a seam. -/
theorem fibre_origin_entourage (hβ : 1 < S.β) :
    ∃ W : Set (LocalHull S × LocalHull S),
      W ∈ @UniformSpace.uniformity _ (hullUniformity S) ∧
      ∀ A B : LocalHull S, (A,B) ∈ W →
      realizeLocal P hR A = realizeLocal P hR B →
      origin A.toHull=origin B.toHull := by
  obtain ⟨δ,hδ,hgap⟩ := uniform_vertex_gap P hR hβ
  let ε := min (δ/3) 1
  have hε : 0 < ε := lt_min (by positivity) zero_lt_one
  let W : Set (LocalHull S × LocalHull S) :=
    ⋃ T : LocalHull S, patch S T ε 2 ×ˢ patch S T ε 2
  have hOpen : IsOpen W := isOpen_iUnion fun T =>
    (isOpen_patch S T ε 2).prod (isOpen_patch S T ε 2)
  refine ⟨W,?_,fun A B hAB hf => ?_⟩
  · change W ∈ 𝓝ˢ (diagonal (LocalHull S))
    apply hOpen.mem_nhdsSet.mpr
    rintro ⟨T,U⟩ hTU
    change T=U at hTU
    subst U
    exact mem_iUnion.mpr ⟨T,mem_patch_self T hε 2,mem_patch_self T hε 2⟩
  obtain ⟨T,⟨r,hr,hA⟩,⟨s,hs,hB⟩⟩ := mem_iUnion.mp hAB
  let p := origin T.toHull
  have hp : p ∈ T.toHull.1 ∧ 0 ∈ S.supp p := tileAt_spec T.toHull 0
  have hmeet : (S.supp p ∩ Ioo (-(2:ℝ)) 2).Nonempty := ⟨0,hp.2,by norm_num⟩
  have hpr : (p.1,p.2-r) ∈ A.toHull.1 := (hA p (by simpa using hmeet)).mp hp.1
  have hps : (p.1,p.2-s) ∈ B.toHull.1 := (hB p (by simpa using hmeet)).mp hp.1
  have hnear : |(p.1,p.2-r).2-(p.1,p.2-s).2|<δ := by
    change |p.2-r-(p.2-s)|<δ
    have hr' := abs_lt.mp (hr.trans_le (min_le_left (δ/3) 1))
    have hs' := abs_lt.mp (hs.trans_le (min_le_left (δ/3) 1))
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have heq := hgap A B _ _ hf hpr hps hnear
  change p.2-r=p.2-s at heq
  have hrs : r=s := by linarith
  subst s
  have hag := hA.symm.trans hB
  have hsmall := agree_translate_of_agree r
    (agree_mono hag (show 1+|r| ≤ ((2:ℕ):ℝ) from by
      have hh := hr.trans_le (min_le_right (δ/3) 1)
      norm_num
      linarith))
  rw [LengthSubst.translate_translate,LengthSubst.translate_translate,add_neg_cancel,
    LengthSubst.translate_zero,LengthSubst.translate_zero] at hsmall
  exact origin_eq_of_agree_one hsmall

/-- Any exact proximal pair has equal compatible-history coordinates.
The common translation preserves the solenoid difference. -/
theorem fibre_of_exact_proximal (hβ : 1 < S.β) {A B : LocalHull S}
    (hp : ExactProximal S A.toHull B.toHull) :
    realizeLocal P hR A = realizeLocal P hR B := by
  obtain ⟨T,hT⟩ := topologicallyProximal_of_exactProximal S hp
  let : T2Space (Solenoid S) := solenoid_t2Space S
  have hc := continuous_realizeLocal P hR hβ
  let E : Set (LocalHull S × LocalHull S) := {z |
    realizeLocal P hR z.1 - realizeLocal P hR z.2 =
      realizeLocal P hR A-realizeLocal P hR B}
  have hclosed : IsClosed E :=
    isClosed_eq ((hc.comp continuous_fst).sub (hc.comp continuous_snd)) continuous_const
  have he : (T,T) ∈ E := by
    apply hclosed.closure_subset_iff.mpr ?_ hT
    rintro _ ⟨t,rfl⟩
    change realizeLocal P hR (PeriodicPartnerLocalTopology.translate S t A)-
      realizeLocal P hR (PeriodicPartnerLocalTopology.translate S t B)=_
    rw [realizeLocal_translate P hR hβ,realizeLocal_translate P hR hβ,flow_sub]
  change realizeLocal P hR T-realizeLocal P hR T = _ at he
  rw [sub_self] at he
  exact sub_eq_zero.mp he.symm

/-- A common exact window at all sufficiently remote times is preserved
as an exact equality of origin tiles by the stable partner, not merely
as topological closeness. The same lemma applies to either ray. -/
theorem partner_eventual_origin_eq (hβ : 1 < S.β)
    (h : UniquePartner (StableRel P hR)) (dir : ℝ)
    (A B : LocalHull S)
    (hwin : ∀ N : ℕ, ∃ M : ℝ, ∀ t ≥ M,
      Agree (N:ℝ) (LengthSubst.translate (dir*t) A.toHull)
        (LengthSubst.translate (dir*t) B.toHull)) :
    ∃ M : ℝ, ∀ t ≥ M,
      origin (LengthSubst.translate (dir*t) (partner h A).toHull) =
      origin (LengthSubst.translate (dir*t) (partner h B).toHull) := by
  have hprox : ExactProximal S A.toHull B.toHull := by
    intro R hpos
    obtain ⟨N,hN⟩ := exists_nat_gt R
    obtain ⟨M,hM⟩ := hwin N
    exact ⟨dir*M,agree_mono (hM M le_rfl) hN.le⟩
  have hf := fibre_of_exact_proximal P hR hβ hprox
  have hfp : realizeLocal P hR (partner h A) = realizeLocal P hR (partner h B) :=
    (partner_spec h A 0).1.symm.trans (hf.trans (partner_spec h B 0).1)
  obtain ⟨W,hW,hOrigin⟩ := fibre_origin_entourage P hR hβ
  let : CompactSpace (LocalHull S) := localHull_compactSpace
  let := hullUniformity S
  have hUC : UniformContinuous (partner h) :=
    CompactSpace.uniformContinuous_of_continuous (stable_partner_fields P hR hβ h).1
  have hpre : (Prod.map (partner h) (partner h)) ⁻¹' W ∈ 𝓤 (LocalHull S) := hUC hW
  obtain ⟨N,hN⟩ := exact_window_entourage _ hpre
  obtain ⟨M,hM⟩ := hwin N
  refine ⟨M,fun t ht => ?_⟩
  let a := PeriodicPartnerLocalTopology.translate S (dir*t) A
  let b := PeriodicPartnerLocalTopology.translate S (dir*t) B
  have hp : (partner h a,partner h b) ∈ W := hN a b (hM t ht)
  have hc := (stable_partner_fields P hR hβ h).2.2.2.2 (dir*t)
  have hca : partner h a = PeriodicPartnerLocalTopology.translate S (dir*t) (partner h A) := (hc A).symm
  have hcb : partner h b = PeriodicPartnerLocalTopology.translate S (dir*t) (partner h B) := (hc B).symm
  rw [hca,hcb] at hp
  have hf' : realizeLocal P hR (PeriodicPartnerLocalTopology.translate S (dir*t) (partner h A)) =
      realizeLocal P hR (PeriodicPartnerLocalTopology.translate S (dir*t) (partner h B)) := by
    rw [realizeLocal_translate P hR hβ,realizeLocal_translate P hR hβ,hfp]
  exact hOrigin _ _ hp hf'

/-- Equality of translated origin tiles recovers literal tile equality
at the original physical point. -/
theorem tileAt_eq_of_translated_origin {A B : S.Hull} (t : ℝ)
    (he : origin (LengthSubst.translate t A)=origin (LengthSubst.translate t B)) :
    tileAt A t=tileAt B t := by
  rw [origin_translate,origin_translate] at he
  have h1 := congrArg (fun q : Fin 3 × ℝ => q.1) he
  have h2 := congrArg (fun q : Fin 3 × ℝ => q.2) he
  exact Prod.ext h1 (by dsimp at h2; linarith)

/-- Exact right asymptoticity is preserved by the constructed stable
partner, with no separate asymptotic-preservation hypothesis. -/
theorem partner_right_asymptotic (hβ : 1 < S.β)
    (h : UniquePartner (StableRel P hR)) {A B : LocalHull S}
    (ha : RightAsymptotic AgreeRight A.toHull B.toHull) :
    RightAsymptotic AgreeRight (partner h A).toHull (partner h B).toHull := by
  obtain ⟨y,hy⟩ := ha
  have hw (N : ℕ) : ∃ M : ℝ, ∀ t≥M,
      Agree (N:ℝ) (LengthSubst.translate (1*t) A.toHull)
        (LengthSubst.translate (1*t) B.toHull) := by
    refine ⟨y+N,fun t ht => ?_⟩
    apply hy.shift
    intro z hz
    change y<z+1*t
    linarith [hz.1]
  obtain ⟨M,hM⟩ := partner_eventual_origin_eq P hR hβ h 1 A B hw
  refine ⟨M,fun p ⟨t,hp,ht⟩ => ?_⟩
  have he : tileAt (partner h A).toHull t = tileAt (partner h B).toHull t :=
    tileAt_eq_of_translated_origin t (by simpa using hM t ht.le)
  constructor
  · intro hmem
    rw [← tileAt_eq hmem hp,he]
    exact (tileAt_spec _ _).1
  · intro hmem
    rw [← tileAt_eq hmem hp,← he]
    exact (tileAt_spec _ _).1

/-- Exact left asymptoticity is preserved, using negative translation
times on the same hull, without assuming any reflected closure result. -/
theorem partner_left_asymptotic (hβ : 1 < S.β)
    (h : UniquePartner (StableRel P hR)) {A B : LocalHull S}
    (ha : LeftAsymptotic AgreeLeft A.toHull B.toHull) :
    LeftAsymptotic AgreeLeft (partner h A).toHull (partner h B).toHull := by
  obtain ⟨y,hy⟩ := ha
  have hw (N : ℕ) : ∃ M : ℝ, ∀ t≥M,
      Agree (N:ℝ) (LengthSubst.translate ((-1)*t) A.toHull)
        (LengthSubst.translate ((-1)*t) B.toHull) := by
    refine ⟨-y+N,fun t ht => ?_⟩
    apply hy.shift
    intro z hz
    change z+(-1)*t<y
    linarith [hz.2]
  obtain ⟨M,hM⟩ := partner_eventual_origin_eq P hR hβ h (-1) A B hw
  refine ⟨-M,fun p ⟨t,hp,ht⟩ => ?_⟩
  have he : tileAt (partner h A).toHull t = tileAt (partner h B).toHull t :=
    tileAt_eq_of_translated_origin t (by simpa using hM (-t) (by linarith [show t < -M from ht]))
  constructor
  · intro hmem
    rw [← tileAt_eq hmem hp,he]
    exact (tileAt_spec _ _).1
  · intro hmem
    rw [← tileAt_eq hmem hp,← he]
    exact (tileAt_spec _ _).1

end Psc.C4TwinAsymptotic
