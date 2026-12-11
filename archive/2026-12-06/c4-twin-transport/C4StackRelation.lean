import C4EigenphaseWall

namespace Psc.C4StackRelation
open Function Set Filter Topology Matrix
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.PeriodicPartnerLocalRealization Psc.PeriodicPartnerRealizationContinuity
open Psc.PeriodicPartnerRealizationFinite Psc.PeriodicPartnerEventualCoincidence
open Psc.C4RankTwoAnchor
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

/-- All overlapping start differences in one torus fibre are in one
finite set, including zero and differences at a common seam. -/
theorem finite_overlap_offsets (hβ : 1 < S.β) :
    ∃ D : Set ℝ, D.Finite ∧ ∀ (A B : S.Hull) (p q : Fin 3 × ℝ),
      torusRealize P hR A = torusRealize P hR B →
      p ∈ A.1 → q ∈ B.1 → (S.supp p ∩ S.supp q).Nonempty →
      p.2-q.2 ∈ D := by
  obtain ⟨K,hK⟩ := exists_realVec_bound P hR
  let E : Set (Fin 3 → ℝ) := {v | v ∈ lattice (Fin 3) ∧ ‖v‖≤2*K}
  let D : Set ℝ := (fun v => S.ℓ ⬝ᵥ v) '' E
  refine ⟨D,(finite_lattice_ball (2*K)).image _,fun A B p q hf hp hq ⟨t,htp,htq⟩ => ?_⟩
  let A' := LengthSubst.translate t A
  let B' := LengthSubst.translate t B
  have ha : (p.1,p.2-t) ∈ A'.1 := by
    change (p.1,p.2-t+t) ∈ A.1
    simpa using hp
  have hb : (q.1,q.2-t) ∈ B'.1 := by
    change (q.1,q.2-t+t) ∈ B.1
    simpa using hq
  have hpa : 0 ∈ S.supp (p.1,p.2-t) := by
    change p.2-t≤0 ∧ 0<p.2-t+S.ℓ p.1
    exact ⟨by linarith [htp.1],by linarith [htp.2]⟩
  have hpb : 0 ∈ S.supp (q.1,q.2-t) := by
    change q.2-t≤0 ∧ 0<q.2-t+S.ℓ q.1
    exact ⟨by linarith [htq.1],by linarith [htq.2]⟩
  have hoA := tileAt_eq ha hpa
  have hoB := tileAt_eq hb hpb
  have he : torusRealize P hR A'=torusRealize P hR B' := by
    dsimp [A',B']
    rw [torusRealize_translate P hR hβ,torusRealize_translate P hR hβ,hf]
  let v := realVec P hR B'-realVec P hR A'
  refine ⟨v,⟨(QuotientAddGroup.eq_iff_sub_mem).mp he.symm,
    (norm_sub_le _ _).trans (by linarith [hK A',hK B'])⟩,?_⟩
  simp only [v,dotProduct_sub,dot_realVec,origin,hoA,hoB]
  ring

/-- In a neighborhood of a same-fibre pair, *both* local patch shifts
are forced equal. The two fibre coordinates need not equal those
of the center pair. This uses finite offset differences, not equality
of vertex locations between distinct fibres. -/
theorem aligned_pair_patch (hβ : 1 < S.β)
    (A B : LocalHull S) (hf : realizeLocal P hR A=realizeLocal P hR B)
    (N : ℕ) (hN : 0<N) :
    ∃ W ∈ 𝓝 (A,B), ∀ z ∈ W, realizeLocal P hR z.1=realizeLocal P hR z.2 →
      ∃ r : ℝ, Agree (N:ℝ) A.toHull (LengthSubst.translate (-r) z.1.toHull) ∧
        Agree (N:ℝ) B.toHull (LengthSubst.translate (-r) z.2.toHull) := by
  obtain ⟨D,hD,hoff⟩ := finite_overlap_offsets P hR hβ
  let p := origin A.toHull
  let q := origin B.toHull
  have hp : p ∈ A.toHull.1 ∧ 0 ∈ S.supp p := tileAt_spec A.toHull 0
  have hq : q ∈ B.toHull.1 ∧ 0 ∈ S.supp q := tileAt_spec B.toHull 0
  have hd0 : p.2-q.2 ∈ D := hoff _ _ p q (congrArg (fun z : Solenoid S => z.1 0) hf)
    hp.1 hq.1 ⟨0,hp.2,hq.2⟩
  have hc : IsClosed (D \ {p.2-q.2}) := hD.sdiff.isClosed
  have hm : p.2-q.2 ∈ (D \ {p.2-q.2})ᶜ := by simp
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl _ hm
  let t := min (p.2+S.ℓ p.1) (q.2+S.ℓ q.1)/2
  have ht : 0 < t := half_pos (lt_min hp.2.2 hq.2.2)
  have htP : t < p.2+S.ℓ p.1 := by
    dsimp [t]
    linarith [min_le_left (p.2+S.ℓ p.1) (q.2+S.ℓ q.1),hp.2.2]
  have htQ : t < q.2+S.ℓ q.1 := by
    dsimp [t]
    linarith [min_le_right (p.2+S.ℓ p.1) (q.2+S.ℓ q.1),hq.2.2]
  let ε := min (δ/3) (min t (min (p.2+S.ℓ p.1-t) (q.2+S.ℓ q.1-t)))
  have hε : 0 < ε := lt_min (by positivity) (lt_min ht (lt_min (sub_pos.mpr htP) (sub_pos.mpr htQ)))
  refine ⟨patch S A ε N ×ˢ patch S B ε N,
    (isOpen_patch S _ _ _ |>.prod (isOpen_patch S _ _ _)).mem_nhds
      ⟨mem_patch_self _ hε _,mem_patch_self _ hε _⟩,?_⟩
  rintro z ⟨⟨r,hr,hA⟩,⟨s,hs,hB⟩⟩ hz
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hp' : (p.1,p.2-r) ∈ z.1.toHull.1 :=
    (hA p ⟨0,hp.2,by constructor <;> linarith⟩).mp hp.1
  have hq' : (q.1,q.2-s) ∈ z.2.toHull.1 :=
    (hB q ⟨0,hq.2,by constructor <;> linarith⟩).mp hq.1
  have hrδ := hr.trans_le (min_le_left _ _)
  have hsδ := hs.trans_le (min_le_left _ _)
  have hrt := hr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hst := hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrP := hr.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsQ := hs.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hov : (S.supp (p.1,p.2-r) ∩ S.supp (q.1,q.2-s)).Nonempty := by
    refine ⟨t,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · change p.2-r≤t; linarith [hp.2.1,(abs_lt.mp hrt).1]
    · change t<p.2-r+S.ℓ p.1; linarith [(abs_lt.mp hrP).2]
    · change q.2-s≤t; linarith [hq.2.1,(abs_lt.mp hst).1]
    · change t<q.2-s+S.ℓ q.1; linarith [(abs_lt.mp hsQ).2]
  have hd : (p.2-r)-(q.2-s) ∈ D := hoff _ _ _ _
    (congrArg (fun z : Solenoid S => z.1 0) hz) hp' hq' hov
  have hb : (p.2-r)-(q.2-s) ∈ Metric.ball (p.2-q.2) δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [(abs_lt.mp hrδ).1,(abs_lt.mp hrδ).2,
      (abs_lt.mp hsδ).1,(abs_lt.mp hsδ).2]
  have he : (p.2-r)-(q.2-s)=p.2-q.2 := by
    by_contra hne
    exact (hball hb) ⟨hd,by simpa using hne⟩
  have hrs : r=s := by linarith
  subst s
  exact ⟨r,hA,hB⟩

def StackRel (A B : LocalHull S) : Prop :=
  realizeLocal P hR A=realizeLocal P hR B ∧ Dense (eventual S A.toHull.1 B.toHull.1)

theorem stack_reflexive : Reflexive (StackRel P hR) := by
  intro A
  refine ⟨rfl,?_⟩
  have hu : PeriodicPartnerEventualCoincidence.level S A.toHull.1 A.toHull.1 0=univ := by
    ext x
    obtain ⟨p,⟨hp,hpx⟩,_⟩ := A.toHull.2.1 x
    simp only [PeriodicPartnerEventualCoincidence.level,mem_ofPred_eq,iterate_zero,id,
      pow_zero,one_mul,mem_univ]
    exact ⟨fun _ => trivial,fun _ => ⟨p,hp,hp,hpx⟩⟩
  have he : eventual S A.toHull.1 A.toHull.1=univ := by
    apply eq_univ_of_univ_subset
    intro x hx
    exact mem_iUnion.mpr ⟨0,by rw [hu,interior_univ]; exact hx⟩
  rw [he]
  exact dense_univ

theorem stack_equivalence : Equivalence (StackRel P hR) := by
  refine ⟨stack_reflexive P hR,?_,?_⟩
  · intro A B h
    exact ⟨h.1.symm,by rw [eventual_symm S B.toHull.1 A.toHull.1]; exact h.2⟩
  · intro A B C h1 h2
    refine ⟨h1.1.trans h2.1,?_⟩
    have hd := h1.2.inter_of_isOpen_left h2.2 (eventual_open S _ _)
    exact hd.mono (fun x hx => eventual_trans S B.toHull.2.1 hx.1 hx.2)

/-- Same-fibre dense eventual coincidence is closed in the actual product
hull. On a finite window, the aligned charts make eventual coincidence
depend on the same literal tile patches, at every future depth. -/
theorem stack_closed (hβ : 1 < S.β) :
    IsClosed {z : LocalHull S × LocalHull S | StackRel P hR z.1 z.2} := by
  let R : Set (LocalHull S × LocalHull S) := {z | StackRel P hR z.1 z.2}
  change IsClosed R
  apply isClosed_of_closure_subset
  intro z hz
  let : T2Space (Solenoid S) := solenoid_t2Space S
  have hc := continuous_realizeLocal P hR hβ
  have he : IsClosed {z : LocalHull S × LocalHull S | realizeLocal P hR z.1=realizeLocal P hR z.2} :=
    isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd)
  have hf := closure_minimal (fun _ h => h.1) he hz
  change realizeLocal P hR z.1=realizeLocal P hR z.2 at hf
  refine ⟨hf,?_⟩
  rw [dense_iff_inter_open]
  intro V hV hVne
  obtain ⟨x,hx⟩ := hVne
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hV x hx
  obtain ⟨N,hN⟩ := exists_nat_gt (|x|+ε+1)
  have hN0 : 0<N := by
    by_contra! hn
    have he : N=0 := by omega
    simp [he] at hN
    linarith [abs_nonneg x]
  obtain ⟨W,hW,halign⟩ := aligned_pair_patch P hR hβ z.1 z.2 hf N hN0
  obtain ⟨w,hw,hwR⟩ := mem_closure_iff_nhds.mp hz W hW
  obtain ⟨r,h1,h2⟩ := halign w hw hwR.1
  have hloc := eventual_inter_eq S (isOpen_Ioo (a:=-(N:ℝ)) (b:=(N:ℝ))) h1 h2
  have hd := dense_shift S hwR.2 (-r)
  obtain ⟨y,hy,hy'⟩ := hd.inter_open_nonempty (Metric.ball x ε) Metric.isOpen_ball
    ⟨x,Metric.mem_ball_self hε⟩
  have hwindow : y ∈ Ioo (-(N:ℝ)) (N:ℝ) := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hy
    exact ⟨by linarith [(abs_le.mp (le_refl |x|)).1,hy.1],
      by linarith [(abs_le.mp (le_refl |x|)).2,hy.2]⟩
  have hm : y ∈ eventual S z.1.toHull.1 z.2.toHull.1 ∩ Ioo (-(N:ℝ)) (N:ℝ) := by
    rw [hloc]
    exact ⟨hy',hwindow⟩
  exact ⟨y,hball hy,hm.1⟩

theorem stack_translate (hβ : 1 < S.β) (t : ℝ) {A B : LocalHull S}
    (h : StackRel P hR A B) :
    StackRel P hR (PeriodicPartnerLocalTopology.translate S t A)
      (PeriodicPartnerLocalTopology.translate S t B) := by
  refine ⟨?_,dense_shift S h.2 t⟩
  rw [realizeLocal_translate P hR hβ,realizeLocal_translate P hR hβ,h.1]

theorem stack_inflate_iff (A B : LocalHull S) :
    StackRel P hR (PeriodicPartnerLocalTopology.inflate S A)
      (PeriodicPartnerLocalTopology.inflate S B) ↔ StackRel P hR A B := by
  constructor
  · intro h
    refine ⟨(shiftS_bijective S).1 (by
      simpa only [realizeLocal_inflate P hR] using h.1),?_⟩
    let f := Homeomorph.mulLeft₀ S.β S.β_pos.ne'
    have hm : MapsTo f.symm (eventual S (S.inflate A.toHull.1) (S.inflate B.toHull.1))
        (eventual S A.toHull.1 B.toHull.1) := by
      intro x hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨n+1,?_⟩
      have he : PeriodicPartnerEventualCoincidence.level S (S.inflate A.toHull.1) (S.inflate B.toHull.1) n =
        f.symm ⁻¹' PeriodicPartnerEventualCoincidence.level S A.toHull.1 B.toHull.1 (n+1) := by
        ext y
        simp only [PeriodicPartnerEventualCoincidence.level,mem_ofPred_eq,mem_preimage,
          iterate_succ_apply,pow_succ, f,Homeomorph.mulLeft₀_symm_apply]
        rw [show S.β^n*S.β*(S.β⁻¹*y)=S.β^n*y by field_simp [S.β_pos.ne']]
      change x ∈ interior (PeriodicPartnerEventualCoincidence.level S (S.inflate A.toHull.1) (S.inflate B.toHull.1) n) at hn
      rwa [he,← f.symm.preimage_interior] at hn
    intro x
    obtain ⟨y,rfl⟩ := f.symm.surjective x
    exact hm.closure f.symm.continuous (h.2 y)
  · intro h
    refine ⟨?_,?_⟩
    · rw [realizeLocal_inflate P hR,realizeLocal_inflate P hR,h.1]
    · exact dense_inflate_iterate S h.2 1

def stackSetoid : Setoid (LocalHull S) := ⟨StackRel P hR,stack_equivalence P hR⟩

abbrev StackHull := Quotient (stackSetoid P hR)

theorem stackHausdorff (hβ : 1 < S.β) : T2Space (StackHull P hR) := by
  let : CompactSpace (LocalHull S) := Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  exact Psc.BDInverseLimit.quotient_t2Space (stackSetoid P hR) (stack_closed P hR hβ)

theorem stackCompact : CompactSpace (StackHull P hR) := by
  let : CompactSpace (LocalHull S) := Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  infer_instance

noncomputable def stackRealization : StackHull P hR → Solenoid S :=
  Quotient.lift (realizeLocal P hR) (fun _ _ h => h.1)

theorem continuous_stackRealization (hβ : 1 < S.β) :
    Continuous (stackRealization P hR) := by
  apply (isQuotientMap_quotient_mk' (s:=stackSetoid P hR)).continuous_iff.mpr
  exact continuous_realizeLocal P hR hβ

noncomputable def stackTranslate (hβ : 1 < S.β) (t : ℝ) : StackHull P hR → StackHull P hR :=
  Quotient.map (PeriodicPartnerLocalTopology.translate S t) (fun _ _ h => stack_translate P hR hβ t h)

theorem continuous_stackTranslate (hβ : 1 < S.β) (t : ℝ) :
    Continuous (stackTranslate P hR hβ t) := by
  apply (isQuotientMap_quotient_mk' (s:=stackSetoid P hR)).continuous_iff.mpr
  exact continuous_quotient_mk'.comp ((continuous_translate S).comp (continuous_const.prodMk continuous_id))

noncomputable def stackInflate : StackHull P hR → StackHull P hR :=
  Quotient.map (PeriodicPartnerLocalTopology.inflate S) (fun A B h => (stack_inflate_iff P hR A B).mpr h)

theorem continuous_stackInflate (hβ : 1 < S.β) : Continuous (stackInflate P hR) := by
  apply (isQuotientMap_quotient_mk' (s:=stackSetoid P hR)).continuous_iff.mpr
  exact continuous_quotient_mk'.comp (PeriodicPartnerLocalTopology.continuous_inflate S)

theorem bijective_stackInflate : Bijective (stackInflate P hR) := by
  constructor
  · intro a b h
    obtain ⟨A,rfl⟩ := Quotient.exists_rep a
    obtain ⟨B,rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound ((stack_inflate_iff P hR A B).mp (Quotient.exact h))
  · intro a
    obtain ⟨A,rfl⟩ := Quotient.exists_rep a
    obtain ⟨B,hB⟩ := hR.2 A.toHull
    refine ⟨Quotient.mk _ ⟨B⟩,?_⟩
    exact congrArg (Quotient.mk (stackSetoid P hR)) (LocalHull.ext hB)

end Psc.C4StackRelation
