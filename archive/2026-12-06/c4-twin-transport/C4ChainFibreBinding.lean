import C4BoundedChainQuotient

namespace Psc.C4ChainFibreBinding
open Function Set Filter Topology Matrix
open scoped Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.PeriodicPartnerLocalRealization Psc.PeriodicPartnerRealizationFinite
open Psc.PeriodicPartnerEventualCoincidence Psc.C4StackRelation
open Psc.C4CollarStackLink Psc.C4CollarChainBound Psc.C4BoundedChainQuotient
open Psc.H4CollarHull Psc.C4RankTwoAnchor
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

theorem origin_eq_of_positive_agree {ε : ℝ} (hε : 0<ε) {A B : S.Hull}
    (h : Agree ε A B) : origin A=origin B := by
  have ha := tileAt_spec A 0
  have hp : (S.supp (origin A)∩Ioo (-ε) ε).Nonempty :=
    ⟨0,ha.2,by constructor <;> linarith⟩
  exact (tileAt_eq ((h _ hp).mp ha.1) ha.2).symm

theorem torus_iterate_lift (T : S.Hull) (n : ℕ) :
    torusRealize P hR (inflateH^[n] T) = (((mat S^n) *ᵥ realVec P hR T : Fin 3 → ℝ) : Torus (Fin 3)) := by
  induction n with
  | zero => simp [torusRealize]
  | succ n ih => rw [iterate_succ_apply',torusRealize_inflate,ih,torusMap_mk,pow_succ',mulVec_mulVec]

theorem collar_lift_bound {ε : ℝ} (hε : 0<ε) (K : ℝ)
    (hK : ∀ T : S.Hull, ‖realVec P hR T‖≤K)
    {A B : LocalHull S} (h : project S ε A=project S ε B) (n : ℕ) :
    ∃ v : Fin 3 → ℝ, ‖v‖ ≤ P.C*P.ρ^n*(2*K) ∧
      torusRealize P hR (inflateH^[n] A.toHull)-torusRealize P hR (inflateH^[n] B.toHull)
        = (v:Torus (Fin 3)) := by
  let d := realVec P hR A.toHull-realVec P hR B.toHull
  have ho := origin_eq_of_positive_agree hε (project_eq_iff.mp h)
  have hd : S.ℓ ⬝ᵥ d=0 := by simp [d,dotProduct_sub,dot_realVec,ho]
  refine ⟨(mat S^n) *ᵥ d,(P.contract _ hd n).trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (by linarith [hK A.toHull,hK B.toHull]))
    (mul_nonneg P.C_nonneg (pow_nonneg P.ρ_nonneg _))),?_⟩
  rw [torus_iterate_lift P hR,torus_iterate_lift P hR]
  change (((mat S^n) *ᵥ realVec P hR A.toHull : Fin 3 → ℝ):Torus (Fin 3)) -
    (((mat S^n) *ᵥ realVec P hR B.toHull : Fin 3 → ℝ):Torus (Fin 3)) =
      (((mat S^n) *ᵥ d : Fin 3 → ℝ):Torus (Fin 3))
  rw [show (mat S^n) *ᵥ d=(mat S^n) *ᵥ realVec P hR A.toHull-
      (mat S^n) *ᵥ realVec P hR B.toHull from mulVec_sub _ _ _]
  rfl

theorem torus_iterate_same_fibre {A B : LocalHull S} (h : StackRel P hR A B) (n : ℕ) :
    torusRealize P hR (inflateH^[n] A.toHull)=torusRealize P hR (inflateH^[n] B.toHull) := by
  have hf : realize P hR (inflateH^[n] A.toHull)=realize P hR (inflateH^[n] B.toHull) := by
    induction n with
    | zero => exact h.1
    | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',realize_inflate,realize_inflate,ih]
  exact congrArg (fun z : Solenoid S => z.1 0) hf

/-- Quantitative contraction across a bounded projected chain. Exact
collar links contribute only stable lift differences; same-fibre links
contribute zero in the torus. -/
theorem chain_lift_bound {ε : ℝ} (hε : 0<ε) (K : ℝ)
    (hK : ∀ T : S.Hull, ‖realVec P hR T‖≤K) (n : ℕ) (m : ℕ)
    {A B : LocalHull S}
    (h : Reach (CollarLink P hR ε) m (project S ε A) (project S ε B)) :
    ∃ v : Fin 3 → ℝ, ‖v‖ ≤ (2*(m:ℝ)+1)*(P.C*P.ρ^n*(2*K)) ∧
      torusRealize P hR (inflateH^[n] A.toHull)-torusRealize P hR (inflateH^[n] B.toHull)
        = (v:Torus (Fin 3)) := by
  induction m generalizing B with
  | zero =>
    obtain ⟨v,hv,he⟩ := collar_lift_bound P hR hε K hK h n
    exact ⟨v,by simpa using hv,he⟩
  | succ m ih =>
    obtain ⟨z,hz,⟨D,E,hDE,hD,hE⟩⟩ := h
    obtain ⟨C,hC⟩ := project_surjective S ε z
    have hAC : Reach (CollarLink P hR ε) m (project S ε A) (project S ε C) := hC.symm ▸ hz
    obtain ⟨v,hv,hev⟩ := ih hAC
    obtain ⟨v',hv',hev'⟩ := collar_lift_bound P hR hε K hK (hC.trans hD.symm) n
    obtain ⟨w,hw,hew⟩ := collar_lift_bound P hR hε K hK hE n
    have hsame := torus_iterate_same_fibre P hR hDE n
    refine ⟨v+v'+w,?_ ,?_⟩
    · calc
        _ ≤ ‖v+v'‖+‖w‖ := norm_add_le _ _
        _ ≤ ‖v‖+‖v'‖+‖w‖ := by linarith [norm_add_le v v']
        _ ≤ _ := by rw [Nat.cast_succ]; linarith
    · calc
        _ = (torusRealize P hR (inflateH^[n] A.toHull)-torusRealize P hR (inflateH^[n] C.toHull))+
          (torusRealize P hR (inflateH^[n] C.toHull)-torusRealize P hR (inflateH^[n] D.toHull))+
          (torusRealize P hR (inflateH^[n] E.toHull)-torusRealize P hR (inflateH^[n] B.toHull)) := by rw [hsame]; abel
        _ = _ := by rw [hev,hev',hew]; rfl

/-- If all inverse levels have equal chain-collar images and chain
lengths are uniformly bounded, their actual solenoid fibres are equal.
This removes a potentially spurious identification by dense local
coincidence alone. -/
theorem fibre_of_all_chains {ε : ℝ} (hε : 0<ε) (N : ℕ)
    {A B : S.Hull}
    (h : ∀ n : ℕ, Reach (CollarLink P hR ε) N
      (project S ε ⟨level hR n A⟩) (project S ε ⟨level hR n B⟩)) :
    realize P hR A=realize P hR B := by
  obtain ⟨K,hK⟩ := exists_realVec_bound P hR
  apply Subtype.ext
  funext j
  change torusRealize P hR (level hR j A)=torusRealize P hR (level hR j B)
  have hex (n : ℕ) : ∃ v : Fin 3 → ℝ,
      ‖v‖ ≤ (2*(N:ℝ)+1)*(P.C*P.ρ^n*(2*K)) ∧
      torusRealize P hR (level hR j A)-torusRealize P hR (level hR j B)=(v:Torus (Fin 3)) := by
    have hn := h (n+j)
    rw [level_add,level_add] at hn
    obtain ⟨v,hv,he⟩ := chain_lift_bound P hR hε K hK n N hn
    change torusRealize P hR (inflateH^[n] (level hR n (level hR j A)))-
      torusRealize P hR (inflateH^[n] (level hR n (level hR j B)))=(v:Torus (Fin 3)) at he
    rw [inflate_level hR,inflate_level hR] at he
    exact ⟨v,hv,he⟩
  choose v hv he using hex
  have hlim : Tendsto v atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) hv
    simpa using ((((tendsto_pow_atTop_nhds_zero_of_lt_one P.ρ_nonneg P.ρ_lt_one).const_mul P.C).mul_const (2*K)).const_mul (2*(N:ℝ)+1))
  have hc := (continuous_quot_mk : Continuous (fun v : Fin 3 → ℝ => (v:Torus (Fin 3)))).tendsto (0:Fin 3→ℝ)
  have hl := hc.comp hlim
  let : T2Space (Torus (Fin 3)) := torus_t2Space
  have hconst : Tendsto (fun n => (v n:Torus (Fin 3))) atTop
      (𝓝 (torusRealize P hR (level hR j A)-torusRealize P hR (level hR j B))) := by
    have hfun : (fun n => (v n:Torus (Fin 3))) =
      fun _ : ℕ => torusRealize P hR (level hR j A)-torusRealize P hR (level hR j B) :=
      funext (fun n => (he n).symm)
    rw [hfun]
    exact tendsto_const_nhds
  exact sub_eq_zero.mp (tendsto_nhds_unique hconst hl)

theorem local_eventual_inflate {A B : S.Hull} (n : ℕ) :
    MapsTo (fun x : ℝ => S.β^n*x) (eventual S A.1 B.1)
      (eventual S (inflateH^[n] A).1 (inflateH^[n] B).1) := by
  have hval (T : S.Hull) : (inflateH^[n] T).1=S.inflate^[n] T.1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',iterate_succ_apply']; exact congrArg S.inflate ih
  let f := Homeomorph.mulLeft₀ (S.β^n) (pow_ne_zero _ S.β_pos.ne')
  have hle (k : ℕ) : PeriodicPartnerEventualCoincidence.level S A.1 B.1 k ⊆
      f ⁻¹' PeriodicPartnerEventualCoincidence.level S (S.inflate^[n] A.1) (S.inflate^[n] B.1) k := by
    intro x hx
    have hm := level_mono S A.1 B.1 (Nat.le_add_right k n) hx
    simpa only [PeriodicPartnerEventualCoincidence.level,mem_preimage,mem_ofPred_eq,f,Homeomorph.coe_mulLeft₀,
      ← iterate_add_apply,← mul_assoc,← pow_add] using hm
  intro x hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp hx
  refine mem_iUnion.mpr ⟨k,?_⟩
  have h := interior_mono (hle k) hk
  rw [← f.preimage_interior] at h
  change f x ∈ interior (PeriodicPartnerEventualCoincidence.level S (S.inflate^[n] A.1) (S.inflate^[n] B.1) k) at h

  simpa only [hval,f,Homeomorph.coe_mulLeft₀] using h

theorem dense_of_all_chains (hβ : 1<S.β) {ε : ℝ} (hε : 0<ε)
    {A B : S.Hull}
    (h : ∀ n, CollarChain P hR ε (project S ε ⟨level hR n A⟩) (project S ε ⟨level hR n B⟩)) :
    Dense (eventual S A.1 B.1) := by
  rw [dense_iff_inter_open]
  intro V hV hne
  obtain ⟨x,hx⟩ := hne
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hV x hx
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((|x|+d)/ε) hβ
  let f := Homeomorph.mulLeft₀ (S.β^n) (pow_ne_zero _ S.β_pos.ne')
  let W := f ⁻¹' Metric.ball x d
  have hW : IsOpen W := Metric.isOpen_ball.preimage f.continuous
  have hWne : W.Nonempty := ⟨f.symm x,by change f (f.symm x) ∈ Metric.ball x d; rw [f.apply_symm_apply]; exact Metric.mem_ball_self hd⟩
  have hWsub : W ⊆ Ioo (-ε) ε := by
    intro y hy
    change f y ∈ Metric.ball x d at hy
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hy
    change -d<S.β^n*y-x ∧ S.β^n*y-x<d at hy
    have hbig := (div_lt_iff₀ hε).mp hn
    constructor
    · by_contra! hsmall
      have hh := mul_le_mul_of_nonneg_left hsmall (pow_nonneg S.β_pos.le n)
      nlinarith [(abs_le.mp (le_refl |x|)).1,hy.1]
    · by_contra! hsmall
      have hh := mul_le_mul_of_nonneg_left hsmall (pow_nonneg S.β_pos.le n)
      nlinarith [(abs_le.mp (le_refl |x|)).2,hy.2]
  have hdense := localDense_of_chain P hR (h n) _ _ rfl rfl
  obtain ⟨y,hy,hye⟩ := hdense W hW hWne hWsub
  have he := local_eventual_inflate (A:=level hR n A) (B:=level hR n B) n hye
  rw [inflate_level hR,inflate_level hR] at he
  exact ⟨f y,hball hy,he⟩

/-- Equality of all chain-collar inverse coordinates identifies
precisely the actual same-fibre dense-eventual equivalence. The
uniform-length bound is essential for the fibre part. -/
theorem stack_iff_all_chains (hβ : 1<S.β) {ε : ℝ} (hε : 0<ε)
    (hno : NoSmallDenseShift S (ε/2)) (A B : LocalHull S) :
    StackRel P hR A B ↔ ∀ n,
      CollarChain P hR ε (project S ε ⟨level hR n A.toHull⟩)
        (project S ε ⟨level hR n B.toHull⟩) := by
  constructor
  · intro h n
    have hlev : StackRel P hR ⟨level hR n A.toHull⟩ ⟨level hR n B.toHull⟩ := by
      induction n with
      | zero => exact h
      | succ n ih =>
        apply (stack_inflate_iff P hR _ _).mp
        simpa only [PeriodicPartnerLocalTopology.inflate,inflateH_level_succ] using ih
    exact Relation.EqvGen.rel _ _ ⟨_,_,hlev,rfl,rfl⟩
  · intro h
    obtain ⟨N,hN⟩ := chain_components_finite P hR hε hno
    have hr : ∀ x : Collar S ε, CollarLink P hR ε x x := by
      intro x
      obtain ⟨T,hT⟩ := project_surjective S ε x
      exact ⟨T,T,stack_reflexive P hR T,hT,hT⟩
    have hs : ∀ x y, CollarLink P hR ε x y → CollarLink P hR ε y x :=
      fun _ _ h => collarLink_symm P hR ε h
    refine ⟨fibre_of_all_chains P hR hε N (fun n => (chain_bounded _ hr hs N hN _ _).mp (h n)),
      dense_of_all_chains P hR hβ hε h⟩

end Psc.C4ChainFibreBinding
