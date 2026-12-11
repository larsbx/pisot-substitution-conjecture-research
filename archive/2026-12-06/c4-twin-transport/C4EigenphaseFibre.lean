import C4ReturnClasses

namespace Psc.C4EigenphaseFibre
open Function Set Filter Matrix
open scoped Topology Uniformity
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerRealizationFinite
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerLocalRealization
open Psc.PeriodicPartnerRealizationOnto Psc.PeriodicPartnerProximal
open Psc.PeriodicPartnerDynamics Psc.PeriodicPartnerEvenTails
open Psc.C4ActualEigenphases Psc.C4EigenphaseSaturation Psc.C4TwinAsymptotic
open Psc.C4ReturnClasses Psc.C4RankTwoAnchor Psc.CoincidenceRank Psc.PeriodicPartnerOrdinaryProximal
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

noncomputable def inflatedPhase (f : LocalHull S → C4EigenphaseSaturation.Circle) (n : ℕ) (T : S.Hull) : C4EigenphaseSaturation.Circle :=
  f ⟨inflateH^[n] T⟩

/-- Uniform convergence of differences of inflated phases when the
original tilings have the same labelled tile at the origin. Centering
inside the tile avoids making a false agreement assertion at its seam. -/
theorem common_start_phase_difference (hβ : 1 < S.β)
    (f : LocalHull S → C4EigenphaseSaturation.Circle) (hf : Continuous f) (η : ℝ)
    (he : Eigenphase (PeriodicPartnerLocalTopology.translate S) f η)
    (A B : ℕ → S.Hull) (a : ℕ → Fin 3)
    (ha : ∀ n, (a n,0) ∈ (A n).1) (hb : ∀ n, (a n,0) ∈ (B n).1) :
    Tendsto (fun n => inflatedPhase f n (A n)-inflatedPhase f n (B n)) atTop (𝓝 0) := by
  let : CompactSpace (LocalHull S) := localHull_compactSpace
  let := hullUniformity S
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := exact_window_entourage _ (huc (Metric.dist_mem_uniformity hε))
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((N:ℝ)/(minLen S/2)) hβ
  filter_upwards [eventually_ge_atTop k] with n hn
  have hm : 0 < minLen S / 2 := half_pos minLen_pos
  have hrad : (N:ℝ) ≤ S.β^n*(S.ℓ (a n)/2) :=
    (((div_lt_iff₀ hm).mp hk).le.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hβ.le hn) hm.le)).trans
        (mul_le_mul_of_nonneg_left (by linarith [minLen_le (S:=S) (a n)]) (pow_nonneg S.β_pos.le _))
  have hag := agree_at_common_tile S (ha n) (hb n)
  have hag' := (agreementData (S:=S)).agreement_iterate S.β_pos (half_pos (S.ℓ_pos (a n))) hag n
  change Agree (S.β^n*(S.ℓ (a n)/2))
    (inflateH^[n] (LengthSubst.translate (0+S.ℓ (a n)/2) (A n)))
    (inflateH^[n] (LengthSubst.translate (0+S.ℓ (a n)/2) (B n))) at hag'
  rw [inflateH_iterate_translate,inflateH_iterate_translate] at hag'
  let t := S.β^n*(0+S.ℓ (a n)/2)
  have hh := hN (PeriodicPartnerLocalTopology.translate S t ⟨inflateH^[n] (A n)⟩)
    (PeriodicPartnerLocalTopology.translate S t ⟨inflateH^[n] (B n)⟩) (agree_mono hag' hrad)
  change dist (f (PeriodicPartnerLocalTopology.translate S t ⟨inflateH^[n] (A n)⟩))
    (f (PeriodicPartnerLocalTopology.translate S t ⟨inflateH^[n] (B n)⟩)) < ε at hh
  rw [he,he,dist_add_right] at hh
  change dist (inflatedPhase f n (A n)-inflatedPhase f n (B n)) 0 < ε
  simpa [inflatedPhase,dist_eq_norm] using hh

theorem inflatedPhase_translate (f : LocalHull S → C4EigenphaseSaturation.Circle) (η : ℝ)
    (he : Eigenphase (PeriodicPartnerLocalTopology.translate S) f η)
    (n : ℕ) (T : S.Hull) (t : ℝ) :
    inflatedPhase f n (LengthSubst.translate t T) =
      inflatedPhase f n T + ((η*(S.β^n*t):ℝ):C4EigenphaseSaturation.Circle) := by
  unfold inflatedPhase
  rw [inflateH_iterate_translate]
  exact he _ _

/-- Each letter has a chosen actual start tiling. Every legal seam
identifies the limiting phases at its two ends, using exact supertile
agreement and the eigenphase equation. -/
theorem seam_phase_limit (hβ : 1 < S.β)
    (f : LocalHull S → C4EigenphaseSaturation.Circle) (hf : Continuous f) (η : ℝ)
    (he : Eigenphase (PeriodicPartnerLocalTopology.translate S) f η)
    (A : Fin 3 → S.Hull) (ha : ∀ a, (a,0) ∈ (A a).1) :
    let F : ℕ → Sum (Fin 3) (Fin 3) → C4EigenphaseSaturation.Circle := fun n x =>
      x.elim (fun a => inflatedPhase f n (A a))
        (fun a => inflatedPhase f n (A a)+((η*(S.β^n*S.ℓ a):ℝ):C4EigenphaseSaturation.Circle))
    ∀ x y, ConnectedCut S x y →
      Tendsto (fun n => F n x-F n y) atTop (𝓝 0) := by
  dsimp only
  intro x y hxy
  induction hxy with
  | rel x y h =>
    obtain ⟨a,b,T,t,rfl,rfl,ht,ht'⟩ := h
    have h1 := common_start_phase_difference hβ f hf η he
      (fun _ => A a) (fun _ => LengthSubst.translate t T) (fun _ => a) (fun _ => ha a)
      (fun _ => by change (a,0+t) ∈ T.1; simpa using ht)
    have h2 := common_start_phase_difference hβ f hf η he
      (fun _ => LengthSubst.translate (t+S.ℓ a) T) (fun _ => A b) (fun _ => b)
      (fun _ => by change (b,0+(t+S.ℓ a)) ∈ T.1; simpa using ht') (fun _ => ha b)
    have hh := h1.add h2
    simp only [zero_add] at hh
    convert hh using 1
    funext n
    rw [inflatedPhase_translate f η he, inflatedPhase_translate f η he,
      mul_add,mul_add,AddCircle.coe_add]
    simp only [Sum.elim_inl,Sum.elim_inr]
    abel
  | refl x => simpa using (tendsto_const_nhds (x:=(0:C4EigenphaseSaturation.Circle)) (f:=atTop))
  | symm x y h ih =>
    have hh := ih.neg
    simp only [neg_zero] at hh
    convert hh using 1
    funext n
    abel
  | trans x y z h1 h2 ih1 ih2 =>
    have hh := ih1.add ih2
    simp only [add_zero] at hh
    convert hh using 1
    funext n
    abel

include P in
/-- Actual eigenphases have vanishing scaled letter-length increments.
This conclusion uses all legal seam components and irreducibility,
not an asserted maximal-factor property. -/
theorem eigenphase_letter_limit (hβ : 1 < S.β)
    (hi : Irreducible (incidenceQ S).charpoly) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)
    (T : S.Hull) (f : LocalHull S → C4EigenphaseSaturation.Circle) (hf : Continuous f) (η : ℝ)
    (he : Eigenphase (PeriodicPartnerLocalTopology.translate S) f η) :
    ∃ A : Fin 3 → S.Hull, (∀ a, (a,0) ∈ (A a).1) ∧
      (∀ a, Tendsto (fun n : ℕ => ((η*(S.β^n*S.ℓ a):ℝ):C4EigenphaseSaturation.Circle)) atTop (𝓝 0)) ∧
      (∀ a b, Tendsto (fun n => inflatedPhase f n (A a)-inflatedPhase f n (A b)) atTop (𝓝 0)) := by
  have hex (a : Fin 3) : ∃ A : S.Hull, (a,0) ∈ A.1 := by
    obtain ⟨x,hx⟩ := placed_supertile hβ hprim T a 0
    exact ⟨LengthSubst.translate x T,by
      change (a,0+x) ∈ T.1
      apply hx
      simp [LengthSubst.iterWord,LengthSubst.place]⟩
  choose A hA using hex
  refine ⟨A,hA,fun a => ?_,fun a b => ?_⟩
  · have h := seam_phase_limit hβ f hf η he A hA (Sum.inr a) (Sum.inl a)
      (Relation.EqvGen.symm _ _ (start_end_connected P hβ hi hprim T a))
    convert h using 1
    funext n
    simp
  · exact seam_phase_limit hβ f hf η he A hA _ _ (starts_connected P hβ hi hprim T a b)

theorem lattice_phase_limit (η : ℝ)
    (hsmall : ∀ a : Fin 3, Tendsto (fun n : ℕ => ((η*(S.β^n*S.ℓ a):ℝ):C4EigenphaseSaturation.Circle))
      atTop (𝓝 0)) (v : Fin 3 → ℝ) (hv : v ∈ lattice (Fin 3)) :
    Tendsto (fun n : ℕ => ((η*(S.β^n*(S.ℓ ⬝ᵥ v)):ℝ):C4EigenphaseSaturation.Circle)) atTop (𝓝 0) := by
  choose k hk using hv
  have hh : ∀ a : Fin 3, Tendsto (fun n : ℕ => k a • ((η*(S.β^n*S.ℓ a):ℝ):C4EigenphaseSaturation.Circle))
      atTop (𝓝 0) := fun a => (hsmall a).const_smul_zero (k a)
  have hs : Tendsto (fun n : ℕ => ∑ a : Fin 3, k a • ((η*(S.β^n*S.ℓ a):ℝ):C4EigenphaseSaturation.Circle))
    atTop (𝓝 0) := by
    have haux (s : Finset (Fin 3)) : Tendsto (fun n : ℕ => ∑ a ∈ s, k a •
        ((η*(S.β^n*S.ℓ a):ℝ):C4EigenphaseSaturation.Circle)) atTop (𝓝 0) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simpa only [Finset.sum_insert ha,zero_add] using (hh a).add ih
    exact haux Finset.univ
  convert hs using 1
  funext n
  rw [dotProduct,Finset.mul_sum,Finset.mul_sum]
  have hsum (s : Finset (Fin 3)) : ((∑ a ∈ s, η*(S.β^n*(S.ℓ a*v a)) : ℝ) : C4EigenphaseSaturation.Circle) =
      ∑ a ∈ s, k a • ((η*(S.β^n*S.ℓ a):ℝ):C4EigenphaseSaturation.Circle) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha,Finset.sum_insert ha,AddCircle.coe_add,ih,← AddCircle.coe_zsmul]
      congr 1
      rw [← hk a,zsmul_eq_mul]
      ring
  exact hsum Finset.univ

/-- A pair of compatible-history fibre mates has a bounded integral
lift difference at every level. All its possible values lie in one
finite set, so the lattice phase limit is uniform over that set. -/
theorem phase_eq_of_fibre (hβ : 1 < S.β)
    (hi : Irreducible (incidenceQ S).charpoly) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)
    (f : LocalHull S → C4EigenphaseSaturation.Circle) (hf : Continuous f) (η : ℝ)
    (he : Eigenphase (PeriodicPartnerLocalTopology.translate S) f η)
    (X Y : LocalHull S) (hXY : realizeLocal P hR X = realizeLocal P hR Y) :
    f X = f Y := by
  obtain ⟨A,hA,hsmall,hbetween⟩ := eigenphase_letter_limit P hβ hi hprim X.toHull f hf η he
  let U (n : ℕ) := level hR n X.toHull
  let V (n : ℕ) := level hR n Y.toHull
  let a (n : ℕ) := (origin (U n)).1
  let b (n : ℕ) := (origin (V n)).1
  let x (n : ℕ) := (origin (U n)).2
  let y (n : ℕ) := (origin (V n)).2
  have hU (n : ℕ) : (a n,0) ∈ (LengthSubst.translate (x n) (U n)).1 := by
    change (a n,0+x n) ∈ (U n).1
    simpa [a,x,origin] using (tileAt_spec (U n) 0).1
  have hV (n : ℕ) : (b n,0) ∈ (LengthSubst.translate (y n) (V n)).1 := by
    change (b n,0+y n) ∈ (V n).1
    simpa [b,y,origin] using (tileAt_spec (V n) 0).1
  have h1 := common_start_phase_difference hβ f hf η he
    (fun n => LengthSubst.translate (x n) (U n)) (fun n => A (a n)) a hU (fun n => hA (a n))
  have h3 := common_start_phase_difference hβ f hf η he
    (fun n => A (b n)) (fun n => LengthSubst.translate (y n) (V n)) b (fun n => hA (b n)) hV
  have h2 : Tendsto (fun n => inflatedPhase f n (A (a n))-inflatedPhase f n (A (b n))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε' : ∀ i j : Fin 3, ∀ᶠ n in atTop,
      dist (inflatedPhase f n (A i)-inflatedPhase f n (A j)) 0 < ε :=
      fun i j => (Metric.tendsto_nhds.mp (hbetween i j)) ε hε
    have hu : ∀ᶠ n in atTop, ∀ i j : Fin 3,
      dist (inflatedPhase f n (A i)-inflatedPhase f n (A j)) 0 < ε := by
      exact Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hε' i))
    exact hu.mono (fun n hn => hn (a n) (b n))
  have hdiff := (h1.add h2).add h3
  simp only [zero_add] at hdiff
  have hshift : Tendsto (fun n => inflatedPhase f n (LengthSubst.translate (x n) (U n)) -
      inflatedPhase f n (LengthSubst.translate (y n) (V n))) atTop (𝓝 0) := by
    convert hdiff using 1
    funext n
    abel
  obtain ⟨K,hK⟩ := exists_realVec_bound P hR
  let D : Set (Fin 3 → ℝ) := {v | v ∈ lattice (Fin 3) ∧ ‖v‖ ≤ 2*K}
  have hfin : D.Finite := finite_lattice_ball (2*K)
  let d (n : ℕ) := realVec P hR (V n)-realVec P hR (U n)
  have hd (n : ℕ) : d n ∈ D := by
    have hfib : torusRealize P hR (U n) = torusRealize P hR (V n) :=
      congrArg (fun z : Solenoid S => z.1 n) hXY
    exact ⟨(QuotientAddGroup.eq_iff_sub_mem).mp hfib.symm,
      (norm_sub_le _ _).trans (by linarith [hK (V n),hK (U n)])⟩
  have hdpos (n : ℕ) : S.ℓ ⬝ᵥ d n = x n-y n := by
    simp [d,dotProduct_sub,dot_realVec,x,y]
    ring
  have hphase : Tendsto (fun n : ℕ => ((η*(S.β^n*(x n-y n)):ℝ):C4EigenphaseSaturation.Circle)) atTop (𝓝 0) := by
    letI : Finite D := hfin.to_subtype
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hh : ∀ v : D, ∀ᶠ n in atTop,
        dist ((η*(S.β^n*(S.ℓ ⬝ᵥ v.val)):ℝ):C4EigenphaseSaturation.Circle) 0 < ε :=
      fun v => (Metric.tendsto_nhds.mp (lattice_phase_limit η hsmall v.val v.property.1)) ε hε
    filter_upwards [Filter.eventually_all.mpr hh] with n hn
    rw [← hdpos n]
    exact hn ⟨d n,hd n⟩
  have hconst : Tendsto (fun _ : ℕ => f X-f Y) atTop (𝓝 0) := by
    have hh := hshift.sub hphase
    simp only [sub_zero] at hh
    convert hh using 1
    funext n
    rw [inflatedPhase_translate f η he,inflatedPhase_translate f η he]
    have hXu : inflatedPhase f n (U n) = f X := by
      unfold inflatedPhase U
      rw [inflate_level hR]
    have hYv : inflatedPhase f n (V n) = f Y := by
      unfold inflatedPhase V
      rw [inflate_level hR]
    rw [hXu,hYv,mul_sub,mul_sub,AddCircle.coe_sub]
    abel
  exact sub_eq_zero.mp (tendsto_nhds_unique hconst tendsto_const_nhds).symm

end Psc.C4EigenphaseFibre
