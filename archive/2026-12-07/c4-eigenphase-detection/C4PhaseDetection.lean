import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Module

-- C4InvariantFlow

/-!
Invariant regular probability for a compact real flow. The construction
uses actual orbit averages and the real Riesz representation theorem; no
invariance, ergodicity, or measure-existence premise is introduced.
-/
namespace Psc.C4InvariantFlow
open Function Set Filter Topology MeasureTheory
open scoped CompactlySupported ENNReal
noncomputable section

structure RealFlow (X : Type*) [TopologicalSpace X] where
  act : ℝ → X → X
  zero : ∀ x, act 0 x = x
  add : ∀ s t x, act (s+t) x = act s (act t x)
  continuous_act : Continuous (fun p : ℝ × X => act p.1 p.2)

variable {X : Type*} [TopologicalSpace X] (F : RealFlow X)

theorem RealFlow.cont_time (x : X) : Continuous (fun t => F.act t x) :=
  F.continuous_act.comp (continuous_id.prodMk continuous_const)

theorem RealFlow.cont_point (t : ℝ) : Continuous (F.act t) :=
  F.continuous_act.comp (continuous_const.prodMk continuous_id)

def RealFlow.shift (t : ℝ) : X ≃ₜ X where
  toFun := F.act t
  invFun := F.act (-t)
  left_inv x := by rw [←F.add,neg_add_cancel,F.zero]
  right_inv x := by rw [←F.add,add_neg_cancel,F.zero]
  continuous_toFun := F.cont_point t
  continuous_invFun := F.cont_point (-t)

def RealFlow.Minimal : Prop := ∀ x : X, DenseRange (fun t => F.act t x)

theorem RealFlow.openInvariant_univ (hmin : F.Minimal) {V : Set X}
    (hV : IsOpen V) (hn : V.Nonempty)
    (hinv : ∀ t x, x∈V ↔ F.act t x∈V) : V=univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨y,hy⟩ := hn
  have hc : y∈closure (range (fun t => F.act t x)) := hmin x y
  obtain ⟨z,hzV,hz⟩ := mem_closure_iff_nhds.mp hc V (hV.mem_nhds hy)
  obtain ⟨t,rfl⟩ := hz
  exact (hinv t x).mpr hzV

variable [CompactSpace X] [T2Space X]

def shifted (s : ℝ) (f : C_c(X,ℝ)) : C_c(X,ℝ) where
  toFun x := f (F.act s x)
  continuous_toFun := f.continuous.comp (F.cont_point s)
  hasCompactSupport' := HasCompactSupport.of_compactSpace _

def average (x : X) (n : ℕ) (f : C_c(X,ℝ)) : ℝ :=
  (∫ t in 0..((n:ℝ)+1), f (F.act t x)) / ((n:ℝ)+1)

theorem avg_bound (x : X) (n : ℕ) (f : C_c(X,ℝ)) :
    ‖average F x n f‖ ≤ ‖f.toBoundedContinuousFunction‖ := by
  have hpos : 0 < (n:ℝ)+1 := by positivity
  rw [average,norm_div,Real.norm_of_nonneg hpos.le]
  apply (div_le_iff₀ hpos).mpr
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=(n:ℝ)+1) (f:=fun t=>f (F.act t x))
    (C:=‖f.toBoundedContinuousFunction‖)
    (fun t _=>f.toBoundedContinuousFunction.norm_coe_le_norm (F.act t x))
  simpa [abs_of_pos hpos] using h

theorem avg_add (x : X) (n : ℕ) (f g : C_c(X,ℝ)) :
    average F x n (f+g) = average F x n f+average F x n g := by
  unfold average
  change (∫ t in 0..((n:ℝ)+1), (f (F.act t x)+g (F.act t x))) / _ = _
  rw [intervalIntegral.integral_add]
  · exact add_div _ _ _
  · exact (f.continuous.comp (F.cont_time x)).intervalIntegrable _ _
  · exact (g.continuous.comp (F.cont_time x)).intervalIntegrable _ _

theorem avg_smul (x : X) (n : ℕ) (c : ℝ) (f : C_c(X,ℝ)) :
    average F x n (c • f) = c • average F x n f := by
  unfold average
  change (∫ t in 0..((n:ℝ)+1), c • f (F.act t x)) / _ = _
  rw [intervalIntegral.integral_smul,smul_eq_mul,smul_eq_mul,mul_div_assoc]

theorem avg_mono (x : X) (n : ℕ) {f g : C_c(X,ℝ)} (h : f≤g) :
    average F x n f≤average F x n g := by
  unfold average
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply intervalIntegral.integral_mono_on
  · positivity
  · exact (f.continuous.comp (F.cont_time x)).intervalIntegrable _ _
  · exact (g.continuous.comp (F.cont_time x)).intervalIntegrable _ _
  · intro t _
    exact h (F.act t x)

theorem avg_one (x : X) (n : ℕ) :
    average F x n (⟨1,HasCompactSupport.of_compactSpace 1⟩ : C_c(X,ℝ)) = 1 := by
  have hn : (n:ℝ)+1≠0 := by positivity
  unfold average
  change (∫ _t in 0..((n:ℝ)+1), (1:ℝ)) / _ = _
  simp [hn]

/-- Only the two end intervals of a long time average change under
translation. The estimate is valid for either sign of the shift. -/
theorem avg_shift_bound (x : X) (s : ℝ) (n : ℕ) (f : C_c(X,ℝ)) :
    ‖average F x n (shifted F s f)-average F x n f‖ ≤
      (2*‖f.toBoundedContinuousFunction‖*|s|)/((n:ℝ)+1) := by
  let g : ℝ→ℝ := fun t=>f (F.act t x)
  have hg : Continuous g := f.continuous.comp (F.cont_time x)
  let b : ℝ := (n:ℝ)+1
  have hb : 0<b := by dsimp [b]; positivity
  have hgshift : (fun t => (shifted F s f) (F.act t x)) = fun t=>g (t+s) := by
    funext t
    change f (F.act s (F.act t x))=f (F.act (t+s) x)
    rw [←F.add,add_comm s t]
  have he : (∫ t in s..b+s, g t)-(∫ t in 0..b, g t) =
      (∫ t in b..b+s, g t)-(∫ t in 0..s, g t) := by
    have h₁ := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ:=volume) 0 s) (hg.intervalIntegrable (μ:=volume) s (b+s))
    have h₂ := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ:=volume) 0 b) (hg.intervalIntegrable (μ:=volume) b (b+s))
    linarith
  have hi (a d : ℝ) : ‖∫ t in a..d, g t‖ ≤ ‖f.toBoundedContinuousFunction‖*|d-a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t _=>f.toBoundedContinuousFunction.norm_coe_le_norm (F.act t x))
  unfold average
  rw [hgshift,intervalIntegral.integral_comp_add_right,zero_add]
  change ‖(∫ t in s..b+s,g t)/b-(∫ t in 0..b,g t)/b‖ ≤ _
  rw [←sub_div,he,norm_div,Real.norm_of_nonneg hb.le]
  apply div_le_div_of_nonneg_right _ hb.le
  calc
    _ ≤ ‖∫ t in b..b+s,g t‖+‖∫ t in 0..s,g t‖ := norm_sub_le _ _
    _ ≤ ‖f.toBoundedContinuousFunction‖*|b+s-b|+‖f.toBoundedContinuousFunction‖*|s-0| :=
      add_le_add (hi b (b+s)) (hi 0 s)
    _ = _ := by rw [add_sub_cancel_left,sub_zero]; ring

theorem avg_shift_tendsto (x : X) (s : ℝ) (f : C_c(X,ℝ)) :
    Tendsto (fun n : ℕ=>average F x n (shifted F s f)-average F x n f) atTop (𝓝 0) := by
  apply squeeze_zero_norm (avg_shift_bound F x s · f)
  have h : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop h

/-- Construct a regular probability measure invariant under every
real translation from the same ultrafilter of time averages. -/
theorem exists_invariant_probability [MeasurableSpace X] [BorelSpace X] (x : X) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ t, MeasurePreserving (F.act t) μ μ := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hl (f : C_c(X,ℝ)) : ∃ L : ℝ, Tendsto (fun n=>average F x n f) (↑U:Filter ℕ) (𝓝 L) := by
    have h := (isCompact_Icc (a:= -‖f.toBoundedContinuousFunction‖)
      (b:=‖f.toBoundedContinuousFunction‖)).ultrafilter_le_nhds'
      (U.map (fun n=>average F x n f)) (by
        rw [Ultrafilter.mem_map]
        apply Filter.Eventually.of_forall
        intro n
        exact abs_le.mp (by simpa [Real.norm_eq_abs] using avg_bound F x n f))
    obtain ⟨L,_,hL⟩ := h
    exact ⟨L,hL⟩
  choose Λ hΛ using hl
  let P : C_c(X,ℝ) →ₚ[ℝ] ℝ := {
    toFun := Λ
    map_add' f g := by
      apply tendsto_nhds_unique (hΛ (f+g))
      simpa only [avg_add] using (hΛ f).add (hΛ g)
    map_smul' c f := by
      apply tendsto_nhds_unique (hΛ (c•f))
      simpa only [avg_smul, RingHom.id_apply] using (hΛ f).const_smul c
    monotone' f g hfg := le_of_tendsto_of_tendsto' (hΛ f) (hΛ g) (fun n=>avg_mono F x n hfg) }
  let μ := RealRMK.rieszMeasure P
  have hreg : μ.Regular := inferInstance
  letI := hreg
  letI : IsFiniteMeasure μ := inferInstance
  have hone : P (⟨1,HasCompactSupport.of_compactSpace 1⟩:C_c(X,ℝ))=1 := by
    apply tendsto_nhds_unique (hΛ _)
    simpa only [avg_one] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) ↑U (𝓝 1))
  have hprob : IsProbabilityMeasure μ := by
    constructor
    have hi := RealRMK.integral_rieszMeasure P (⟨1,HasCompactSupport.of_compactSpace 1⟩:C_c(X,ℝ))
    rw [hone] at hi
    change (∫ _ : X, (1:ℝ) ∂μ)=1 at hi
    have hreal : (μ univ).toReal=1 := by simpa [integral_const, measureReal_def] using hi
    calc
      μ univ = ENNReal.ofReal (μ univ).toReal := (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      _ = 1 := by rw [hreal]; norm_num
  refine ⟨μ,hprob,hreg,?_⟩
  intro s
  refine ⟨(F.cont_point s).measurable,?_⟩
  have hmreg : (Measure.map (F.act s) μ).Regular :=
    Measure.Regular.map (μ:=μ) (F.shift s)
  letI := hmreg
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [integral_map (f:=fun y=>f y) (F.cont_point s).measurable.aemeasurable f.continuous.aestronglyMeasurable]
  change (∫ y, shifted F s f y ∂μ)=(∫ y,f y ∂μ)
  rw [RealRMK.integral_rieszMeasure,RealRMK.integral_rieszMeasure]
  change Λ (shifted F s f)=Λ f
  have hlim := (hΛ (shifted F s f)).sub (hΛ f)
  have hzero := (avg_shift_tendsto F x s f).mono_left (Ultrafilter.of_le atTop)
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim hzero)

end
end Psc.C4InvariantFlow

-- C4RegionalKernel

/-!
Separation before the harmonic-analysis step. A non-regionally proximal
pair yields an open diagonally invariant relation. The regular invariant
probability makes the sections of this relation a continuous equivariant
family of L² vectors. Minimality gives constant vertical mass and full
support. The separating vector is therefore an actual geometric one.
-/
namespace Psc.C4RegionalKernel
open Function Set Filter Topology MeasureTheory
open scoped ENNReal Uniformity symmDiff
open Psc.C4InvariantFlow
noncomputable section
variable {X : Type*} [TopologicalSpace X] (F : RealFlow X)

def vertical (R : Set (X×X)) (x : X) : Set X := {y | (x,y)∈R}

theorem section_open {R : Set (X×X)} (hR : IsOpen R) (x : X) :
    IsOpen (vertical R x) :=
  hR.preimage (continuous_const.prodMk continuous_id)

/-- The open-relation witness, with exactly the usual entourage
definition of regional proximality and no equicontinuity premise. -/
def RegionallyClose {X : Type*} [UniformSpace X] (act : ℝ→X→X) (x y : X) : Prop :=
  ∀ U ∈ 𝓤 X, ∃ x' y' t, (x,x')∈U ∧ (y,y')∈U ∧ (act t x',act t y')∈U

theorem open_relation_of_not_close {X : Type*} [UniformSpace X]
    (F : RealFlow X) {x y : X} (h : ¬ RegionallyClose F.act x y) :
    ∃ R : Set (X×X), IsOpen R ∧ (∀ z,(z,z)∈R) ∧
      (∀ t a b, (F.act t a,F.act t b)∈R ↔ (a,b)∈R) ∧
      ∃ V : Set X, IsOpen V ∧ y∈V ∧ V⊆vertical R y ∧ Disjoint V (vertical R x) := by
  classical
  unfold RegionallyClose at h
  push Not at h
  obtain ⟨V,hV,hn⟩ := h
  let R : Set (X×X) := ⋃ t : ℝ, (fun p : X×X => (F.act t p.1,F.act t p.2)) ⁻¹' interior V
  have hR : IsOpen R :=
    isOpen_iUnion fun t => isOpen_interior.preimage
      (((F.cont_point t).comp continuous_fst).prodMk ((F.cont_point t).comp continuous_snd))
  refine ⟨R,hR,?_,?_,?_⟩
  · intro z
    apply mem_iUnion.mpr
    refine ⟨0,?_⟩
    change (F.act 0 z,F.act 0 z)∈interior V
    rw [F.zero]
    exact refl_mem_uniformity (interior_mem_uniformity hV)
  · intro t a b
    constructor
    · intro h
      obtain ⟨s,hs⟩ := mem_iUnion.mp h
      apply mem_iUnion.mpr
      refine ⟨s+t,?_⟩
      change (F.act (s+t) a,F.act (s+t) b)∈interior V
      rw [F.add,F.add]
      exact hs
    · intro h
      obtain ⟨s,hs⟩ := mem_iUnion.mp h
      apply mem_iUnion.mpr
      refine ⟨s-t,?_⟩
      change (F.act (s-t) (F.act t a),F.act (s-t) (F.act t b))∈interior V
      rw [← F.add,←F.add,sub_add_cancel]
      exact hs
  · let O := vertical R y ∩ vertical (interior V) y
    have hyV : (y,y)∈interior V := refl_mem_uniformity (interior_mem_uniformity hV)
    have hyR : (y,y)∈R := by
      apply mem_iUnion.mpr
      refine ⟨0,?_⟩
      change (F.act 0 y,F.act 0 y)∈interior V
      simpa only [F.zero] using hyV
    refine ⟨O,(section_open hR y).inter (section_open isOpen_interior y),
      ⟨hyR,hyV⟩,inter_subset_left,?_⟩
    apply Set.disjoint_left.mpr
    intro z hz hzx
    obtain ⟨t,ht⟩ := mem_iUnion.mp hzx
    exact hn x z t (refl_mem_uniformity hV) (interior_subset hz.2)
      (interior_subset ht)

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

/-- Regularity of the invariant probability and compactness of the
first vertical imply lower semicontinuity of open-vertical mass. -/
theorem mass_lsc [μ.Regular] {R : Set (X×X)} (hR : IsOpen R) (a : ℝ≥0∞) :
    IsOpen {x : X | a < μ (vertical R x)} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change a < μ (vertical R x) at hx
  rw [(section_open hR x).measure_eq_iSup_isCompact μ] at hx
  simp only [lt_iSup_iff] at hx
  obtain ⟨K,hK,hcompact,hlt⟩ := hx
  have hsub : ({x}:Set X) ×ˢ K ⊆ R := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    change z=x at hz
    subst z
    exact hK hw
  obtain ⟨U,V,hU,hV,hxU,hKV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hcompact hR hsub
  refine Filter.mem_of_superset (hU.mem_nhds (hxU (by simp))) ?_
  intro z hz
  change a < μ (vertical R z)
  exact hlt.trans_le (measure_mono (fun w hw=>hUV ⟨hz,hKV hw⟩))

theorem full_support (hmin : F.Minimal)
    (hinv : ∀ t,MeasurePreserving (F.act t) μ μ) :
    μ.IsOpenPosMeasure := by
  constructor
  intro U hU hne
  obtain ⟨y,hy⟩ := hne
  have hcover : (univ:Set X) ⊆ ⋃ t : ℝ, F.act t ⁻¹' U := by
    intro x _
    have hc : y ∈ closure (range fun t=>F.act t x) := hmin x y
    obtain ⟨z,hz,hzs⟩ := mem_closure_iff_nhds.mp hc U (hU.mem_nhds hy)
    obtain ⟨t,rfl⟩ := hzs
    exact mem_iUnion.mpr ⟨t,hz⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover
    (fun t : ℝ=>F.act t ⁻¹' U) (fun t=>hU.preimage (F.cont_point t)) hcover
  by_contra! h
  have hzero : μ U=0 := h
  have he : μ univ≤0 := calc
    μ univ ≤ μ (⋃ t∈T, F.act t ⁻¹' U) := measure_mono hT
    _ ≤ ∑ t∈T, μ (F.act t ⁻¹' U) := measure_biUnion_finset_le _ _
    _ = 0 := by simp [(fun t => (hinv t).measure_preimage hU.measurableSet.nullMeasurableSet),hzero]
  simpa using he

theorem section_preimage {R : Set (X×X)}
    (hinvR : ∀ t a b,(F.act t a,F.act t b)∈R ↔ (a,b)∈R)
    (t : ℝ) (x : X) :
    F.act t ⁻¹' vertical R (F.act t x)=vertical R x := by
  ext y
  exact hinvR t x y

/-- In a minimal flow every invariant lower-semicontinuous mass is
constant, not merely constant almost everywhere. -/
theorem mass_constant [μ.Regular] (hmin : F.Minimal)
    (hinv : ∀ t,MeasurePreserving (F.act t) μ μ)
    {R : Set (X×X)} (hR : IsOpen R)
    (hinvR : ∀ t a b,(F.act t a,F.act t b)∈R ↔ (a,b)∈R)
    (x y : X) : μ (vertical R x)=μ (vertical R y) := by
  have hinvM (t : ℝ) (z : X) :
      μ (vertical R (F.act t z))=μ (vertical R z) := by
    rw [← (hinv t).measure_preimage (section_open hR _).measurableSet.nullMeasurableSet,
      section_preimage F hinvR]
  by_contra hne
  rcases lt_or_gt_of_ne hne with h|h
  · let V : Set X := {z | μ (vertical R x)<μ (vertical R z)}
    have hV : IsOpen V := mass_lsc μ hR _
    have hVu : V=univ := F.openInvariant_univ hmin hV ⟨y,h⟩
      (fun t z=>by change (_ < μ (vertical R z)) ↔ (_ < μ (vertical R (F.act t z)));rw [hinvM])
    have hx : x∈V := hVu.symm ▸ mem_univ x
    change μ (vertical R x)<μ (vertical R x) at hx
    exact lt_irrefl _ hx
  · let V : Set X := {z | μ (vertical R y)<μ (vertical R z)}
    have hV : IsOpen V := mass_lsc μ hR _
    have hVu : V=univ := F.openInvariant_univ hmin hV ⟨x,h⟩
      (fun t z=>by change (_ < μ (vertical R z)) ↔ (_ < μ (vertical R (F.act t z)));rw [hinvM])
    have hy : y∈V := hVu.symm ▸ mem_univ y
    change μ (vertical R y)<μ (vertical R y) at hy
    exact lt_irrefl _ hy

/-- Constant vertical mass and a compact inside approximation give
measure continuity of sections in symmetric difference. -/
theorem section_symmDiff_tendsto [μ.Regular]
    {R : Set (X×X)} (hR : IsOpen R)
    (hm : ∀ x y, μ (vertical R x)=μ (vertical R y)) (x : X) :
    Tendsto (fun y => μ (vertical R y ∆ vertical R x)) (𝓝 x) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε=>?_
  have hε' : ε/2≠0 := (ENNReal.half_pos hε.ne').ne'
  have hxopen := section_open hR x
  obtain ⟨K,hK,hco,hcl,hlt⟩ := hxopen.measurableSet.exists_isCompact_isClosed_sdiff_lt
    (measure_ne_top μ _) hε'
  have hsub : ({x}:Set X) ×ˢ K ⊆ R := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    change z=x at hz
    subst z
    exact hK hw
  obtain ⟨U,V,hU,hV,hxU,hKV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hco hR hsub
  filter_upwards [hU.mem_nhds (hxU (by simp))] with y hy
  have hyK : K ⊆ vertical R y := fun w hw=>hUV ⟨hy,hKV hw⟩
  have hmass : μ (vertical R y \ K)=μ (vertical R x \ K) := by
    rw [measure_sdiff hyK hcl.measurableSet.nullMeasurableSet (measure_ne_top μ _),
        measure_sdiff hK hcl.measurableSet.nullMeasurableSet (measure_ne_top μ _),hm y x]
  have hss : vertical R y ∆ vertical R x ⊆
      (vertical R y \ K) ∪ (vertical R x \ K) := by
    intro z hz
    rcases hz with hz|hz
    · exact Or.inl ⟨hz.1,fun hk=>hz.2 (hK hk)⟩
    · exact Or.inr ⟨hz.1,fun hk=>hz.2 (hyK hk)⟩
  calc
    μ (vertical R y ∆ vertical R x) ≤ μ ((vertical R y \ K) ∪ (vertical R x \ K)) := measure_mono hss
    _ ≤ μ (vertical R y \ K)+μ (vertical R x \ K) := measure_union_le _ _
    _ ≤ ε := by
      rw [hmass,←ENNReal.add_halves ε]
      exact add_le_add hlt.le hlt.le

def observable {R : Set (X×X)} (hR : IsOpen R) (x : X) : Lp ℂ 2 μ :=
  indicatorConstLp 2 (section_open hR x).measurableSet (measure_ne_top μ _) 1

theorem observable_continuous [μ.Regular] {R : Set (X×X)} (hR : IsOpen R)
    (hm : ∀ x y, μ (vertical R x)=μ (vertical R y)) :
    Continuous (observable μ hR) :=
  continuous_indicatorConstLp_set (by norm_num) (section_symmDiff_tendsto μ hR hm)

def representation (hinv : ∀ t,MeasurePreserving (F.act t) μ μ) (t : ℝ) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (F.act (-t)) (hinv (-t))

theorem rep_zero (hinv : ∀ t,MeasurePreserving (F.act t) μ μ) (v : Lp ℂ 2 μ) :
    representation F μ hinv 0 v=v := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving v (hinv (-(0:ℝ)))] with x h
  change (representation F μ hinv 0 v : X→ℂ) x = v x
  change (representation F μ hinv 0 v : X→ℂ) x = v (F.act (-0) x) at h
  simpa only [neg_zero,F.zero] using h

theorem rep_add (hinv : ∀ t,MeasurePreserving (F.act t) μ μ) (s t : ℝ)
    (v : Lp ℂ 2 μ) :
    representation F μ hinv (s+t) v=
      representation F μ hinv s (representation F μ hinv t v) := by
  let U := representation F μ hinv
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving v (hinv (-(s+t))),
    Lp.coeFn_compMeasurePreserving (U t v) (hinv (-s)),
    (hinv (-s)).quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving v (hinv (-t)))] with x h1 h2 h3
  change (U (s+t) v : X→ℂ) x=(U s (U t v) : X→ℂ) x
  change (U (s+t) v : X→ℂ) x = v (F.act (-(s+t)) x) at h1
  change (U s (U t v) : X→ℂ) x = (U t v : X→ℂ) (F.act (-s) x) at h2
  change (U t v : X→ℂ) (F.act (-s) x) = v (F.act (-t) (F.act (-s) x)) at h3
  rw [h1,h2,h3,←F.add]
  congr 1
  ring

theorem observable_equivariant
    (hinv : ∀ t,MeasurePreserving (F.act t) μ μ)
    {R : Set (X×X)} (hR : IsOpen R)
    (hinvR : ∀ t a b,(F.act t a,F.act t b)∈R ↔ (a,b)∈R)
    (t : ℝ) (x : X) :
    observable μ hR (F.act t x)=representation F μ hinv t (observable μ hR x) := by
  have hs : F.act (-t) ⁻¹' vertical R x=vertical R (F.act t x) := by
    have h := section_preimage F hinvR (-t) (F.act t x)
    rw [←F.add,neg_add_cancel,F.zero] at h
    exact h
  unfold observable representation
  change _= Lp.compMeasurePreserving (F.act (-t)) (hinv (-t)) _
  rw [Lp.indicatorConstLp_compMeasurePreserving]
  simp only [hs]

/-- A version with neighbourhood separation, used by the actual RP
consumer. One whole open neighbourhood distinguishes the two sections. -/
theorem observable_ne_of_open_witness [μ.IsOpenPosMeasure]
    {R : Set (X×X)} (hR : IsOpen R) {x y : X}
    {V : Set X} (hV : IsOpen V) (hne : V.Nonempty)
    (hVy : V⊆vertical R y) (hVx : Disjoint V (vertical R x)) :
    observable μ hR x ≠ observable μ hR y := by
  intro he
  have hae : vertical R x =ᵐ[μ] vertical R y :=
    (indicatorConstLp_inj (section_open hR x).measurableSet (measure_ne_top μ _)
      (section_open hR y).measurableSet (measure_ne_top μ _)
      (one_ne_zero : (1:ℂ) ≠ 0)).mp he
  have hzero : μ (vertical R x ∆ vertical R y)=0 :=
    measure_symmDiff_eq_zero_iff.mpr hae
  have hz : μ V=0 := measure_mono_null (fun z hz=>Or.inr
      ⟨hVy hz,fun hx=>Set.disjoint_left.mp hVx hz hx⟩) hzero
  exact (hV.measure_pos μ hne).ne' hz

end
end Psc.C4RegionalKernel

-- C4Eigencharacter

/-!
Classification of a continuous unitary-flow coefficient as an actual
real-frequency circle eigenphase. No choice of a discontinuous phase
lift, and no assumed extraction of a frequency.
-/
namespace Psc.C4Eigencharacter
open Function Set Filter Topology
open Psc.C4InvariantFlow
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-- Continuous homomorphisms from real time to the period-one additive
circle have a real frequency. The covering lift at zero is unique,
so the difference of two translated lifts is again that lift. -/
theorem continuous_character_frequency (χ : ℝ → AddCircle (1:ℝ))
    (hc : Continuous χ) (ha : ∀ s t, χ (s+t)=χ s+χ t) :
    ∃ η : ℝ, ∀ t, χ t = (↑(η*t) : AddCircle (1:ℝ)) := by
  have hz : χ 0 = 0 := by
    have h := ha 0 0
    rw [zero_add] at h
    exact (add_eq_left.mp h.symm)
  let f : C(ℝ,AddCircle (1:ℝ)) := ⟨χ,hc⟩
  obtain ⟨g,⟨hg0,hg⟩,hu⟩ :=
    (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
      f 0 0 (by simpa [f,hz])
  have hgc (t : ℝ) : (↑(g t) : AddCircle (1:ℝ)) = χ t := congrFun hg t
  have hga (s t : ℝ) : g (s+t)=g s+g t := by
    let k : C(ℝ,ℝ) := ⟨fun r=>g (s+r)-g s,
      (g.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩
    have hk0 : k 0=0 := by simp [k]
    have hk : ((↑) : ℝ → AddCircle (1:ℝ)) ∘ k = f := by
      funext r
      change (↑(g (s+r)-g s):AddCircle (1:ℝ)) = χ r
      rw [AddCircle.coe_sub,hgc,hgc,ha,add_sub_cancel_left]
    have hkg := congrArg (fun q : C(ℝ,ℝ)=>q t) (hu k ⟨hk0,hk⟩)
    change g (s+t)-g s=g t at hkg
    linarith
  let G : ℝ →+ ℝ := {toFun:=g, map_zero':=hg0, map_add':=hga}
  refine ⟨g 1,fun t=>?_⟩
  have h := map_real_smul G (show Continuous G from g.continuous) t (1:ℝ)
  change g (t*1)=t*g 1 at h
  rw [mul_one,mul_comm t] at h
  rw [←h,hgc]

variable {X H : Type*} [TopologicalSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure UnitaryFlow (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  U : ℝ → H →ₗᵢ[ℂ] H
  zero : ∀ a,U 0 a=a
  add : ∀ s t a,U (s+t) a=U s (U t a)

variable (U : UnitaryFlow H)

theorem UnitaryFlow.inv_apply (t : ℝ) (a : H) : U.U t (U.U (-t) a)=a := by
  rw [←U.add,add_neg_cancel,U.zero]

theorem UnitaryFlow.inner_move (t : ℝ) (a b : H) :
    inner ℂ (U.U t a) b = inner ℂ a (U.U (-t) b) := by
  nth_rw 1 [← U.inv_apply t b]
  exact (U.U t).inner_map_map _ _

/-- The additive-circle form of a continuous real-frequency phase. -/
def SameEigenphases (F : RealFlow X) (x y : X) : Prop :=
  ∀ (η : ℝ) (p : X → AddCircle (1:ℝ)), Continuous p →
    (∀ t z,p (F.act t z)=p z+(↑(η*t):AddCircle (1:ℝ))) → p x=p y

/-- A common eigenvector tests equality of all continuous circle
eigenphases, provided the observable is continuous and equivariant.
Minimality supplies constant nonzero modulus of every nonzero coefficient. -/
theorem coefficient_eq_of_same (F : RealFlow X) (hm : F.Minimal)
    (v : X → H) (hv : Continuous v)
    (heq : ∀ t z,v (F.act t z)=U.U t (v z))
    {x y : X} (hxy : SameEigenphases F x y)
    (w : H) (c : ℝ → ℂ) (hw : ∀ t, U.U t w = c t • w) :
    inner ℂ w (v x)=inner ℂ w (v y) := by
  classical
  by_cases h0 : w=0
  · simp [h0]
  let φ : X→ℂ := fun z=>inner ℂ w (v z)
  have hφ : Continuous φ := continuous_const.inner hv
  have hc (t : ℝ) : ‖c t‖=1 := by
    have h := (U.U t).norm_map w
    rw [hw,norm_smul] at h
    exact (mul_left_inj' (norm_ne_zero_iff.mpr h0)).mp (by simpa using h)
  have hact (t : ℝ) (z : X) : φ (F.act t z)=conj (c (-t))*φ z := by
    change inner ℂ w (v (F.act t z))=_
    have h := U.inner_move (-t) w (v z)
    rw [neg_neg] at h
    rw [heq,←h,hw,inner_smul_left]
  by_cases hzero : ∀ z, φ z=0
  · exact (hzero x).trans (hzero y).symm
  push Not at hzero
  obtain ⟨z₀,hz₀⟩ := hzero
  let r := ‖φ z₀‖
  have hr : 0<r := norm_pos_iff.mpr hz₀
  have hn (z : X) : ‖φ z‖=r := by
    have hs : IsClosed {z : X | ‖φ z‖=r} :=
      isClosed_eq hφ.norm continuous_const
    apply hs.closure_subset_iff.mpr ?_ (hm z₀ z)
    rintro q ⟨t,rfl⟩
    change ‖φ (F.act t z₀)‖=r
    rw [hact,norm_mul,Complex.norm_conj,hc,one_mul]
  let ψ : X→Circle := fun z=> ⟨φ z/(r:ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,hn,div_self hr.ne']⟩
  have hψ : Continuous ψ := (hφ.div_const (r:ℂ)).subtype_mk _
  let p : X→AddCircle (1:ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm ∘ ψ
  have hp : Continuous p := (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp hψ
  let a : ℝ→Circle := fun t=>⟨conj (c (-t)), mem_sphere_zero_iff_norm.mpr (by rw [Complex.norm_conj,hc])⟩
  let b : ℝ→AddCircle (1:ℝ) := fun t=>(AddCircle.homeomorphCircle one_ne_zero).symm (a t)
  have hb (t : ℝ) (z : X) : p (F.act t z)=p z+b t := by
    apply AddCircle.injective_toCircle one_ne_zero
    rw [AddCircle.toCircle_add]
    simp only [p,b,Function.comp_apply,←AddCircle.homeomorphCircle_apply one_ne_zero,
      Homeomorph.apply_symm_apply]
    apply Subtype.ext
    change φ (F.act t z)/(r:ℂ) = (φ z/(r:ℂ))*conj (c (-t))
    rw [hact]
    ring
  have hb' (t : ℝ) : b t=p (F.act t z₀)-p z₀ := by rw [hb,add_sub_cancel_left]
  have hbc : Continuous b := by
    rw [show b=(fun t=>p (F.act t z₀)-p z₀) from funext hb']
    exact (hp.comp (F.cont_time z₀)).sub continuous_const
  have hba (s t : ℝ) : b (s+t)=b s+b t := by
    rw [hb' (s+t),F.add,hb,hb]
    abel
  obtain ⟨η,hη⟩ := continuous_character_frequency b hbc hba
  have hpEq : p x=p y := hxy η p hp (fun t z=>by rw [hb,hη])
  have hψEq : ψ x=ψ y := (AddCircle.homeomorphCircle one_ne_zero).symm.injective hpEq
  have hcEq := congrArg (fun z : Circle=>(z:ℂ)) hψEq
  change φ x/(r:ℂ)=φ y/(r:ℂ) at hcEq
  exact (div_left_inj' (Complex.ofReal_ne_zero.mpr hr.ne')).mp hcEq

end
end Psc.C4Eigencharacter

-- C4Covariance

/-!
The covariance of a continuous equivariant Hilbert-valued observable
is a compact symmetric operator commuting with the real action.
Its nonzero eigenspaces are finite dimensional, and the two symmetric
parts of each unitary admit simultaneous diagonalization there.
-/
namespace Psc.C4Covariance
open Function Set Filter Topology MeasureTheory Module.End InnerProductSpace
open Psc.C4InvariantFlow Psc.C4Eigencharacter
open scoped InnerProductSpace ComplexConjugate Function
noncomputable section

variable {X H : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]
variable (μ : Measure X) [IsProbabilityMeasure μ]
variable (v : X → H) (hv : Continuous v)

def atom (z : X) : H →L[ℂ] H := rankOne ℂ (v z) (v z)

def covariance : H →L[ℂ] H := ∫ z, atom v z ∂μ

include hv

theorem atom_continuous : Continuous (atom v) := by
  change Continuous (fun z => (ContinuousLinearMap.toSpanSingleton ℂ (v z)) ∘L innerSL ℂ (v z))
  exact ((ContinuousLinearMap.toSpanSingletonLIE ℂ H).continuous.comp hv).clm_comp
    ((innerSL ℂ).continuous.comp hv)

theorem atom_integrable : Integrable (atom v) μ :=
  (atom_continuous v hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem covariance_apply (a : H) :
    covariance μ v a=∫ z, atom v z a ∂μ :=
  ContinuousLinearMap.integral_apply (atom_integrable μ v hv) a

theorem covariance_compact : IsCompactOperator (covariance μ v) := by
  let S : Set (H→L[ℂ]H) := {A | IsCompactOperator A}
  have hc : Convex ℝ S := by
    intro a ha b hb r s _ _ _
    change IsCompactOperator a at ha
    change IsCompactOperator b at hb
    change IsCompactOperator (r • a + s • b : H→L[ℂ]H)
    exact (ha.smul r).add (hb.smul s)
  change (∫ z,atom v z ∂μ)∈S
  apply hc.integral_mem isClosed_setOfPred_isCompactOperator _
    (atom_integrable μ v hv)
  apply Filter.Eventually.of_forall
  intro z
  change IsCompactOperator (rankOne ℂ (v z) (v z))
  change IsCompactOperator ((ContinuousLinearMap.toSpanSingleton ℂ (v z) : ℂ→L[ℂ]H) ∘ innerSL ℂ (v z))
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (v z))).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ (v z))

theorem covariance_inner (a b : H) :
    inner ℂ a (covariance μ v b) =
      ∫ z, inner ℂ a (atom v z b) ∂μ := by
  rw [covariance_apply μ v hv]
  exact ((innerSL ℂ a).integral_comp_comm
    ((ContinuousLinearMap.apply ℂ H b).integrable_comp (atom_integrable μ v hv))).symm

theorem covariance_symmetric : (covariance μ v).toLinearMap.IsSymmetric := by
  intro a b
  change inner ℂ (covariance μ v a) b = inner ℂ a (covariance μ v b)
  have hleft : inner ℂ (covariance μ v a) b = ∫ z, inner ℂ (atom v z a) b ∂μ := by
    rw [← inner_conj_symm, covariance_inner μ v hv, ← integral_conj] <;> simp only [inner_conj_symm]
  rw [hleft,covariance_inner μ v hv]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z=>by
    simp only [atom,inner_left_rankOne_apply,inner_right_rankOne_apply])

variable (F : RealFlow X) (U : UnitaryFlow H)

theorem covariance_commute (hinv : ∀ t, MeasurePreserving (F.act t) μ μ)
    (heq : ∀ t z,v (F.act t z)=U.U t (v z)) (t : ℝ) (a : H) :
    covariance μ v (U.U t a)=U.U t (covariance μ v a) := by
  rw [covariance_apply μ v hv,covariance_apply μ v hv,← (U.U t).integral_comp_comm]
  calc
    (∫ z, atom v z (U.U t a) ∂μ) =
        ∫ z, atom v (F.act t z) (U.U t a) ∂μ := by
      symm
      exact (hinv t).integral_comp
        ((F.shift t).measurableEmbedding) (fun z=>atom v z (U.U t a))
    _ = ∫ z, U.U t (atom v z a) ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro z
      simp only [atom,heq,rankOne_apply,LinearIsometry.inner_map_map,map_smul]

/-- Positivity is strict on a difference of two actually realized
observable values. This avoids a faithfulness assumption on covariance. -/
theorem covariance_difference_ne_zero [μ.IsOpenPosMeasure] {x y : X}
    (hxy : v x ≠ v y) : covariance μ v (v x-v y)≠0 := by
  let d := v x-v y
  have hd : d≠0 := sub_ne_zero.mpr hxy
  have hnd : ∃ z : X, inner ℂ (v z) d≠0 := by
    by_contra! h
    apply hd
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    change inner ℂ (v x-v y) d=0
    rw [inner_sub_left,h,h,sub_zero]
  obtain ⟨z,hz⟩ := hnd
  let q : X→ℝ := fun w=>‖inner ℂ (v w) d‖^2
  have hq : Continuous q := (hv.inner continuous_const).norm.pow 2
  have hqp : 0 < ∫ w,q w ∂μ := integral_pos_of_integrable_nonneg_nonzero
    hq (hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun w=>sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
  have hI : inner ℂ d (covariance μ v d) =
      ∫ w, (q w:ℂ) ∂μ := by
    rw [covariance_inner μ v hv]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro w
    change inner ℂ d (rankOne ℂ (v w) (v w) d) = (q w:ℂ)
    rw [inner_right_rankOne_apply,← inner_conj_symm d (v w)]
    simpa [q] using Complex.conj_mul' (inner ℂ (v w) d)
  intro h
  have hzero : (∫ w, q w ∂μ)=0 := by
    have h' : (∫ w, (q w:ℂ) ∂μ)=0 := by rw [←hI,h,inner_zero_right]
    rw [integral_complex_ofReal] at h'
    exact Complex.ofReal_eq_zero.mp h'
  exact hqp.ne' hzero

omit hv
section JointSpectrum

/-- Both real and imaginary symmetric parts, without the common
factor 1/2. Their joint spectrum records the full unitary action. -/
def component (j : ℝ × Bool) : H →ₗ[ℂ] H :=
  if j.2 then Complex.I • ((U.U j.1).toLinearMap-(U.U (-j.1)).toLinearMap)
  else (U.U j.1).toLinearMap+(U.U (-j.1)).toLinearMap

theorem component_symmetric (j : ℝ × Bool) : (component U j).IsSymmetric := by
  rcases j with ⟨t,b⟩
  intro a d
  cases b
  · change inner ℂ (U.U t a+U.U (-t) a) d =
      inner ℂ a (U.U t d+U.U (-t) d)
    rw [inner_add_left,inner_add_right,U.inner_move,U.inner_move,neg_neg,add_comm]
  · change inner ℂ (Complex.I • (U.U t a-U.U (-t) a)) d =
      inner ℂ a (Complex.I • (U.U t d-U.U (-t) d))
    rw [inner_smul_left,inner_sub_left,inner_smul_right,inner_sub_right,
      U.inner_move,U.inner_move,neg_neg]
    simp only [Complex.conj_I] <;> ring

theorem unitary_commute (s t : ℝ) : Commute (U.U s).toLinearMap (U.U t).toLinearMap := by
  show (U.U s).toLinearMap * (U.U t).toLinearMap =
    (U.U t).toLinearMap * (U.U s).toLinearMap
  apply LinearMap.ext
  intro a
  change U.U s (U.U t a)=U.U t (U.U s a)
  rw [←U.add,add_comm, U.add]

theorem component_commute (j k : ℝ × Bool) : Commute (component U j) (component U k) := by
  rcases j with ⟨s,b⟩
  rcases k with ⟨t,c⟩
  cases b <;> cases c <;> simp only [component, Bool.false_eq_true, ite_false, ite_true]
  · exact (unitary_commute U s t |>.add_right (unitary_commute U s (-t))).add_left
      (unitary_commute U (-s) t |>.add_right (unitary_commute U (-s) (-t)))
  · exact ((unitary_commute U s t |>.sub_right (unitary_commute U s (-t))).add_left
      (unitary_commute U (-s) t |>.sub_right (unitary_commute U (-s) (-t)))).smul_right _
  · exact ((unitary_commute U s t |>.add_right (unitary_commute U s (-t))).sub_left
      (unitary_commute U (-s) t |>.add_right (unitary_commute U (-s) (-t)))).smul_left _
  · exact (((unitary_commute U s t |>.sub_right (unitary_commute U s (-t))).sub_left
      (unitary_commute U (-s) t |>.sub_right (unitary_commute U (-s) (-t)))).smul_left _).smul_right _

/-- On each finite-dimensional nonzero covariance eigenspace, the
commuting symmetric components span the space by their joint
eigenspaces. Therefore annihilating every common unitary eigenvector
annihilates each nonzero covariance eigenspace. -/
theorem annihilate_eigenspace (K : H →L[ℂ] H)
    (hK : IsCompactOperator K)
    (hcomm : ∀ t a, K (U.U t a)=U.U t (K a))
    (d : H) (hann : ∀ (w : H) (c : ℝ→ℂ),
      (∀ t,U.U t w=c t • w) → inner ℂ w d=0)
    {eig : ℂ} (heig : eig≠0) :
    d ∈ (eigenspace K.toLinearMap eig)ᗮ := by
  let E := eigenspace K.toLinearMap eig
  letI : FiniteDimensional ℂ E := ContinuousLinearMap.finite_dimensional_eigenspace hK eig heig
  have hu (t : ℝ) (a : H) (ha : a∈E) : U.U t a∈E := by
    have ha' : K a=eig • a := mem_eigenspace_iff.mp ha
    apply mem_eigenspace_iff.mpr
    change K (U.U t a)=eig • U.U t a
    rw [hcomm,ha',map_smul]
  have he (j : ℝ×Bool) (a : H) (ha : a∈E) : component U j a∈E := by
    rcases j with ⟨t,b⟩
    cases b
    · exact E.add_mem (hu t a ha) (hu (-t) a ha)
    · exact E.smul_mem _ (E.sub_mem (hu t a ha) (hu (-t) a ha))
  let A : (ℝ×Bool) → E →ₗ[ℂ] E := fun j=>(component U j).restrict (he j)
  have hAs (j : ℝ×Bool) : (A j).IsSymmetric :=
    fun a b => component_symmetric U j a b
  have hAc : Pairwise (Commute on A) := by
    intro i j _
    show A i * A j = A j * A i
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    change component U i (component U j a)=component U j (component U i a)
    exact LinearMap.congr_fun (component_commute U i j).eq a
  have hspan := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hAs hAc
  let L : E →ₗ[ℂ] ℂ := (innerSL ℂ d).toLinearMap.comp E.subtype
  have hle : (⨆ χ : (ℝ×Bool)→ℂ, ⨅ j, eigenspace (A j) (χ j)) ≤ LinearMap.ker L := by
    apply iSup_le
    intro χ w hw
    have hχ (j : ℝ×Bool) : component U j (w:H)=χ j • (w:H) := by
      have h := mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hw j)
      exact congrArg (fun a : E=>(a:H)) h
    let c : ℝ→ℂ := fun t=>(χ (t,false)-Complex.I*χ (t,true))/2
    have hw' (t : ℝ) : U.U t (w:H)=c t • (w:H) := by
      have h₀ := hχ (t,false)
      have h₁ := hχ (t,true)
      change U.U t (w:H)+U.U (-t) (w:H)=χ (t,false) • (w:H) at h₀
      change Complex.I • (U.U t (w:H)-U.U (-t) (w:H))=χ (t,true) • (w:H) at h₁
      have h₂ : U.U t (w:H)-U.U (-t) (w:H) =
          (-Complex.I*χ (t,true)) • (w:H) := by
        calc
          _ = (-Complex.I) • (Complex.I • (U.U t (w:H)-U.U (-t) (w:H))) := by
            simp [smul_smul,Complex.I_mul_I]
          _ = _ := by rw [h₁,smul_smul]
      change U.U t (w:H)=((χ (t,false)-Complex.I*χ (t,true))/2) • (w:H)
      calc
        _ = (1/2:ℂ) • ((U.U t (w:H)+U.U (-t) (w:H))+
            (U.U t (w:H)-U.U (-t) (w:H))) := by module
        _ = (1/2:ℂ) • (χ (t,false) • (w:H)+(-Complex.I*χ (t,true)) • (w:H)) := by rw [h₀,h₂]
        _ = _ := by module
    have hz := hann (w:H) c hw'
    apply LinearMap.mem_ker.mpr
    change inner ℂ d (w:H)=0
    exact inner_eq_zero_symm.mp hz
  rw [hspan] at hle
  apply (Submodule.mem_orthogonal _ _).mpr
  intro w hw
  have hmem : (⟨w,hw⟩ : E)∈LinearMap.ker L := hle (Submodule.mem_top)
  have hz : inner ℂ d w=0 := LinearMap.mem_ker.mp hmem
  exact inner_eq_zero_symm.mp hz

/-- Spectral separation is exact, including the zero eigenspace.
No positive eigenvalue gap, dimension bound or dense smoothness
hypothesis is required. -/
theorem covariance_kills_difference (K : H →L[ℂ] H)
    (hK : IsCompactOperator K) (hs : K.toLinearMap.IsSymmetric)
    (hcomm : ∀ t a, K (U.U t a)=U.U t (K a))
    (d : H) (hann : ∀ (w : H) (c : ℝ→ℂ),
      (∀ t,U.U t w=c t • w) → inner ℂ w d=0) : K d=0 := by
  have he (eig : ℂ) : K d∈(eigenspace K.toLinearMap eig)ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    have h := mem_eigenspace_iff.mp hw
    change K w=eig • w at h
    have hs' : inner ℂ (K w) d=inner ℂ w (K d) := hs w d
    rw [←hs',h,inner_smul_left]
    by_cases hz : eig=0
    · simp [hz]
    · have hh := (Submodule.mem_orthogonal _ _).mp
        (annihilate_eigenspace U K hK hcomm d hann hz) w hw
      simp [hh]
  have hmem : K d ∈ (⨆ eig : ℂ,eigenspace K.toLinearMap eig)ᗮ := by
    rw [←Submodule.iInf_orthogonal]
    exact (Submodule.mem_iInf _).mpr he
  rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hK hs] at hmem
  exact (Submodule.mem_bot ℂ).mp hmem

end JointSpectrum

include hv

/-- The unitary observable has the same value at any pair indistinguished
by all continuous real-frequency phases. -/
theorem observable_eq_of_same [μ.IsOpenPosMeasure]
    (hmin : F.Minimal) (hinv : ∀ t,MeasurePreserving (F.act t) μ μ)
    (heq : ∀ t z,v (F.act t z)=U.U t (v z)) {x y : X}
    (hxy : SameEigenphases F x y) : v x=v y := by
  by_contra hn
  have ha := covariance_difference_ne_zero μ v hv hn
  apply ha
  apply covariance_kills_difference U _ (covariance_compact μ v hv)
    (covariance_symmetric μ v hv) (covariance_commute μ v hv F U hinv heq)
  intro w c hw
  rw [inner_sub_right,coefficient_eq_of_same U F hmin v hv heq hxy w c hw,sub_self]

end
end Psc.C4Covariance

-- C4PhaseDetection

/-!
Regional proximality is detected by continuous period-one real-frequency
eigenphases on a minimal compact Hausdorff real flow.  This is the
general topological-dynamics theorem, prior to any substitution input.
-/
namespace Psc.C4PhaseDetection
open Function Set Filter Topology MeasureTheory
open Psc.C4InvariantFlow Psc.C4RegionalKernel Psc.C4Eigencharacter Psc.C4Covariance
noncomputable section

theorem detects {X : Type*} [UniformSpace X] [CompactSpace X] [T2Space X]
    (F : RealFlow X) (hmin : F.Minimal) {x y : X}
    (hxy : SameEigenphases F x y) : RegionallyClose F.act x y := by
  classical
  by_contra hn
  obtain ⟨R,hR,_,hrel,V,hV,hyV,hVy,hVx⟩ := open_relation_of_not_close F hn
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ,hprob,hreg,hinv⟩ := exists_invariant_probability F x
  letI := hprob
  letI := hreg
  letI := full_support F μ hmin hinv
  let U : UnitaryFlow (Lp ℂ 2 μ) :=
    ⟨representation F μ hinv,rep_zero F μ hinv,rep_add F μ hinv⟩
  have hc := observable_continuous μ hR (mass_constant F μ hmin hinv hR hrel)
  have he : ∀ t z,observable μ hR (F.act t z)=U.U t (observable μ hR z) :=
    observable_equivariant F μ hinv hR hrel
  exact observable_ne_of_open_witness μ hR hV ⟨y,hyV⟩ hVy hVx
    (observable_eq_of_same μ (observable μ hR) hc F U hmin hinv he hxy)

end
end Psc.C4PhaseDetection

-- C4PhaseDetectionControls

namespace Psc.C4PhaseDetectionControls
open Set MeasureTheory
open scoped ENNReal symmDiff

/-- A distinction at just one point can disappear in L². Thus the open
neighbourhood in the regional-kernel construction may not be weakened
to rejection of a single ordered pair. -/
theorem null_singleton_invisible {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (x : X) (hms : MeasurableSet ({x} : Set X))
    (hn : μ ({x} : Set X)=0) :
    indicatorConstLp (E:=ℂ) 2 hms (by rw [hn]; exact ENNReal.zero_ne_top) 1 =
      indicatorConstLp (E:=ℂ) 2 MeasurableSet.empty (by simp : μ ∅ ≠ ∞) 1 := by
  apply (indicatorConstLp_inj hms _ MeasurableSet.empty _ (one_ne_zero : (1:ℂ)≠0)).mpr
  apply measure_symmDiff_eq_zero_iff.mp
  simp [hn]

/-- A repeated value gives a zero tested difference, even if the
covariance is nonzero. Strict positivity is never asserted in this case. -/
theorem equal_values_zero {X H : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (μ : Measure X) [IsProbabilityMeasure μ]
    (v : X→H) {x y : X} (h : v x=v y) :
    Psc.C4Covariance.covariance μ v (v x-v y)=0 := by
  rw [h,sub_self,map_zero]

end Psc.C4PhaseDetectionControls
