import C4CircleClass

namespace Psc.C4CircleKernel
open Function Set Filter Topology
open Psc.H4Cech Psc.H4Cech.Cover
open Psc.C4CircleCharts Psc.C4CircleCocycle Psc.C4CircleClass
variable {X : Type*} [TopologicalSpace X]

/-- The zero represented rational cocycle is a rational coboundary on a
genuine finite refinement. Floors of the vertex values preserve every
integer overlap difference, giving integral corrections. -/
theorem lift_of_zero_class {z : C(X,PhaseCircle)} {b : ℝ}
    (D : LiftData z b) (hb : b+b≤1) (hz : liftClass D hb=0) :
    ∃ φ : C(X,ℝ), ∀ x, z x = (φ x : PhaseCircle) := by
  classical
  let q : D.cover.H1 := Submodule.Quotient.mk (cocycle D hb)
  have hzero : includeCover D.cover q=0 := hz
  obtain ⟨V,hV,hq⟩ := Module.DirectLimit.of.zero_exact hzero
  let r : Over D.cover V id := hV.some
  have hq' : pullH1 r q=0 := hq
  rw [show q = Submodule.Quotient.mk (cocycle D hb) from rfl,pullH1_mk] at hq'
  have hco : pullZ1 r (cocycle D hb) ∈ LinearMap.range V.delta :=
    (Submodule.Quotient.mk_eq_zero (LinearMap.range V.delta)).mp hq'
  obtain ⟨c,hc⟩ := hco
  let E := refineLift D V r
  have hδ : V.delta c = cocycle E hb := hc.trans (cocycle_refine D hb V r).symm
  let k : Fin V.n → ℤ := fun i => ⌊c i⌋
  have hdiff (i j : Fin V.n) (x : X) (hi : x ∈ V.sets i) (hj : x ∈ V.sets j) :
      E.lift j x-E.lift i x=(k j:ℝ)-(k i:ℝ) := by
    have h := congrArg (fun z : V.Z1 => z.val i j) hδ
    change V.mask (fun i j => c j-c i) i j = (transition E i j:ℚ) at h
    simp only [mask,ite_eq_left (show V.overlap i j from ⟨x,hi,hj⟩)] at h
    have he : c j = c i + (transition E i j:ℚ) := by linarith
    have hk : k j = k i + transition E i j := by
      dsimp [k]
      rw [he,Int.floor_add_intCast]
    have ht := transition_real E hb i j x hi hj
    rw [hk,Int.cast_add]
    linarith
  let ind (x : X) : Fin V.n := (V.covers x).choose
  have hind (x : X) : x ∈ V.sets (ind x) := (V.covers x).choose_spec
  let φ : X → ℝ := fun x => E.lift (ind x) x-(k (ind x):ℝ)
  have heq (i : Fin V.n) (x : X) (hx : x ∈ V.sets i) :
      φ x=E.lift i x-(k i:ℝ) := by
    dsimp [φ]
    linarith [hdiff i (ind x) x hx (hind x)]
  have hcont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro x
    let i := ind x
    have hx : x ∈ V.sets i := hind x
    have hn : V.sets i ∈ 𝓝 x := (V.isOpen i).mem_nhds hx
    have hl : ContinuousAt (fun y => E.lift i y-(k i:ℝ)) x :=
      (((E.cont i).sub continuousOn_const) x hx).continuousAt hn
    apply hl.congr
    filter_upwards [hn] with y hy
    exact (heq i y hy).symm
  refine ⟨⟨φ,hcont⟩,fun x => ?_⟩
  change z x = ((E.lift (ind x) x-(k (ind x):ℝ):ℝ):PhaseCircle)
  rw [AddCircle.coe_sub,E.phase _ _ (hind x)]
  have hk0 : ((k (ind x):ℝ):PhaseCircle)=0 := by
    exact (AddCircle.coe_eq_zero_iff (p:=(1:ℝ))).mpr
      ⟨k (ind x),by simp [zsmul_eq_mul]⟩
  rw [show ((k (ind x):ℝ):PhaseCircle)=0 from hk0,sub_zero]

/-- The rational class map has the actual zero-class real-lift property.
No assertion of integral cohomology comparison or saturation is needed. -/
theorem phaseClass_kernelLift [CompactSpace X] (z : C(X,PhaseCircle))
    (hz : phaseClass z=0) : ∃ φ : C(X,ℝ), ∀ x, z x=(φ x:PhaseCircle) := by
  change liftClass (exists_lift_data z).some (by norm_num)=0 at hz
  exact lift_of_zero_class _ _ hz

/-- Conversely, a global real lift has zero actual rational Čech class.
A finite small-oscillation cover of the lift has identically zero transitions. -/
theorem phaseClass_zero_of_lift [CompactSpace X] (z : C(X,PhaseCircle))
    (φ : C(X,ℝ)) (hφ : ∀ x, z x=(φ x:PhaseCircle)) : phaseClass z=0 := by
  classical
  let U (x : X) := φ ⁻¹' Metric.ball (φ x) (1/16:ℝ)
  have hU (x : X) : IsOpen (U x) := Metric.isOpen_ball.preimage φ.continuous
  have hcover : (univ:Set X) ⊆ ⋃ x, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨x,Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (by simp : Fintype.card s = s.card)).symm
  let C : Cover X :=
    {n := s.card,sets := fun i => U (e i).1,isOpen := fun i => hU (e i).1,
      covers := by
        intro x
        obtain ⟨y,hy⟩ := mem_iUnion.mp (hs (mem_univ x))
        obtain ⟨hys,hxy⟩ := mem_iUnion.mp hy
        exact ⟨e.symm ⟨y,hys⟩,by simpa using hxy⟩}
  let D : LiftData z (1/4:ℝ) :=
    {cover := C,lift := fun _ x => φ x,cont := fun _ => φ.continuous.continuousOn,
      phase := fun _ x _ => (hφ x).symm,
      osc := by
        intro i x y hx hy
        have hx' : dist (φ x) (φ (e i).1) < (1/16:ℝ) := hx
        have hy' : dist (φ y) (φ (e i).1) < (1/16:ℝ) := hy
        have hh := dist_triangle (φ x) (φ (e i).1) (φ y)
        rw [dist_comm (φ (e i).1) (φ y)] at hh
        rw [← Real.dist_eq]
        linarith}
  change liftClass (exists_lift_data z).some (by norm_num)=0
  rw [liftClass_choice D (exists_lift_data z).some (by norm_num) (by norm_num) (by norm_num)]
  have hz : cocycle D (by norm_num)=0 := by
    apply Subtype.ext
    funext i j
    by_cases h : D.cover.overlap i j
    · obtain ⟨x,hi,hj⟩ := h
      apply Rat.cast_injective (α:=ℝ)
      have h := cocycle_real D (by norm_num) i j x hi hj
      change ((cocycle D (by norm_num)).val i j:ℝ)=φ x-φ x at h
      simp at h
      simpa using h
    · exact off_overlap _ _ _ h
  unfold liftClass
  rw [hz]
  exact map_zero _

theorem phaseClass_zero_iff_lift [CompactSpace X] (z : C(X,PhaseCircle)) :
    phaseClass z=0 ↔ ∃ φ : C(X,ℝ), ∀ x, z x=(φ x:PhaseCircle) :=
  ⟨phaseClass_kernelLift z,fun ⟨φ,hφ⟩ => phaseClass_zero_of_lift z φ hφ⟩

end Psc.C4CircleKernel
