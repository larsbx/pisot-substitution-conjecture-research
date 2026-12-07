import C4CircleCocycle

namespace Psc.C4CircleClass
open Function Set Filter Topology
open Psc.H4Cech Psc.H4Cech.Cover
open Psc.C4CircleCharts Psc.C4CircleCocycle
variable {X : Type*} [TopologicalSpace X]

/-- The difference between lifts on a common refinement is an integer
0-cochain, independent of the point used to read it. -/
noncomputable def comparison {z : C(X,PhaseCircle)} {b c : ℝ}
    (D : LiftData z b) (E : LiftData z c) (V : Cover X)
    (r : Over D.cover V id) (s : Over E.cover V id)
    (i : Fin V.n) : ℤ := by
  classical
  exact if h : (V.sets i).Nonempty then
    ⌊E.lift (s.index i) h.choose-D.lift (r.index i) h.choose⌋ else 0

theorem comparison_real {z : C(X,PhaseCircle)} {b c : ℝ}
    (D : LiftData z b) (E : LiftData z c) (hbc : b+c≤1) (V : Cover X)
    (r : Over D.cover V id) (s : Over E.cover V id)
    (i : Fin V.n) (x : X) (hx : x ∈ V.sets i) :
    (comparison D E V r s i:ℝ)=E.lift (s.index i) x-D.lift (r.index i) x := by
  classical
  have h : (V.sets i).Nonempty := ⟨x,hx⟩
  unfold comparison
  rw [dite_eq_left h]
  rw [difference_constant D E hbc (r.index i) (s.index i) x h.choose
    (r.maps i x hx) (s.maps i x hx) (r.maps i _ h.choose_spec) (s.maps i _ h.choose_spec)]
  obtain ⟨n,hn⟩ := integral_difference
    ((E.phase _ _ (s.maps i _ h.choose_spec)).trans
      (D.phase _ _ (r.maps i _ h.choose_spec)).symm)
  change E.lift (s.index i) h.choose-D.lift (r.index i) h.choose = (n:ℝ) at hn
  rw [hn,Int.floor_intCast]

/-- The additive class does not depend on the finite local lifts or their
indexing. This is the actual finite-cover Čech comparison. -/
theorem liftClass_choice {z : C(X,PhaseCircle)} {b c : ℝ}
    (D : LiftData z b) (E : LiftData z c)
    (hb : b+b≤1) (hc : c+c≤1) (hbc : b+c≤1) :
    liftClass E hc = liftClass D hb := by
  let V := common D.cover E.cover
  let r := commonLeft D.cover E.cover
  let s := commonRight D.cover E.cover
  unfold liftClass
  rw [← include_refine s,← include_refine r,pullH1_mk,pullH1_mk]
  apply congrArg (includeCover V)
  rw [Submodule.Quotient.eq]
  refine ⟨fun i => (comparison D E V r s i:ℚ),?_⟩
  apply Subtype.ext
  funext i j
  by_cases h : V.overlap i j
  · obtain ⟨x,hi,hj⟩ := h
    have hov : V.overlap i j := ⟨x,hi,hj⟩
    have h1 := comparison_real D E hbc V r s i x hi
    have h2 := comparison_real D E hbc V r s j x hj
    have hD := cocycle_real D hb (r.index i) (r.index j) x
      (r.maps _ _ hi) (r.maps _ _ hj)
    have hE := cocycle_real E hc (s.index i) (s.index j) x
      (s.maps _ _ hi) (s.maps _ _ hj)
    change V.mask (fun i j => (comparison D E V r s j:ℚ)-(comparison D E V r s i:ℚ)) i j =
      V.mask (fun i j => (cocycle E hc).val (s.index i) (s.index j)) i j-
      V.mask (fun i j => (cocycle D hb).val (r.index i) (r.index j)) i j
    simp only [mask,ite_eq_left hov]
    apply Rat.cast_injective (α:=ℝ)
    push_cast
    linarith
  · change V.mask (fun i j => (comparison D E V r s j:ℚ)-(comparison D E V r s i:ℚ)) i j =
      V.mask (fun i j => (cocycle E hc).val (s.index i) (s.index j)) i j-
      V.mask (fun i j => (cocycle D hb).val (r.index i) (r.index j)) i j
    simp [mask,h]

/-- On a common refinement, sums of phases are lifted by sums of real
lifts. Their oscillations add. -/
def sumLift {z w : C(X,PhaseCircle)} {b c : ℝ}
    (D : LiftData z b) (E : LiftData w c) : LiftData (z+w) (b+c) where
  cover := common D.cover E.cover
  lift i x := D.lift (finProdFinEquiv.symm i).1 x +
    E.lift (finProdFinEquiv.symm i).2 x
  cont i := ((D.cont _).mono (fun _ hx => hx.1)).add ((E.cont _).mono (fun _ hx => hx.2))
  phase i x hx := by
    rw [AddCircle.coe_add,D.phase _ _ hx.1,E.phase _ _ hx.2]
    rfl
  osc i x y hx hy := by
    have hD := abs_lt.mp (D.osc _ _ _ hx.1 hy.1)
    have hE := abs_lt.mp (E.osc _ _ _ hx.2 hy.2)
    exact abs_lt.mpr ⟨by linarith [hD.1,hE.1],by linarith [hD.2,hE.2]⟩

theorem liftClass_sum {z w : C(X,PhaseCircle)} {b c : ℝ}
    (D : LiftData z b) (E : LiftData w c)
    (hb : b+b≤1) (hc : c+c≤1) (hbc : (b+c)+(b+c)≤1) :
    liftClass (sumLift D E) hbc = liftClass D hb + liftClass E hc := by
  let V := common D.cover E.cover
  let r := commonLeft D.cover E.cover
  let s := commonRight D.cover E.cover
  have he : cocycle (sumLift D E) hbc =
      pullZ1 r (cocycle D hb)+pullZ1 s (cocycle E hc) := by
    apply Subtype.ext
    funext i j
    by_cases h : V.overlap i j
    · obtain ⟨x,hi,hj⟩ := h
      have hov : V.overlap i j := ⟨x,hi,hj⟩
      have h1 := cocycle_real (sumLift D E) hbc i j x hi hj
      have hD := cocycle_real D hb (r.index i) (r.index j) x hi.1 hj.1
      have hE := cocycle_real E hc (s.index i) (s.index j) x hi.2 hj.2
      change (cocycle (sumLift D E) hbc).val i j =
        V.mask (fun i j => (cocycle D hb).val (r.index i) (r.index j)) i j+
        V.mask (fun i j => (cocycle E hc).val (s.index i) (s.index j)) i j
      simp only [mask,ite_eq_left hov]
      apply Rat.cast_injective (α:=ℝ)
      push_cast
      change ((cocycle (sumLift D E) hbc).val i j : ℝ) =
        D.lift (r.index j) x + E.lift (s.index j) x -
        (D.lift (r.index i) x + E.lift (s.index i) x) at h1
      linarith
    · change (cocycle (sumLift D E) hbc).val i j =
        V.mask (fun i j => (cocycle D hb).val (r.index i) (r.index j)) i j+
        V.mask (fun i j => (cocycle E hc).val (s.index i) (s.index j)) i j
      rw [off_overlap (cocycle (sumLift D E) hbc) i j h]
      simp [mask,h]
  unfold liftClass
  rw [← include_refine r,← include_refine s,pullH1_mk,pullH1_mk,he]
  change includeCover V (Submodule.Quotient.mk (pullZ1 r (cocycle D hb)+pullZ1 s (cocycle E hc))) = _
  rw [Submodule.Quotient.mk_add,map_add]

/-- The circle class in the exact rational Čech H¹ model used for H4. -/
noncomputable def phaseClass [CompactSpace X] : C(X,PhaseCircle) →+ CechH1 X := by
  classical
  let D := fun z : C(X,PhaseCircle) => (exists_lift_data z).some
  refine {toFun := fun z => liftClass (D z) (by norm_num),map_zero' := ?_,map_add' := ?_}
  · let Z : LiftData (0:C(X,PhaseCircle)) (1/4:ℝ) :=
      {cover := trivial X,lift := fun _ _ => 0,cont := fun _ => continuous_const.continuousOn,
       phase := by intros; rfl,osc := by intros; norm_num}
    rw [liftClass_choice Z (D 0) (by norm_num) (by norm_num) (by norm_num)]
    have hz : cocycle Z (by norm_num) = 0 := by
      apply Subtype.ext
      funext i j
      by_cases h : Z.cover.overlap i j
      · obtain ⟨x,hi,hj⟩ := h
        apply Rat.cast_injective (α:=ℝ)
        simpa [Z] using cocycle_real Z (by norm_num) i j x hi hj
      · exact off_overlap _ _ _ h
    unfold liftClass
    rw [hz]
    exact map_zero _
  · intro z w
    rw [liftClass_choice (sumLift (D z) (D w)) (D (z+w)) (by norm_num)
      (by norm_num) (by norm_num)]
    exact liftClass_sum (D z) (D w) (by norm_num) (by norm_num) (by norm_num)

end Psc.C4CircleClass
