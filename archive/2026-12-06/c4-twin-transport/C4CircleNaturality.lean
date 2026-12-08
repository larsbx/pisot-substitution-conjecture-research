import C4StackLiftDescent

namespace Psc.C4CircleNaturality
open Function Set Topology
open Psc.H4Cech Psc.H4Cech.Cover
open Psc.C4CircleCharts Psc.C4CircleCocycle Psc.C4CircleClass
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem phaseClass_eq_liftClass [CompactSpace X] {z : C(X,PhaseCircle)}
    (D : LiftData z (1/4:ℝ)) :
    phaseClass z = liftClass D (by norm_num) := by
  change liftClass (exists_lift_data z).some (by norm_num) = _
  exact liftClass_choice D (exists_lift_data z).some (by norm_num) (by norm_num) (by norm_num)

def pullLift {z : C(Y,PhaseCircle)} {b : ℝ} (D : LiftData z b) (f : C(X,Y)) :
    LiftData (z.comp f) b where
  cover := D.cover.preimage f f.continuous
  lift i x := D.lift i (f x)
  cont i := (D.cont i).comp f.continuous.continuousOn (fun _ h => h)
  phase i x hx := D.phase i (f x) hx
  osc i x y hx hy := D.osc i (f x) (f y) hx hy

theorem cocycle_pull {z : C(Y,PhaseCircle)} {b : ℝ} (D : LiftData z b)
    (hb : b+b≤1) (f : C(X,Y)) :
    cocycle (pullLift D f) hb =
      pullZ1 (D.cover.preimageOver f f.continuous) (cocycle D hb) := by
  apply Subtype.ext
  funext i j
  by_cases h : (pullLift D f).cover.overlap i j
  · obtain ⟨x,hi,hj⟩ := h
    have he := (cocycle_real (pullLift D f) hb i j x hi hj).trans
      (cocycle_real D hb i j (f x) hi hj).symm
    have hq := Rat.cast_injective (α:=ℝ) he
    change _ = (D.cover.preimage f f.continuous).mask (fun i j => (cocycle D hb).val i j) i j
    simpa [mask,show (D.cover.preimage f f.continuous).overlap i j from ⟨x,hi,hj⟩] using hq
  · exact (off_overlap (cocycle (pullLift D f) hb) i j h).trans
      (off_overlap (pullZ1 (D.cover.preimageOver f f.continuous) (cocycle D hb)) i j h).symm

theorem phaseClass_natural [CompactSpace X] [CompactSpace Y]
    (z : C(Y,PhaseCircle)) (f : C(X,Y)) :
    phaseClass (z.comp f) = pullCech f f.continuous (phaseClass z) := by
  let D := (exists_lift_data z).some
  rw [phaseClass_eq_liftClass (pullLift D f),phaseClass_eq_liftClass D]
  unfold liftClass
  rw [pullCech_include,pullH1_mk,cocycle_pull]
  rfl
end Psc.C4CircleNaturality
