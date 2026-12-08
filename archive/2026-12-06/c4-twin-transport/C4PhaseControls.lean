import C4ActualRankWall

namespace Psc.C4PhaseControls
open Function Set
open Psc.C4CircleCharts Psc.C4CircleClass Psc.C4CircleKernel
open Psc.C4EigenphaseSaturation Psc.C4PhaseClassRank
open Psc.H4Cech Psc.H4Cech.Cover

/-- The identity winding on the actual circle has a nonzero class in this
finite-cover rational Čech construction. This refuses a constant-zero
or otherwise degenerate phase-class implementation. -/
theorem identity_circle_nonzero :
    letI : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
    phaseClass (ContinuousMap.id PhaseCircle) ≠ 0 := by
  let : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
  intro h
  obtain ⟨φ,hφ⟩ := phaseClass_kernelLift (ContinuousMap.id PhaseCircle) h
  have he : Eigenphase (fun t (x:PhaseCircle) => x+(t:PhaseCircle))
      (id : PhaseCircle → PhaseCircle) 1 := by
    intro t x
    simp
  have hν := frequency_zero_of_real_lift
    (fun t (x:PhaseCircle) => x+(t:PhaseCircle)) (by intro x; simp)
    (fun x => continuous_const.add (AddCircle.continuous_mk' (1:ℝ)))
    id 1 he φ hφ
  norm_num at hν

/-- A constant chart has no winding. -/
theorem constant_circle_zero {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (a : ℝ) : phaseClass (ContinuousMap.const X (a:PhaseCircle)) = 0 :=
  phaseClass_zero_of_lift _ (ContinuousMap.const X a) (fun _ => rfl)

end Psc.C4PhaseControls
