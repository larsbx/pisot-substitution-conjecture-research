import C4CircleRepresentation

namespace Psc.C4StackCechInjection
open Function Set Topology
open Psc.H4Cech Psc.H4Cech.Cover
open Psc.C4CircleCharts Psc.C4CircleClass Psc.C4CircleNaturality
open Psc.C4CircleRepresentation
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Reflection of zero for circle-represented classes implies full
injectivity of rational Čech pullback, using the positive integer
multiple of each arbitrary rational class. -/
theorem pullCech_injective_of_circle_reflection [CompactSpace X]
    [CompactSpace Y] [T2Space Y] (f : C(X,Y))
    (h : ∀ z : C(Y,PhaseCircle), phaseClass (z.comp f) = 0 → phaseClass z = 0) :
    Injective (pullCech f f.continuous) := by
  have hzero (a : CechH1 Y) (ha : pullCech f f.continuous a = 0) : a = 0 := by
    obtain ⟨m,hm,z,hz⟩ := rational_class_represented a
    have hp : phaseClass (z.comp f) = 0 := by
      rw [phaseClass_natural,hz,map_smul,ha,smul_zero]
    have hma : (m:ℚ) • a = 0 := hz.symm.trans (h z hp)
    have hmn : (m:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    exact (smul_eq_zero.mp hma).resolve_left hmn
  letI : AddCommGroup (CechH1 Y) := Module.DirectLimit.addCommGroup (fun U : Cover Y => U.H1) step
  letI : AddCommGroup (CechH1 X) := Module.DirectLimit.addCommGroup (fun U : Cover X => U.H1) step
  intro a b hab
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub,hab,sub_self]

open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.C4StackRelation Psc.C4StackLiftDescent

/-- The actual ordinary-to-stack quotient induces an injection on
rational degree-one Čech cohomology. No no-small-shift bound, graph
realization, spectral detection premise or chosen circle representative
is assumed. Recognition and primitive expansion are explicit. -/
theorem stack_pullCech_injective {S : LengthSubst (Fin 3)}
    (P : PisotData S) (hR : Bijective (inflateH (S := S)))
    (hβ : 1<S.β) {e : ℕ} (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e) :
    Injective (pullCech (stackProjection P hR) (stackProjection P hR).continuous) := by
  letI : CompactSpace (LocalHull S) := Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  letI : CompactSpace (StackHull P hR) := stackCompact P hR
  letI : T2Space (StackHull P hR) := stackHausdorff P hR hβ
  exact pullCech_injective_of_circle_reflection (stackProjection P hR)
    (stack_phaseClass_zero_reflect P hR hβ hprim)

end Psc.C4StackCechInjection
