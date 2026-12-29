import ReflectedCertificate
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

namespace Psc.GenericReflection
open Psc.GenericCoincidence

theorem horner_continuous (p : Poly) : Continuous (fun x : ℝ => horner x p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)


theorem fieldOK_root (f : FieldInput) (h : fieldOK f = true) : ∃ x, Root f x := by
  have hf := of_decide_eq_true h
  obtain ⟨hl,hhi,_,_,hs⟩ := hf
  have hle : (f.lo:ℝ) ≤ (f.hi:ℝ) := by exact_mod_cast hhi
  have h1 : (1:ℝ) < (f.lo:ℝ) := by exact_mod_cast hl
  have hc : ContinuousOn (fun x : ℝ => horner x f.modulus) (Set.Icc (f.lo:ℝ) (f.hi:ℝ)) := (horner_continuous f.modulus).continuousOn
  have hz : ∃ x ∈ Set.Icc (f.lo:ℝ) (f.hi:ℝ), horner x f.modulus = 0 := by
    rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply intermediate_value_Icc hle hc
      constructor
      · rw [← evalQ_cast]; exact_mod_cast ha
      · rw [← evalQ_cast]; exact_mod_cast hb
    · apply intermediate_value_Icc' hle hc
      constructor
      · rw [← evalQ_cast]; exact_mod_cast ha
      · rw [← evalQ_cast]; exact_mod_cast hb
  obtain ⟨x,hx,he⟩ := hz
  exact ⟨x, h1.trans_le hx.1, hx.1,hx.2,he⟩


theorem inputOK_root (a : Input) (h : inputOK a = true) : ∃ x, Root a.ctx.field x := by
  simp only [inputOK,contextOK,Bool.and_eq_true] at h
  exact fieldOK_root _ h.1.1.1.1.1.1


#print axioms fieldOK_root
#print axioms inputOK_root
end Psc.GenericReflection
