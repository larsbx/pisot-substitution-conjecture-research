/- Candidate Borel and invariant probability transport. The native Borel
   instances here are local, not a global instance change or a spectral claim. -/
import PaperLibNativeP02

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace Psc.ExternalP02
open Function MeasureTheory
open scoped PaperLib.Pisot.Native
open PaperLib.Pisot.Native (AlphabetSize)
open Psc.PeriodicPartnerHull (LengthSubst)
open Psc.PeriodicPartnerLocalTopology (LocalHull)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- Borel inverse transport and exact conjugation of pushforward measures. -/
theorem invariant_map (E : X ≃ₜ Y) {f : X → X} {g : Y → Y}
    (hg : Measurable g) (hc : ∀ x, E (f x) = g (E x))
    {μ : Measure X} (h : MeasurePreserving f μ μ) :
    MeasurePreserving g (μ.map E) (μ.map E) := by
  refine ⟨hg,?_⟩
  have he : g ∘ E = E ∘ f := funext fun x => (hc x).symm
  rw [Measure.map_map hg E.continuous.measurable, he,
    ← Measure.map_map E.continuous.measurable h.measurable, h.map_eq]

theorem map_roundtrip (E : X ≃ₜ Y) (μ : Measure X) :
    (μ.map E).map E.symm = μ := by
  rw [Measure.map_map E.symm.continuous.measurable E.continuous.measurable]
  have he : E.symm ∘ E = id := funext E.symm_apply_apply
  rw [he, Measure.map_id]

theorem probability_map (E : X ≃ₜ Y) (μ : Measure X) (h : IsProbabilityMeasure μ) :
    IsProbabilityMeasure (μ.map E) := by
  letI := h
  constructor
  rw [Measure.map_apply E.continuous.measurable MeasurableSet.univ]
  simp

theorem inverse_intertwines (E : X ≃ₜ Y) {f : X → X} {g : Y → Y}
    (hc : ∀ x, E (f x) = g (E x)) (y : Y) :
    E.symm (g y) = f (E.symm y) := by
  apply E.injective
  rw [Homeomorph.apply_symm_apply,hc,Homeomorph.apply_symm_apply]

section Actual
variable {n : ℕ} [AlphabetSize n] (S : LengthSubst (Fin n))

local instance : MeasurableSpace (Psc.GenericSymbolicLanguage.SymbolicHull S) := borel _
local instance : BorelSpace (Psc.GenericSymbolicLanguage.SymbolicHull S) := ⟨rfl⟩
local instance : MeasurableSpace (LocalHull S) := borel _
local instance : BorelSpace (LocalHull S) := ⟨rfl⟩

noncomputable def shiftMeasurableEquiv :
    Psc.GenericSymbolicLanguage.SymbolicHull S ≃ᵐ PaperLib.Pisot.Native.Subshift S.σ :=
  (legalShiftHomeomorph S).toMeasurableEquiv

variable (hβ : 1 < S.β) {e : ℕ} (hp : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)

noncomputable def hullMeasurableEquiv : PaperLib.Pisot.Native.Suspension S.σ S.ℓ ≃ᵐ LocalHull S :=
  (suspensionHomeomorph S hβ hp).toMeasurableEquiv

def NativeShiftInvariant (μ : Measure (Psc.GenericSymbolicLanguage.SymbolicHull S)) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving Psc.GenericSymbolicLanguage.shift μ μ

def NativeFlowInvariant (μ : Measure (LocalHull S)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ t : ℝ, MeasurePreserving (Psc.PeriodicPartnerLocalTopology.translate S t) μ μ

/-- Push forward in both directions; recover the original measure exactly. -/
theorem shift_invariant_transport (μ : Measure (Psc.GenericSymbolicLanguage.SymbolicHull S)) :
    NativeShiftInvariant S μ ↔ PaperLib.Pisot.Native.ShiftInvariantProbability S.σ
      (μ.map (legalShiftHomeomorph S)) := by
  let E := legalShiftHomeomorph S
  constructor
  · rintro ⟨hprob,h⟩
    exact ⟨probability_map E μ hprob, invariant_map E
      (PaperLib.Pisot.Native.measurable_shiftBy S.σ 1) (shift_equivariant S) h⟩
  · rintro ⟨hprob,h⟩
    have hr := map_roundtrip E μ
    refine ⟨?_,?_⟩
    · rw [← hr]
      exact probability_map E.symm _ hprob
    · rw [← hr]
      exact invariant_map E.symm Psc.GenericSymbolicLanguage.continuous_shift.measurable
        (inverse_intertwines E (shift_equivariant S)) h

theorem flow_invariant_transport (μ : Measure (PaperLib.Pisot.Native.Suspension S.σ S.ℓ)) :
    PaperLib.Pisot.Native.FlowInvariantProbability S.σ S.ℓ μ ↔
      NativeFlowInvariant S (μ.map (suspensionHomeomorph S hβ hp)) := by
  let E := suspensionHomeomorph S hβ hp
  constructor
  · rintro ⟨hprob,h⟩
    refine ⟨probability_map E μ hprob,fun t => ?_⟩
    have hg : Continuous (Psc.PeriodicPartnerLocalTopology.translate S t) :=
      (Psc.PeriodicPartnerLocalTopology.continuous_translate S).comp (continuous_const.prodMk continuous_id)
    exact invariant_map E hg.measurable (suspension_time_equivariant S hβ hp t) (h t)
  · rintro ⟨hprob,h⟩
    have hr := map_roundtrip E μ
    refine ⟨?_,fun t => ?_⟩
    · rw [← hr]
      exact probability_map E.symm _ hprob
    · rw [← hr]
      exact invariant_map E.symm (PaperLib.Pisot.Native.measurable_translate S.σ S.ℓ t)
        (inverse_intertwines E (suspension_time_equivariant S hβ hp t)) (h t)

end Actual
end Psc.ExternalP02

#print axioms Psc.ExternalP02.invariant_map
#print axioms Psc.ExternalP02.map_roundtrip
#print axioms Psc.ExternalP02.probability_map
#print axioms Psc.ExternalP02.inverse_intertwines
#print axioms Psc.ExternalP02.shiftMeasurableEquiv
#print axioms Psc.ExternalP02.hullMeasurableEquiv
#print axioms Psc.ExternalP02.shift_invariant_transport
#print axioms Psc.ExternalP02.flow_invariant_transport
