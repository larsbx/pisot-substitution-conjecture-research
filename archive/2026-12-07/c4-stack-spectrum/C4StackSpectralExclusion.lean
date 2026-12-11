/- Source-bound endpoint for the next graded word-rigidity obligation. -/
import C4ActualStackSpectrum
import C4TensorSpectrum
import PscVerif.PeriodicPartnerGradedLift

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Psc.C4StackSpectralExclusion

open Function Polynomial Matrix Module
open Psc.C4ActualStackSpectrum Psc.C4TensorSpectrum
open Psc.C4StackBindingEndpoint Psc.C4ActualEigenphases
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.PeriodicPartnerStackWordRigidity

/-- Coprimality and Cayley–Hamilton give a left inverse for the
evaluation of the edge characteristic polynomial on the target. -/
theorem eval_injective_of_coprime {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (D : Module.End ℚ V) (p : ℚ[X])
    (h : IsCoprime p D.charpoly) : Injective (aeval D p) := by
  obtain ⟨a,b,hab⟩ := h
  have hh := congrArg (aeval D) hab
  rw [map_add,map_mul,map_mul,LinearMap.aeval_self_charpoly,mul_zero,add_zero,map_one] at hh
  refine (show LeftInverse (aeval D a) (aeval D p) from fun x => ?_).injective
  change (aeval D a * aeval D p) x=x
  rw [hh]
  rfl

variable {S : LengthSubst (Fin 3)} {P : PisotData S}
  {hR : Bijective (inflateH (S:=S))} {hβ : 1<S.β}
  {e : ℕ} {hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e}

noncomputable def degreeOp (S : LengthSubst (Fin 3)) (d : ℕ) :
    Module.End ℚ (TensorIndex d → ℚ) := (tensorPower (incidenceQ S) d).toLin'

/-- The raw-letter case requires no dynamical stack premise. -/
theorem raw_tensor_coprime
    (hi : Irreducible (incidenceQ S).charpoly)
    (hn : 1 < |(incidenceQ S).det|) (d : ℕ) (hd : 2≤d) :
    IsCoprime (incidenceQ S).charpoly (degreeOp S d).charpoly := by
  rw [degreeOp,Matrix.charpoly_toLin']
  exact tensor_coprime (incidenceQ S) hi hn _ (fun z hz => Or.inl hz) d hd

/-- **Priority 2, actual stack graph.** In the nonunit irreducible
regime, the literal edge chain spectrum of the constructed stack graph
is disjoint from the full tensor spectrum in every degree d >= 2. -/
theorem actual_stack_tensor_coprime (A : ActualStackBinding P hR hβ hprim)
    (hi : Irreducible (incidenceQ S).charpoly)
    (hn : 1 < |(incidenceQ S).det|) (d : ℕ) (hd : 2≤d) :
    IsCoprime (edgeCharpoly A) (degreeOp S d).charpoly := by
  rw [degreeOp,Matrix.charpoly_toLin']
  apply tensor_coprime (incidenceQ S) hi hn _ ?_ d hd
  intro L _ _ z hz
  exact stack_edge_root A hz

/-- The exact annihilator/injectivity interface consumed by the
existing graded-lift theorem, without assuming it separately. -/
theorem actual_stack_sylvester_unique (A : ActualStackBinding P hR hβ hprim)
    (hi : Irreducible (incidenceQ S).charpoly)
    (hn : 1 < |(incidenceQ S).det|) (d : ℕ) (hd : 2≤d)
    (R : (A.graph.E→ℚ) →ₗ[ℚ] (TensorIndex d→ℚ)) :
    ∃! C : (A.graph.E→ℚ) →ₗ[ℚ] (TensorIndex d→ℚ),
      (degreeOp S d).comp C-C.comp (edgeOperator A)=R := by
  letI := A.graph.edgeFintype
  apply sylvester_exists_unique (edgeOperator A) (degreeOp S d) (edgeCharpoly A)
  · exact LinearMap.aeval_self_charpoly _
  · exact eval_injective_of_coprime _ _ (actual_stack_tensor_coprime A hi hn d hd)

end Psc.C4StackSpectralExclusion
