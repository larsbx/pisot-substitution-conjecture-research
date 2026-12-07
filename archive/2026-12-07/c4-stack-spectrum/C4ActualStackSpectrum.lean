/- Transport the finite BD annihilator through the actual equivariant
stack-to-BD injection and retain the nilpotent and vertex layers. -/
import C4SpectrumCore
import C4StackBondingClosure
import PscVerif.PeriodicPartnerSpectral
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Psc.C4ActualStackSpectrum

open Function Polynomial Module Matrix
open Psc.C4SpectrumCore Psc.BDCohomology Psc.H4Cech Psc.GraphCohomology
open Psc.C4GraphPathCech Psc.C4EdgeOperatorBinding
open Psc.C4ActualBondPaths Psc.C4StackBindingEndpoint
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerRealization Psc.C4ActualEigenphases
open Psc.PeriodicPartnerGradedLift

section Stationary
variable {U : Type*} [AddCommGroup U] [Module ℚ U]

noncomputable abbrev shift (A : Module.End ℚ U) : Module.End ℚ (StationaryLim A) :=
  stationMap A A A (fun _ => rfl)

noncomputable abbrev stage (A : Module.End ℚ U) (n : ℕ) : U →ₗ[ℚ] StationaryLim A :=
  Module.DirectLimit.of ℚ ℕ (fun _ => U) (stationaryStep A) n

theorem stage_intertwine (A : Module.End ℚ U) (n : ℕ) (x : U) :
    stage A n (A x) = shift A (stage A n x) := by
  symm
  exact stationMap_of A A A (fun _ => rfl) n x

/-- The stationary inflation is killed by every finite-stage annihilator. -/
theorem shift_ann (A : Module.End ℚ U) {p : ℚ[X]} (hp : aeval A p = 0) :
    aeval (shift A) p = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨n,x,rfl⟩ := Module.DirectLimit.exists_of z
  rw [← eval_intertwine_apply (stage A n) (stage_intertwine A n),hp]
  simp

variable [FiniteDimensional ℚ U]

/-- The forgotten part of the finite-stage map is annihilated by the
same finite stabilization power for every vector, not a vectorwise cap. -/
theorem stage_zero_nilpotent (A : Module.End ℚ U) {x : U} (h : stage A 0 x = 0) :
    (A ^ stab A) x = 0 := by
  have hz := congrArg (toRange A) h
  rw [toRange_of, map_zero] at hz
  change (inv A ^ (0 + stab A)) (proj A x) = 0 at hz
  rw [zero_add] at hz
  have hh := congrArg (eventualRestrict A ^ stab A) hz
  rw [pow_inv_pow, map_zero] at hh
  exact congrArg Subtype.val hh

/-- A limit annihilator lifted to its finite graph needs a (possibly
zero) extra nilpotent exponent. In general the exponent cannot be omitted. -/
theorem stage_ann_of_shift_ann (A : Module.End ℚ U) {p : ℚ[X]}
    (hp : aeval (shift A) p = 0) : aeval A (X ^ stab A * p) = 0 := by
  apply LinearMap.ext
  intro x
  have h : stage A 0 (aeval A p x) = 0 := by
    rw [eval_intertwine_apply (stage A 0) (stage_intertwine A 0),hp]
    rfl
  rw [map_mul,map_pow,aeval_X,Module.End.mul_apply]
  exact stage_zero_nilpotent A h

end Stationary

section MatrixRoot

/-- A rational matrix annihilator vanishes at every characteristic
root, over *any* extension field, by an actual eigenvector after scalar extension. -/
theorem matrix_ann_root {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [Field F] [Algebra ℚ F]
    (M : Matrix ι ι ℚ) {p : ℚ[X]} (hp : aeval M p = 0) {z : F}
    (hz : aeval z M.charpoly = 0) : aeval z p = 0 := by
  let N : Matrix ι ι F := M.map (algebraMap ℚ F)
  have hN : aeval N p = 0 := by
    change aeval ((Algebra.ofId ℚ F).mapMatrix M) p = 0
    rw [aeval_algHom_apply,hp,map_zero]
  have hroot : N.toLin'.charpoly.IsRoot z := by
    rw [Matrix.charpoly_toLin',Polynomial.IsRoot.def]
    change (M.map (algebraMap ℚ F)).charpoly.eval z = 0
    rw [Matrix.charpoly_map,eval_map_algebraMap]
    exact hz
  obtain ⟨v,hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly N.toLin' z).mpr hroot).exists_hasEigenvector
  have he : N *ᵥ v = z • v := by
    rw [← Matrix.toLin'_apply]
    exact Module.End.mem_eigenspace_iff.mp hv.1
  have hh := Psc.PeriodicPartnerSpectral.aeval_mulVec_eigen he (p.map (algebraMap ℚ F))
  have hn : aeval N (p.map (algebraMap ℚ F)) = aeval N p := by
    exact (Polynomial.aeval_eq_aeval_map (φ:=algebraMap ℚ F)
      (IsScalarTower.algebraMap_eq ℚ F (Matrix ι ι F)).symm _ _).symm
  rw [hn,hN,zero_mulVec,eval_map_algebraMap] at hh
  exact (smul_eq_zero.mp hh.symm).resolve_right hv.2

/-- Bind the original literal incidence, not a return recoding or an
abstract polynomial with the same degree, to the BD tile block. -/
theorem incidence_matrix (S : LengthSubst (Fin 3)) :
    LinearMap.toMatrix (Pi.basisFun ℚ (Fin 3)) (Pi.basisFun ℚ (Fin 3))
      (incT (ofSubst S)) = (incidenceQ S)ᵀ := by
  ext i j
  rw [LinearMap.toMatrix_apply,Pi.basisFun_repr,transpose_apply]
  change ((S.σ i).map (Pi.basisFun ℚ (Fin 3) j)).sum = ((S.σ i).count j : ℚ)
  induction S.σ i with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    by_cases h : a=j
    · subst a
      rw [List.count_cons_self,Nat.cast_add,Nat.cast_one,Pi.basisFun_apply]
      simp only [Pi.single_eq_same]
      ring
    · rw [List.count_cons_of_ne h,Pi.basisFun_apply]
      simp [Pi.single_eq_of_ne h]

theorem incidence_charpoly (S : LengthSubst (Fin 3)) :
    (incT (ofSubst S)).charpoly = (incidenceQ S).charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℚ (Fin 3)),
    incidence_matrix, Matrix.charpoly_transpose]

end MatrixRoot

section Actual
variable {S : LengthSubst (Fin 3)} {P : PisotData S}
  {hR : Bijective (inflateH (S:=S))} {hβ : 1<S.β}
  {e : ℕ} {hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e}
  (A : ActualStackBinding P hR hβ hprim)

/-- Literal edge chain operator consumed by the graded Sylvester step. -/
noncomputable def edgeOperator : Module.End ℚ (A.graph.E → ℚ) := by
  classical
  letI := A.graph.edgeFintype
  exact edgeOp ℚ (A.graph.pathMap A.small).word

noncomputable def edgeCharpoly : ℚ[X] := by
  letI := A.graph.edgeFintype
  exact (edgeOperator A).charpoly

/-- All finite-stage, vertex and flap factors survive the proof. This is
an annihilator bound, not an assertion of exact multiplicities. -/
theorem stack_cochain_ann :
    ∃ (m k n l N : ℕ), 0<k ∧ 0<l ∧
      aeval (A.graph.pathMap A.small).cochain
        (peripheral m k * (X^N * ((incidenceQ S).charpoly * peripheral n l))) = 0 := by
  classical
  letI := A.graph.vertexFintype
  letI := A.graph.edgeFintype
  obtain ⟨n,l,hl,hbd⟩ := bd_stage_ann (ofSubst S)
  rw [incidence_charpoly] at hbd
  have hlim := shift_ann (bdH1Map (ofSubst S)) hbd
  have hstack := ann_of_inj A.toBD A.toBD_equivariant A.toBD_injective hlim
  have hstage := stage_ann_of_shift_ann A.operator hstack
  obtain ⟨m,k,hk,hvertex⟩ := finite_function_ann (A.graph.pathMap A.small).vertex
  refine ⟨m,k,n,l,stab A.operator,hk,hl,?_⟩
  let δ := coboundary A.graph.source A.graph.target
  apply ann_exact δ (LinearMap.range δ).mkQ
  · intro c
    exact ((A.graph.pathMap A.small).coboundary c).symm
  · intro c
    rfl
  · exact (Submodule.ker_mkQ _).symm
  · exact hvertex
  · exact hstage

/-- **Actual stack edge spectral bound.** No independent graph embedding
or comparison of dimensions is substituted for the actual factor pullback. -/
theorem stack_edge_root {F : Type*} [Field F] [Algebra ℚ F] {z : F}
    (hz : aeval z (edgeCharpoly A) = 0) :
    aeval z (incidenceQ S).charpoly = 0 ∨ z = 0 ∨ ∃ j : ℕ, 0<j ∧ z^j = 1 := by
  classical
  letI := A.graph.vertexFintype
  letI := A.graph.edgeFintype
  obtain ⟨m,k,n,l,N,hk,hl,hp⟩ := stack_cochain_ann A
  let co := (A.graph.pathMap A.small).cochain
  let Q := LinearMap.toMatrix (Pi.basisFun ℚ A.graph.E) (Pi.basisFun ℚ A.graph.E) co
  have hpoly : edgeCharpoly A = Q.charpoly := by
    unfold edgeCharpoly
    rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℚ A.graph.E)]
    exact edge_charpoly_eq (A.graph.pathMap A.small)
  have hQ : aeval Q (peripheral m k * (X^N * ((incidenceQ S).charpoly * peripheral n l))) = 0 := by
    change aeval (LinearMap.toMatrixAlgEquiv (Pi.basisFun ℚ A.graph.E) co) _ = 0
    rw [aeval_algHom_apply,hp,map_zero]
  rw [hpoly] at hz
  have h := matrix_ann_root Q hQ hz
  simp only [map_mul,map_pow,aeval_X] at h
  rcases mul_eq_zero.mp h with hn|hn
  · exact Or.inr (peripheral_root hk hn)
  · rcases mul_eq_zero.mp hn with hzero|hrest
    · exact Or.inr (Or.inl (by by_contra hz; exact pow_ne_zero N hz hzero))
    · rcases mul_eq_zero.mp hrest with hi|hf
      · exact Or.inl hi
      · exact Or.inr (peripheral_root hl hf)

end Actual
end Psc.C4ActualStackSpectrum
