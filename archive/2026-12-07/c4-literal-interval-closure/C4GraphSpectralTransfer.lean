/- Finite, source-bound stack edge spectrum from the actual
Barge–Diamond model and the literal PathMap. The only non-finite
input is the already constructed equivariant stationary injection. -/
import C4StackBondingClosure
import C4BDAnnihilator
import C4CollaredSpectrum

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Psc.C4GraphSpectralTransfer

open Function Polynomial Module Matrix
open Psc.BDCohomology Psc.GraphCohomology
open Psc.C4GraphPathCech Psc.C4SpectrumCore Psc.C4BDAnnihilator Psc.C4CollaredSpectrum
open Psc.C4TensorSpectrum

section Stationary
variable {U : Type*} [AddCommGroup U] [Module ℚ U]
variable (A : Module.End ℚ U)

noncomputable abbrev stage (n : ℕ) : U→ₗ[ℚ]Lim A :=
  Module.DirectLimit.of ℚ ℕ (fun _=>U) (step A) n

/-- Canonical stationary action on the actual BD direct-limit type.
It is the original finite operator on each stage. -/
noncomputable def shift : Module.End ℚ (Lim A) :=
  Module.DirectLimit.lift ℚ ℕ (fun _=>U) (step A)
    (fun n=>(stage A n).comp A)
    (by
      intro i j hij x
      change stage A j (A ((A^(j-i)) x))=stage A i (A x)
      have h : A ((A^(j-i)) x)=(A^(j-i)) (A x) := by
        rw [← Module.End.mul_apply,← Module.End.mul_apply,← pow_succ',pow_succ]
      rw [h]
      exact Module.DirectLimit.of_f (hij:=hij))

@[simp] theorem shift_stage (n : ℕ) (x : U) :
    shift A (stage A n x)=stage A n (A x) :=
  Module.DirectLimit.lift_of _ _ _

theorem shift_ann {p : ℚ[X]} (hp : aeval A p=0) :
    aeval (shift A) p=0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨n,x,rfl⟩ := Module.DirectLimit.exists_of z
  rw [← eval_intertwine_apply (stage A n) (fun x=>(shift_stage A n x).symm),hp]
  simp

variable [FiniteDimensional ℚ U]

/-- The same stabilization exponent kills every vector lost by the
zero-stage inclusion. This retains transient, nilpotent graph modes. -/
theorem stage_zero_nilpotent {x : U} (h : stage A 0 x=0) :
    (A^stab A) x=0 := by
  have hz := congrArg (toRange A) h
  rw [toRange_of,map_zero] at hz
  change (inv A^(0+stab A)) (proj A x)=0 at hz
  rw [zero_add] at hz
  have hh := congrArg (eventualRestrict A ^ stab A) hz
  rw [pow_inv_pow,map_zero] at hh
  exact congrArg Subtype.val hh

theorem stage_ann_of_shift_ann {p : ℚ[X]} (hp : aeval (shift A) p=0) :
    aeval A (X^stab A*p)=0 := by
  apply LinearMap.ext
  intro x
  have h : stage A 0 (aeval A p x)=0 := by
    rw [eval_intertwine_apply (stage A 0) (fun x=>(shift_stage A 0 x).symm),hp]
    rfl
  rw [map_mul,map_pow,aeval_X,Module.End.mul_apply]
  exact stage_zero_nilpotent A h
end Stationary

/-- The purely stationary transfer can be checked before specializing
to quotient cochain spaces, avoiding any identification of their
finite characteristic polynomials with the direct-limit spectrum. -/
theorem transfer_stage_ann
    {U W : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    [AddCommGroup W] [Module ℚ W]
    (A : End ℚ U) (B : End ℚ W) (j : Lim A→ₗ[ℚ]Lim B)
    (hj : Injective j) (he : ∀ x,j (shift A x)=shift B (j x))
    {p : ℚ[X]} (hp : aeval B p=0) :
    aeval A (X^stab A*p)=0 := by
  apply stage_ann_of_shift_ann A
  exact ann_of_inj (A:=shift A) (B:=shift B) j he hj (shift_ann B hp)


section Transfer
variable {V E α : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype α] [DecidableEq α]
variable {s t : E→V} (P : PathMap s t) (D : Data α)
variable (j : Lim P.h1→ₗ[ℚ]BDH1 D)
  (hj : Injective j)
  (he : ∀ x,j (shift P.h1 x)=shift (bdH1Map D) (j x))

theorem literal_cochain : P.cochain=wordPull P.word := by
  ext c e
  rfl

theorem incidence_charpoly :
    (incT D).charpoly=(wordMatrix D.σ).charpoly := by
  change (wordPull D.σ).charpoly=_
  exact wordPull_charpoly D.σ

/-- A finite path map preserves the exact vertex and edge cochain
sequence. The finite-function annihilator supplies the peripheral term. -/
theorem edge_ann_of_stage {p : ℚ[X]} (hp : aeval P.h1 p=0) :
    ∃ m k : ℕ,0<k ∧ aeval P.cochain (peripheral m k*p)=0 := by
  obtain ⟨m,k,hk,hv⟩ := finite_function_ann P.vertex
  refine ⟨m,k,hk,?_⟩
  let δ := coboundary s t
  apply ann_exact (A:=pullFunction P.vertex) (B:=P.cochain) (C:=P.h1)
    δ (LinearMap.range δ).mkQ
  · intro c
    exact (P.coboundary c).symm
  · intro c
    rfl
  · exact (Submodule.ker_mkQ _).symm
  · exact hv
  · exact hp

include j hj he

/-- The exact vertex channel, finite-stage nilpotent repair and actual
BD tile/flap channel give a polynomial that kills the *whole* finite
path cochain operator, not only its stable image. -/
theorem finite_path_ann :
    ∃ (m k n l N : ℕ), 0<k ∧ 0<l ∧
      aeval P.cochain (peripheral m k * (X^N *
        ((wordMatrix D.σ).charpoly * peripheral n l)))=0 := by
  classical
  obtain ⟨n,l,hl,hbd⟩ := bd_stage_ann D
  rw [incidence_charpoly D] at hbd
  have hf := transfer_stage_ann P.h1 (bdH1Map D) j hj he hbd
  obtain ⟨m,k,hk,hp⟩ := edge_ann_of_stage P hf
  exact ⟨m,k,n,l,stab P.h1,hk,hl,hp⟩


/-- The literal edge occurrence spectrum has no extraneous nonzero,
nonperiodic roots beyond the original incidence spectrum. -/
theorem finite_path_root {L : Type} [Field L] [Algebra ℚ L] {z : L}
    (hz : aeval z (wordMatrix P.word).charpoly=0) :
    aeval z (wordMatrix D.σ).charpoly=0 ∨ z=0 ∨ ∃ k : ℕ,0<k ∧ z^k=1 := by
  obtain ⟨m,k,n,l,N,hk,hl,hp⟩ := finite_path_ann P D j hj he
  rw [literal_cochain P] at hp
  have h := wordMatrix_ann_root P.word hp hz
  simp only [map_mul,map_pow,aeval_X] at h
  rcases mul_eq_zero.mp h with ha|ha
  · exact Or.inr (peripheral_root hk ha)
  · rcases mul_eq_zero.mp ha with hb|hb
    · right
      left
      by_contra hz0
      exact pow_ne_zero N hz0 hb
    · rcases mul_eq_zero.mp hb with hc|hc
      · exact Or.inl hc
      · exact Or.inr (peripheral_root hl hc)
end Transfer

section Ternary
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
variable {s t : E→V} (P : PathMap s t) (D : Data (Fin 3))
variable (j : Lim P.h1→ₗ[ℚ]BDH1 D) (hj : Injective j)
  (he : ∀ x,j (shift P.h1 x)=shift (bdH1Map D) (j x))

include j hj he

theorem finite_path_tensor_coprime
    (hi : Irreducible (wordMatrix D.σ).charpoly)
    (hn : 1 < |(wordMatrix D.σ).det|)
    (d : ℕ) (hd : 2≤d) :
    IsCoprime (wordMatrix P.word).charpoly (tensorPower (wordMatrix D.σ) d).charpoly := by
  apply tensor_coprime (wordMatrix D.σ) hi hn _ ?_ d hd
  intro L _ _ z hz
  exact finite_path_root P D j hj he hz
end Ternary

end Psc.C4GraphSpectralTransfer
