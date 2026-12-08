/- Exact all-degree first-defect obstruction. The passage from a
geometric strict carrier to this intertwiner is a separate obligation. -/
import C4TensorSpectrum
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Psc.C4StrictDefectWall
open Function Module Polynomial Matrix
open Psc.C4SpectrumCore Psc.C4TensorSpectrum

/-- Any map intertwining operators with coprime annihilators is zero. -/
theorem intertwiner_zero_of_coprime
    {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V]
    (B : Module.End ℚ U) (D : Module.End ℚ V)
    (Q : U →ₗ[ℚ] V) (hQ : ∀ x, Q (B x)=D (Q x))
    (p q : ℚ[X]) (hp : aeval B p=0) (hq : aeval D q=0)
    (hcop : IsCoprime p q) : Q=0 := by
  obtain ⟨a,b,hab⟩ := hcop
  have he := congrArg (aeval D) hab
  rw [map_add,map_mul,map_mul,hq,mul_zero,add_zero,map_one] at he
  apply LinearMap.ext
  intro x
  have hx : aeval D p (Q x)=0 := by
    rw [← eval_intertwine_apply Q hQ,hp]
    simp
  have hh := congrArg (fun t : Module.End ℚ V => t (Q x)) he
  rw [Module.End.mul_apply,hx,map_zero] at hh
  simpa using hh.symm

/-- The carrier need not be semisimple. Characteristic-root support
and Cayley–Hamilton suffice to annihilate an exact leading defect. -/
theorem defect_zero
    {U : Type} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    (B : Module.End ℚ U) (M : Matrix (Fin 3) (Fin 3) ℚ)
    (hi : Irreducible M.charpoly) (hn : 1 < |M.det|)
    (d : ℕ) (hd : 2≤d)
    (Q : U →ₗ[ℚ] (TensorIndex d→ℚ))
    (hQ : ∀ x, Q (B x)=(tensorPower M d).toLin' (Q x))
    (hroot : ∀ {L : Type} [Field L] [Algebra ℚ L] (z : L),
      aeval z B.charpoly=0 → aeval z M.charpoly=0 ∨ z=0 ∨ ∃ k : ℕ,0<k ∧ z^k=1) :
    Q=0 := by
  let D := (tensorPower M d).toLin'
  have hcop : IsCoprime B.charpoly D.charpoly := by
    rw [Matrix.charpoly_toLin']
    exact tensor_coprime M hi hn _ hroot d hd
  exact intertwiner_zero_of_coprime B D Q hQ B.charpoly D.charpoly
    (LinearMap.aeval_self_charpoly B) (LinearMap.aeval_self_charpoly D) hcop

/-- A nonzero first defect forces a genuinely nonperipheral,
non-incidence carrier root. No restriction to a Lie subspace is needed. -/
theorem defect_refutes_support
    {U : Type} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    (B : Module.End ℚ U) (M : Matrix (Fin 3) (Fin 3) ℚ)
    (hi : Irreducible M.charpoly) (hn : 1 < |M.det|)
    (d : ℕ) (hd : 2≤d)
    (Q : U →ₗ[ℚ] (TensorIndex d→ℚ)) (hneq : Q≠0)
    (hQ : ∀ x, Q (B x)=(tensorPower M d).toLin' (Q x)) :
    ¬ (∀ {L : Type} [Field L] [Algebra ℚ L] (z : L),
      aeval z B.charpoly=0 → aeval z M.charpoly=0 ∨ z=0 ∨ ∃ k : ℕ,0<k ∧ z^k=1) := by
  intro hroot
  exact hneq (defect_zero B M hi hn d hd Q hQ hroot)

/-- The neutral-cofactor implication needed by the strict-carrier argument
is explicit. Once it and a nonzero exact defect are bound to actual
periodic top tracks, injectivity of those tracks is impossible. -/
theorem not_injective_of_neutral_support
    {U : Type} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    {A B' : Type} (track : A → B')
    (B : Module.End ℚ U) (M : Matrix (Fin 3) (Fin 3) ℚ)
    (hi : Irreducible M.charpoly) (hn : 1 < |M.det|)
    (d : ℕ) (hd : 2≤d)
    (Q : U →ₗ[ℚ] (TensorIndex d→ℚ)) (hneq : Q≠0)
    (hQ : ∀ x, Q (B x)=(tensorPower M d).toLin' (Q x))
    (hneutral : Injective track → ∀ {L : Type} [Field L] [Algebra ℚ L] (z : L),
      aeval z B.charpoly=0 → aeval z M.charpoly=0 ∨ z=0 ∨ ∃ k : ℕ,0<k ∧ z^k=1) :
    ¬ Injective track := by
  intro ht
  exact defect_refutes_support B M hi hn d hd Q hneq hQ (hneutral ht)

end Psc.C4StrictDefectWall
