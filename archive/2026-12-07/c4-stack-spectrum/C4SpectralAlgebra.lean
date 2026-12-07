/- Polynomial annihilators for actual stationary graph actions.
No eigenvalue classification is assumed in the cohomology transfer. -/
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Data.Fintype.Pigeonhole

set_option autoImplicit false

namespace Psc.C4SpectrumCore

open Function Polynomial Module

section Algebra

variable {U V W : Type*}
  [AddCommGroup U] [Module ℚ U]
  [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

/-- Evaluation of every polynomial respects an intertwining linear map. -/
theorem eval_intertwine {A : Module.End ℚ U} {B : Module.End ℚ V}
    (f : U →ₗ[ℚ] V) (h : ∀ x, f (A x) = B (f x)) (p : ℚ[X]) :
    (aeval B p).comp f = f.comp (aeval A p) := by
  have hc : B.comp f = f.comp A := LinearMap.ext fun x => (h x).symm
  have hp (n : ℕ) : (B ^ n).comp f = f.comp (A ^ n) := by
    induction n with
    | zero => apply LinearMap.ext; intro x; rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc, hc, LinearMap.comp_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_comp, LinearMap.comp_add, hp, hq]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, ← Algebra.smul_def, LinearMap.smul_comp,
      LinearMap.comp_smul, hp]

theorem eval_intertwine_apply {A : Module.End ℚ U} {B : Module.End ℚ V}
    (f : U →ₗ[ℚ] V) (h : ∀ x, f (A x) = B (f x)) (p : ℚ[X]) (x : U) :
    f (aeval A p x) = aeval B p (f x) :=
  (LinearMap.congr_fun (eval_intertwine f h p) x).symm

/-- An annihilator descends through an equivariant surjection. -/
theorem ann_of_surj {A : Module.End ℚ U} {B : Module.End ℚ V}
    (f : U →ₗ[ℚ] V) (h : ∀ x, f (A x) = B (f x)) (hf : Surjective f)
    {p : ℚ[X]} (hp : aeval A p = 0) : aeval B p = 0 := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := hf y
  rw [← eval_intertwine_apply f h, hp]
  simp

/-- An annihilator restricts through an equivariant injection. -/
theorem ann_of_inj {A : Module.End ℚ U} {B : Module.End ℚ V}
    (f : U →ₗ[ℚ] V) (h : ∀ x, f (A x) = B (f x)) (hf : Injective f)
    {p : ℚ[X]} (hp : aeval B p = 0) : aeval A p = 0 := by
  apply LinearMap.ext
  intro x
  apply hf
  rw [eval_intertwine_apply f h, hp]
  simp

/-- Exactness, rather than a choice of complementary invariant spaces,
multiplies the annihilators of the outer terms. -/
theorem ann_exact {A : Module.End ℚ U} {B : Module.End ℚ V} {C : Module.End ℚ W}
    (f : U →ₗ[ℚ] V) (g : V →ₗ[ℚ] W)
    (hf : ∀ x, f (A x) = B (f x)) (hg : ∀ x, g (B x) = C (g x))
    (hex : LinearMap.range f = LinearMap.ker g)
    {p q : ℚ[X]} (hp : aeval A p = 0) (hq : aeval C q = 0) :
    aeval B (p*q) = 0 := by
  apply LinearMap.ext
  intro x
  have hker : aeval B q x ∈ LinearMap.ker g := by
    change g (aeval B q x) = 0
    rw [eval_intertwine_apply g hg, hq]
    rfl
  rw [← hex] at hker
  obtain ⟨y,hy⟩ := hker
  rw [map_mul, Module.End.mul_apply, ← hy, ← eval_intertwine_apply f hf, hp]
  simp

end Algebra

section FiniteFunctions

/-- The nilpotent and periodic factors are retained separately. -/
noncomputable def peripheral (m k : ℕ) : ℚ[X] := X^m * (X^k-1)

/-- Pullback along a finite function, including non-bijective functions. -/
def pullFunction {ι : Type*} (f : ι → ι) : Module.End ℚ (ι → ℚ) where
  toFun c := c ∘ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullFunction_pow {ι : Type*} (f : ι → ι) (n : ℕ) (c : ι → ℚ) (v : ι) :
    ((pullFunction f)^n) c v = c (f^[n] v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ((pullFunction f)^n) c (f v) = c (f^[n+1] v)
    rw [ih, Function.iterate_succ_apply]

/-- A finite vertex or flap function has a peripheral annihilator. -/
theorem finite_function_ann {ι : Type*} [Finite ι] (f : ι → ι) :
    ∃ m k : ℕ, 0<k ∧ aeval (pullFunction f) (peripheral m k) = 0 := by
  obtain ⟨a,b,hab,h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n])
  have rep : ∃ m n : ℕ, m<n ∧ f^[m] = f^[n] := by
    rcases lt_or_gt_of_ne hab with hh|hh
    · exact ⟨a,b,hh,h⟩
    · exact ⟨b,a,hh,h.symm⟩
  obtain ⟨m,n,hmn,hr⟩ := rep
  have hpow : pullFunction f ^ m = pullFunction f ^ n := by
    apply LinearMap.ext
    intro c
    funext v
    rw [pullFunction_pow, pullFunction_pow, hr]
  refine ⟨m,n-m,Nat.sub_pos_of_lt hmn,?_⟩
  simp only [peripheral,map_mul,map_pow,aeval_X,map_sub,map_one,mul_sub,mul_one,
    ← pow_add,Nat.add_sub_of_le hmn.le,hpow,sub_self]

/-- Every peripheral root is zero or of finite multiplicative order. -/
theorem peripheral_root {K : Type*} [Field K] [Algebra ℚ K] {z : K}
    {m k : ℕ} (hk : 0<k) (h : aeval z (peripheral m k) = 0) :
    z=0 ∨ ∃ j : ℕ, 0<j ∧ z^j=1 := by
  by_cases hz : z=0
  · exact Or.inl hz
  right
  simp only [peripheral,map_mul,map_pow,aeval_X,map_sub,map_one] at h
  have h' := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hz)
  exact ⟨k,hk,sub_eq_zero.mp h'⟩

end FiniteFunctions

end Psc.C4SpectrumCore
