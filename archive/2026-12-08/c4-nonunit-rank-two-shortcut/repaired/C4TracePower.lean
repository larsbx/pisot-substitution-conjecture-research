/- Trace powers use the full characteristic-root multiset. No
diagonalizability, square-free characteristic polynomial or simplicity
assumption. Induct through the kernel of a nonzero eigenfunctional. -/
import PscVerif.KernelCofactor
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Psc.C4TracePower

open Polynomial Matrix Module Function
open Psc.KernelCofactor

private theorem scalar_charpoly {K : Type*} [Field K] (a : K) :
    (a • (1 : Module.End K K)).charpoly = X - C a := by
  have he : (0 : Module.End K K) - (-a) • 1 = a • 1 := by
    ext x
    simp [Module.End.one_apply]
  rw [← he, LinearMap.charpoly_sub_smul]
  simp [sub_eq_add_neg]

/-- Composition with a quotient map commutes with every power. -/
theorem quotient_pow {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {p : V →ₗ[K] W}
    {f : Module.End K V} {g : Module.End K W} (h : p ∘ₗ f = g ∘ₗ p) (n : ℕ) :
    p ∘ₗ (f^n) = (g^n) ∘ₗ p := by
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, h, ← LinearMap.comp_assoc]

/-- Eigenvalues of every power, counted with their algebraic multiplicities.
The same invariant kernel is used for the operator and its power. -/
theorem roots_pow {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (n : ℕ) :
    (f^n).charpoly.roots = f.charpoly.roots.map (fun a => a^n) := by
  classical
  suffices ∀ d, finrank K V = d →
      (f^n).charpoly.roots = f.charpoly.roots.map (fun a => a^n) from this _ rfl
  intro d hd
  induction d using Nat.strong_induction_on generalizing V with
  | h d ih =>
    by_cases hzero : d = 0
    · have hf : f.charpoly = 1 := eq_one_of_monic_natDegree_zero
        (LinearMap.charpoly_monic _) (by rw [LinearMap.charpoly_natDegree, hd, hzero])
      have hfn : (f^n).charpoly = 1 := eq_one_of_monic_natDegree_zero
        (LinearMap.charpoly_monic _) (by rw [LinearMap.charpoly_natDegree, hd, hzero])
      simp [hf, hfn]
    · have hdim_pos : 0 < finrank K V := by omega
      have : Nontrivial V := finrank_pos_iff.mp hdim_pos
      obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue f.dualMap
      obtain ⟨p, hp⟩ := ha.exists_hasEigenvector
      have hp0 : p ≠ 0 := (Module.End.hasEigenvector_iff.mp hp).2
      have hsurj : Surjective p := LinearMap.surjective hp0
      let g : Module.End K K := a • 1
      have h : p ∘ₗ f = g ∘ₗ p := by
        ext x
        have he := LinearMap.congr_fun hp.apply_eq_smul x
        simpa [g, LinearMap.dualMap_apply, LinearMap.comp_apply] using he
      have hdim : finrank K (LinearMap.ker p) < d := by
        have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hp0
        omega
      have hf := charpoly_eq_mul_restrict p hsurj f g h
      have hn := charpoly_eq_mul_restrict p hsurj (f^n) (g^n) (quotient_pow h n)
      rw [← Module.End.pow_restrict n (ker_invariant h)
        (ker_invariant (quotient_pow h n))] at hn
      have hg : g.charpoly = X - C a := scalar_charpoly a
      have hgn : (g^n).charpoly = X - C (a^n) := by
        have he : g^n = a^n • (1 : Module.End K K) := by simp [g, _root_.smul_pow]
        rw [he, scalar_charpoly]
      have he := ih _ hdim (f.restrict (ker_invariant h)) rfl
      rw [hn, hf, roots_mul (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero
        (LinearMap.charpoly_monic _).ne_zero),
        roots_mul (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero
          (LinearMap.charpoly_monic _).ne_zero),
        hg, hgn, roots_X_sub_C, roots_X_sub_C, Multiset.map_add, Multiset.map_singleton, he]

/-- The matrix form, including arbitrary finite index types. -/
theorem matrix_roots_pow {K ι : Type*} [Field K] [IsAlgClosed K]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K) (n : ℕ) :
    (A^n).charpoly.roots = A.charpoly.roots.map (fun a => a^n) := by
  simpa only [← Matrix.toLin'_pow, Matrix.charpoly_toLin'] using roots_pow A.toLin' n

/-- The multiplicity-aware trace-power identity. -/
theorem trace_pow_roots {K ι : Type*} [Field K] [IsAlgClosed K]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K) (n : ℕ) :
    (A^n).trace = (A.charpoly.roots.map (fun a => a^n)).sum := by
  rw [Matrix.trace_eq_sum_roots_charpoly, matrix_roots_pow]

end Psc.C4TracePower
