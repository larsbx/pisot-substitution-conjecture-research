/- Exact controls for multiplicity, the empty/zero cofactor, and the
necessity of monicity in Kronecker's conclusion. -/
import C4IntegralCofactor
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace Psc.C4TraceCofactorControls
open Polynomial Matrix
open Psc.C4TracePower Psc.C4IntegralCofactor

def jordan (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a,1;0,a]

theorem jordan_charpoly (a : ℂ) : (jordan a).charpoly = (X-C a)^2 := by
  have ht : (jordan a).IsUpperTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [jordan]
  rw [charpoly_of_isUpperTriangular _ ht, Fin.prod_univ_two]
  simp [jordan,pow_two]

/-- Repeated characteristic roots remain repeated even for a
non-diagonal Jordan block (the upper-right entry is one). -/
theorem jordan_pow_roots (a : ℂ) (n : ℕ) :
    ((jordan a)^n).charpoly.roots = 2 • ({a^n} : Multiset ℂ) := by
  rw [matrix_roots_pow, jordan_charpoly, Polynomial.roots_pow, roots_X_sub_C]
  simp [two_nsmul]

theorem jordan_trace_pow (a : ℂ) (n : ℕ) :
    ((jordan a)^n).trace = 2*(a^n) := by
  rw [Matrix.trace_eq_sum_roots_charpoly, jordan_pow_roots]
  simp [two_nsmul,two_mul]

/-- Deduplicating the eigenvalues would return the wrong trace. -/
theorem repeated_root_control : ((jordan 2)^1).trace ≠ (2:ℂ) := by
  rw [jordan_trace_pow]
  norm_num

/-- If the matrices coincide, the monic cofactor is one and the
empty root multiset has zero sum, for every power including zero. -/
theorem empty_cofactor_control {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℕ) (n : ℕ) :
    (((((1:ℤ[X]).map (Int.castRingHom ℂ)).roots).map (fun z=>z^n)).sum = 0) ∧
      ((A^n).trace:ℂ)-((A^n).trace:ℂ)=0 := by
  simp

/-- Zero is admitted by the neutral-support alternative, not a
positive-order root of unity. -/
theorem zero_root_control :
    aeval (0:ℚ) (X:ℤ[X])=0 ∧ ¬ (∃ k : ℕ,0<k ∧ (0:ℚ)^k=1) := by
  constructor
  · simp
  · rintro ⟨k,hk,he⟩
    rw [zero_pow hk.ne'] at he
    exact zero_ne_one he

/-- Without monicity, a rational half can be a root of an integral
polynomial while not being a root of unity. -/
theorem nonmonic_half_control :
    aeval (1/2:ℚ) (C (2:ℤ)*X-1)=0 ∧
      ¬ (∃ k : ℕ,0<k ∧ (1/2:ℚ)^k=1) := by
  constructor
  · rw [map_sub,map_mul,aeval_C,aeval_X,map_one]
    norm_num
  · rintro ⟨k,hk,he⟩
    have hlt : (1/2:ℚ)^k<1 := pow_lt_one₀ (by norm_num) (by norm_num) hk.ne'
    exact (ne_of_lt hlt) he

def scalarNat : Matrix (Fin 1) (Fin 1) ℕ := fun _ _ => 2
def jordanNat : Matrix (Fin 2) (Fin 2) ℕ := !![2,1;0,2]

/-- Shared incidence and cofactor root: factorization over the
integers retains the second copy, rather than subtracting root sets. -/
theorem shared_root_factor :
    (jordanNat.map (Nat.cast : ℕ → ℤ)).charpoly =
      (scalarNat.map (Nat.cast : ℕ → ℤ)).charpoly*(X-C (2:ℤ)) := by
  have hA : (scalarNat.map (Nat.cast : ℕ → ℤ)).IsUpperTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  have hB : (jordanNat.map (Nat.cast : ℕ → ℤ)).IsUpperTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [jordanNat]
  rw [charpoly_of_isUpperTriangular _ hA, charpoly_of_isUpperTriangular _ hB,
    Fin.prod_univ_one, Fin.prod_univ_two]
  norm_num [scalarNat,jordanNat]

theorem shared_root_trace (n : ℕ) :
    (2:ℂ)^n = ((jordanNat^n).trace:ℂ)-((scalarNat^n).trace:ℂ) := by
  have he := cofactor_trace scalarNat jordanNat (X-C (2:ℤ))
    (monic_X_sub_C _) shared_root_factor n
  have hr : ((X-C (2:ℤ)).map (Int.castRingHom ℂ)).roots = ({(2:ℂ)}:Multiset ℂ) := by
    rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,roots_X_sub_C]
    norm_num
  rw [hr,Multiset.map_singleton,Multiset.sum_singleton] at he
  exact he

/-- The shared cofactor has a root outside the unit disk, hence
cannot pass the uniform real upper-surplus test even though χ_A
divides χ_B. -/
theorem shared_root_unbounded (K : ℝ) :
    ¬ (∀ n : ℕ,0<n → ((jordanNat^n).trace:ℝ) ≤ ((scalarNat^n).trace:ℝ)+K) := by
  intro hb
  have h := cofactor_closed_disk scalarNat jordanNat (X-C (2:ℤ))
    (monic_X_sub_C _) shared_root_factor K hb 2 (by rw [map_sub,aeval_X,aeval_C]; norm_num)
  norm_num [Complex.normSq] at h

end Psc.C4TraceCofactorControls
