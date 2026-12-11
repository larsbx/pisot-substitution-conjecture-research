/- The integral cofactor, all-power trace identity, and Kronecker
composition. The root list is a multiset: repeated roots and the
empty cofactor are both admitted. -/
import C4TracePower
import C4PowerSumBound
import PscVerif.ParikhRank
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Data.List.OfFn

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Psc.C4IntegralCofactor

open scoped IntermediateField
open Polynomial Matrix Module
open Psc.ParikhRank Psc.ParikhIntertwiner Psc.KernelCofactor
open Psc.C4TracePower Psc.C4PowerSumBound

/-- The same rational and integral cofactor of the actual ordered
child system (not a polynomial factor chosen over the complex field).
No strong connectivity or Perron simplicity is needed. -/
theorem integral_kernel_cofactor (S : Psc.Binomial.ChildSystem (Fin 3))
    (hi : Irreducible (incQ S).charpoly)
    (hne : ∀ T ∈ S.C, T.1 ≠ []) (hC : S.C.Nonempty) :
    ∃ f : ℤ[X], f.Monic ∧
      ((Nc S).map (Nat.cast : ℕ → ℤ)).charpoly =
        ((Psc.Incidence.inc S.s).map (Nat.cast : ℕ → ℤ)).charpoly * f ∧
      f.map (Int.castRingHom ℚ) = (kerRestrict (pcQ_ncQ S)).charpoly := by
  classical
  obtain ⟨f, hf⟩ := Psc.ParikhRank.charpoly_dvd_int S hi hne hC
  refine ⟨f, (charpoly_monic _).of_mul_monic_left (hf ▸ charpoly_monic _), hf, ?_⟩
  have hrat := congrArg (Polynomial.map (Int.castRingHom ℚ)) hf
  rw [Polynomial.map_mul, ← Matrix.charpoly_map, ← Matrix.charpoly_map,
    map_natCast_intCast, map_natCast_intCast] at hrat
  have hk := charpoly_eq_mul_kerRestrict (pcQ_ncQ S) (pc_surjective S hi hne hC)
  exact mul_left_cancel₀ (charpoly_monic (incQ S)).ne_zero (hrat.symm.trans hk)

section Matrices
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Casting a characteristic polynomial from a natural matrix through
the integers uses precisely the same literal occurrence matrix. -/
theorem charpoly_cast {R : Type*} [CommRing R] (A : Matrix ι ι ℕ) :
    (A.map (Nat.cast : ℕ → R)).charpoly =
      ((A.map (Nat.cast : ℕ → ℤ)).charpoly).map (Int.castRingHom R) := by
  rw [← Matrix.charpoly_map, map_natCast_intCast]

/-- Cast both the power and the trace, not just the unpowered matrix. -/
theorem trace_cast_pow {R : Type*} [CommRing R] (A : Matrix ι ι ℕ) (n : ℕ) :
    ((A^n).trace : R) = ((A.map (Nat.cast : ℕ → R))^n).trace := by
  change (Nat.castRingHom R) ((A^n).trace) = _
  rw [AddMonoidHom.map_trace]
  exact congrArg Matrix.trace (map_pow ((Nat.castRingHom R).mapMatrix) A n)

/-- Factorization in ℤ[X] becomes an equality of *multisets*, preserving
both internal multiplicities and roots shared by the two factors. -/
theorem cofactor_roots (A : Matrix κ κ ℕ) (B : Matrix ι ι ℕ) (f : ℤ[X])
    (hf : f.Monic)
    (h : (B.map (Nat.cast : ℕ → ℤ)).charpoly =
      (A.map (Nat.cast : ℕ → ℤ)).charpoly * f) :
    ((B.map (Nat.cast : ℕ → ℂ)).charpoly).roots =
      ((A.map (Nat.cast : ℕ → ℂ)).charpoly).roots + (f.map (Int.castRingHom ℂ)).roots := by
  rw [charpoly_cast, h, Polynomial.map_mul, ← charpoly_cast,
    roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (hf.map _).ne_zero)]

/-- The cofactor trace identity over ℂ (also valid at n=0).
The RHS uses the actual natural matrices before casting, so it does
not perform truncated subtraction in ℕ. -/
theorem cofactor_trace (A : Matrix κ κ ℕ) (B : Matrix ι ι ℕ) (f : ℤ[X])
    (hf : f.Monic)
    (h : (B.map (Nat.cast : ℕ → ℤ)).charpoly =
      (A.map (Nat.cast : ℕ → ℤ)).charpoly * f) (n : ℕ) :
    (((f.map (Int.castRingHom ℂ)).roots).map (fun z => z^n)).sum =
      ((B^n).trace : ℂ) - ((A^n).trace : ℂ) := by
  rw [trace_cast_pow B, trace_cast_pow A, trace_pow_roots, trace_pow_roots,
    cofactor_roots A B f hf h, Multiset.map_add, Multiset.sum_add]
  abel

/-- Enumerate by positions in the actual multiset's representative
list. Repeated values carry different indices, and a degree-zero
cofactor has the empty index set. -/
theorem cofactor_real_trace (A : Matrix κ κ ℕ) (B : Matrix ι ι ℕ) (f : ℤ[X])
    (hf : f.Monic)
    (h : (B.map (Nat.cast : ℕ → ℤ)).charpoly =
      (A.map (Nat.cast : ℕ → ℤ)).charpoly * f) (n : ℕ) :
    let l := (f.map (Int.castRingHom ℂ)).roots.toList
    (∑ i : Fin l.length, (l.get i ^ n).re) =
      ((B^n).trace : ℝ) - ((A^n).trace : ℝ) := by
  classical
  dsimp only
  let l := (f.map (Int.castRingHom ℂ)).roots.toList
  change (∑ i : Fin l.length, (l.get i ^ n).re) = _
  have he : (l : Multiset ℂ) = (f.map (Int.castRingHom ℂ)).roots := Multiset.coe_toList _
  have hsum : (List.ofFn fun i : Fin l.length => (l.get i ^ n).re) =
      l.map (fun z : ℂ => (z^n).re) := by
    simpa only [List.get_eq_getElem] using
      List.ofFn_getElem_eq_map l (fun z : ℂ => (z^n).re)
  rw [← List.sum_ofFn, hsum]
  have ht := congrArg Complex.re (cofactor_trace A B f hf h n)
  rw [← he] at ht
  change ((l.map fun z => z^n).sum).re = _ at ht
  have hre (w : List ℂ) : w.sum.re = (w.map Complex.re).sum :=
    map_list_sum Complex.reAddGroupHom w
  rw [hre, List.map_map] at ht
  simpa only [Function.comp_def, Complex.sub_re, Complex.natCast_re] using ht

/-- A uniform one-sided trace surplus bounds *every* complex root of
the monic integral cofactor. No diagonalizability or lower bound. -/
theorem cofactor_closed_disk (A : Matrix κ κ ℕ) (B : Matrix ι ι ℕ) (f : ℤ[X])
    (hf : f.Monic)
    (h : (B.map (Nat.cast : ℕ → ℤ)).charpoly =
      (A.map (Nat.cast : ℕ → ℤ)).charpoly * f)
    (K : ℝ) (hbound : ∀ n : ℕ, 0 < n → ((B^n).trace : ℝ) ≤ ((A^n).trace : ℝ) + K)
    (z : ℂ) (hz : aeval z f = 0) : Complex.normSq z ≤ 1 := by
  classical
  let l := (f.map (Int.castRingHom ℂ)).roots.toList
  have hd := cofactor_disk_of_surplus (fun i : Fin l.length => l.get i)
    (fun n => ((B^n).trace : ℝ)) (fun n => ((A^n).trace : ℝ)) K
    (fun n _ => cofactor_real_trace A B f hf h n) hbound
  have hzmem : z ∈ l := by
    apply Multiset.mem_toList.mpr
    apply (mem_roots (hf.map (Int.castRingHom ℂ)).ne_zero).2
    change eval z (f.map (Int.castRingHom ℂ)) = 0
    simpa [aeval_def, eval_map] using hz
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hzmem
  simpa only [hi] using hd i

end Matrices

/-- A ring homomorphism preserves evaluation of an integer
polynomial. In particular every number-field embedding does. -/
theorem int_aeval_hom {L K : Type*} [CommRing L] [CommRing K]
    (φ : L →+* K) (f : ℤ[X]) (z : L) :
    φ (aeval z f) = aeval (φ z) f := by
  have h : (algebraMap ℤ K).comp (RingHom.id ℤ) = φ.comp (algebraMap ℤ L) := by
    ext n
    simp
  simpa only [Polynomial.map_id] using map_aeval_eq_aeval_map h f z

/-- Kronecker for a root in *any* rational field extension.
Only the simple number field generated by that particular root is
embedded into ℂ; the whole extension need not embed into ℂ. -/
theorem integral_root_neutral {L : Type*} [Field L] [Algebra ℚ L]
    (f : ℤ[X]) (hf : f.Monic)
    (hdisk : ∀ z : ℂ, aeval z f = 0 → Complex.normSq z ≤ 1)
    (z : L) (hz : aeval z f = 0) :
    z = 0 ∨ ∃ k : ℕ, 0 < k ∧ z^k = 1 := by
  by_cases h0 : z = 0
  · exact Or.inl h0
  right
  have hQ : IsIntegral ℚ z := by
    refine ⟨f.map (algebraMap ℤ ℚ), hf.map _, ?_⟩
    change aeval z (f.map (algebraMap ℤ ℚ)) = 0
    rwa [Polynomial.aeval_map_algebraMap]
  let p : ℚ[X] := minpoly ℚ z
  have : Fact (Irreducible p) := ⟨minpoly.irreducible hQ⟩
  let K := AdjoinRoot p
  let x : K := AdjoinRoot.root p
  let φ : K →+* L := (AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ L) z
    (minpoly.aeval ℚ z)).toRingHom
  have hx : φ x = z := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hx0 : x ≠ 0 := by intro he; apply h0; rw [← hx, he, map_zero]
  have hroot : aeval x f = 0 := by
    have hh := int_aeval_hom φ f x
    rw [hx, hz] at hh
    exact φ.injective (hh.trans (map_zero φ).symm)
  have hxi : IsIntegral ℤ x := ⟨f, hf, hroot⟩
  have hb : ∀ ψ : K →+* ℂ, ‖ψ x‖ ≤ 1 := by
    intro ψ
    have hr : aeval (ψ x) f = 0 :=
      (int_aeval_hom ψ f x).symm.trans ((congrArg ψ hroot).trans (map_zero ψ))
    have hb := hdisk (ψ x) hr
    rw [Complex.normSq_eq_norm_sq] at hb
    nlinarith [norm_nonneg (ψ x)]
  obtain ⟨k, hk, he⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hx0 hxi hb
  refine ⟨k, hk, ?_⟩
  simpa only [map_pow, hx, map_one] using congrArg φ he

/-- TT's spectral conclusion from the actual integral factorization
and a one-sided trace surplus. The conclusion holds over arbitrary
rational extensions, as required by the strict tensor wall. -/
theorem support_of_surplus {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℕ) (B : Matrix ι ι ℕ) (f : ℤ[X])
    (hf : f.Monic)
    (h : (B.map (Nat.cast : ℕ → ℤ)).charpoly =
      (A.map (Nat.cast : ℕ → ℤ)).charpoly * f)
    (K : ℝ) (hb : ∀ n : ℕ, 0<n → ((B^n).trace : ℝ) ≤ ((A^n).trace : ℝ) + K)
    {L : Type*} [Field L] [Algebra ℚ L] (z : L)
    (hz : aeval z (B.map (Nat.cast : ℕ → ℚ)).charpoly = 0) :
    aeval z (A.map (Nat.cast : ℕ → ℚ)).charpoly = 0 ∨
      z = 0 ∨ ∃ k : ℕ, 0 < k ∧ z^k = 1 := by
  have he := congrArg (Polynomial.map (Int.castRingHom ℚ)) h
  rw [Polynomial.map_mul, ← charpoly_cast, ← charpoly_cast] at he
  rw [he, map_mul, mul_eq_zero] at hz
  rcases hz with hzM | hzf
  · exact Or.inl hzM
  · right
    apply integral_root_neutral f hf (cofactor_closed_disk A B f hf h K hb) z
    simpa only [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap] using hzf

end Psc.C4IntegralCofactor
