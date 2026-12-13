import Pisot.AlignedEstimate
import BestPeresMetricParcel
import BestPeresBalancedExtension
import C4PotentialQuantitative
import BestPeresBHArithmetic

/-! Exact metric and arithmetic interface to the pinned Best–Peres word source.
The shared estimate proposition is an explicit hypothesis in this native
toolchain; the original source proof is checked separately, with its own
literature dependencies. -/
namespace Psc.BestPeresSourceBinding

open Psc.Binomial Psc.Incidence Psc.Descendants
open Psc.OccurrenceNewborn Psc.OccurrenceTransport Psc.OccurrenceSuccessor
open Psc.BestPeresTransfer Psc.BestPeresReverse Psc.BestPeresBalancedExtension
open Matrix Polynomial
open scoped BigOperators

def sourceSubst (s : Fin 3 → Word) (hne : ∀ a, s a ≠ []) : Pisot.Subst 3 :=
  ⟨s,hne⟩

theorem substWord_eq (σ : Pisot.Subst 3) :
    Pisot.substWord σ = subst σ.word := by
  funext w
  rfl

theorem length_eq (ℓ : Fin 3 → ℝ) (w : Word) :
    Pisot.lengthH ℓ w = physicalLength ℓ w := by
  induction w with
  | nil => simp [Pisot.lengthH]
  | cons a w ih =>
    simp only [Pisot.lengthH, List.map_cons, List.sum_cons, physicalLength_cons]
    rw [← ih]
    rfl

theorem tagged_eq (ℓ : Fin 3 → ℝ) (w : Word) :
    Pisot.tagged ℓ w = nativeTags ℓ w := by
  apply List.ext_getElem
  · simp [Pisot.tagged, nativeTags]
  · intro i hi hj
    simp only [Pisot.tagged, List.getElem_map, List.getElem_zipIdx, zero_add,
      nativeTags, List.getElem_ofFn, length_eq]

theorem lcs_eq {α : Type*} (u v : List α) : Pisot.lcs u v = lcs u v := by
  rfl

theorem edit_eq_count (ℓ : Fin 3 → ℝ) (hp : ∀ a, 0 < ℓ a)
    (u v : Word) (hlen : u.length = v.length) :
    Pisot.edit (Pisot.tagged ℓ u) (Pisot.tagged ℓ v) = (unmatchedCount ℓ u v : ℝ) := by
  unfold Pisot.edit
  rw [tagged_eq, tagged_eq, lcs_eq]
  simpa only [nativeTags, List.length_ofFn] using edit_eq_forward_count ℓ hp u v hlen

/-- Both complete substituted tracks have equal length, not merely equal
geometric span. -/
theorem aligned_eq_count (σ : Pisot.Subst 3) (ℓ : Fin 3 → ℝ)
    (hp : ∀ a, 0 < ℓ a) (a b : Fin 3) (k : ℕ) :
    Pisot.aligned σ ℓ a b k =
      (unmatchedCount ℓ ((subst σ.word)^[k] [a,b]) ((subst σ.word)^[k] [b,a]) : ℝ) := by
  unfold Pisot.aligned
  rw [substWord_eq]
  have hb : Equiv1 ([a,b] : Word) [b,a] := by
    intro c
    simp [List.count_cons, Nat.add_comm]
  exact edit_eq_count ℓ hp _ _ (equiv1_iterate_subst σ.word k hb).length_eq

theorem matrix_rat_eq (σ : Pisot.Subst 3) :
    (Pisot.matrix σ).map (fun n => (n : ℚ)) =
      ((inc σ.word).map (Nat.cast : ℕ → ℚ)).transpose := by
  ext i j
  simp [Pisot.matrix, inc_apply]

theorem charpoly_eq (σ : Pisot.Subst 3) :
    ((Pisot.matrix σ).map (fun n => (n : ℚ))).charpoly =
      ((inc σ.word).map (Nat.cast : ℕ → ℚ)).charpoly := by
  rw [matrix_rat_eq, Matrix.charpoly_transpose]

theorem source_lengths (σ : Pisot.Subst 3) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hp : ∀ a, 0 < ℓ a)
    (hs : ∀ a, physicalLength ℓ (σ.word a) = β * ℓ a) :
    Pisot.Lengths σ β ℓ := by
  refine ⟨hp, fun i => ?_⟩
  simpa [Pisot.matrix, physicalLength, dotProduct, mul_comm] using hs i

/-- Build the actual upstream IrredPisot predicate from the native
column-incidence scaling and companion-root bound, without a unit
determinant assumption. -/
theorem source_irredPisot (σ : Pisot.Subst 3) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hp : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hs : ∀ a, physicalLength ℓ (σ.word a) = β * ℓ a)
    (hirr : Irreducible ((inc σ.word).map (Nat.cast : ℕ → ℚ)).charpoly)
    (hc : ∀ z : ℂ, aeval z ((inc σ.word).map (Nat.cast : ℕ → ℚ)).charpoly = 0 →
      z ≠ (β : ℂ) → ‖z‖ < 1) :
    Pisot.IrredPisot σ β := by
  have hb0 : ((inc σ.word).map (Nat.cast : ℕ → ℝ)).charpoly.eval β = 0 :=
    Psc.ConcentrationAlgebra.isRoot_of_left_eigen _ β ℓ
      (fun e => (hp 0).ne' (congrFun e 0))
      (Psc.BHPisotFiniteBPA.left_eigen_of_scaling σ.word ℓ β hs)
  have hbq : aeval β ((inc σ.word).map (Nat.cast : ℕ → ℚ)).charpoly = 0 := by
    rw [Psc.GeometricFPisot.aeval_charpoly]
    exact hb0
  have hm : minpoly ℚ β = ((inc σ.word).map (Nat.cast : ℕ → ℚ)).charpoly :=
    (minpoly.eq_of_irreducible_of_monic hirr hbq (Matrix.charpoly_monic _)).symm
  have hint : IsIntegral ℤ β := by
    refine ⟨((inc σ.word).map (Nat.cast : ℕ → ℤ)).charpoly, Matrix.charpoly_monic _, ?_⟩
    have he : ((inc σ.word).map (Nat.cast : ℕ → ℤ)).map (algebraMap ℤ ℝ) =
        (inc σ.word).map (Nat.cast : ℕ → ℝ) := by
      ext; simp
    rw [← eval_map, ← Matrix.charpoly_map, he]
    exact hb0
  unfold Pisot.IrredPisot
  rw [charpoly_eq]
  exact ⟨hirr, hbq, hβ, hint, fun z hz hne => hc z (by simpa only [hm] using hz) hne⟩

/-- Bind the shared source proposition to the actual native uniform
count inequality. Nonnegativity of C follows already at depth zero. -/
theorem source_estimate_to_swap (H : Pisot.AlignedEstimate) (σ : Pisot.Subst 3)
    (ℓ : Fin 3 → ℝ) (β : ℝ) (hP : Pisot.IrredPisot σ β)
    (hL : Pisot.Lengths σ β ℓ) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ε < 1 ∧ SwapBound σ.word ℓ β C ε := by
  obtain ⟨C, ε, he, he1, hbound⟩ := H σ β hP ℓ hL
  have hp := hL.1
  have hz := hbound 0 1 (by decide) 0
  rw [aligned_eq_count σ ℓ hp] at hz
  have hn : 0 ≤ 2 * (unmatchedCount ℓ ((subst σ.word)^[0] [0,1])
      ((subst σ.word)^[0] [1,0]) : ℝ) := by positivity
  have hC : 0 ≤ C := by
    exact hn.trans (by simpa using hz)
  refine ⟨C, ε, hC, he, he1, fun a b hab k => ?_⟩
  simpa only [aligned_eq_count σ ℓ hp] using hbound a b hab k

/-- Positive native roof scaling already forces nonempty literal images. -/
theorem image_nonempty (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hp : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hs : ∀ a, physicalLength ℓ (s a) = β * ℓ a) :
    ∀ a, s a ≠ [] := by
  intro a he
  have h := hs a
  rw [he, physicalLength_nil] at h
  exact (ne_of_gt (mul_pos (lt_trans zero_lt_one hβ) (hp a))) h.symm

theorem balanced_estimates_from_source (H : Pisot.AlignedEstimate)
    (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hp : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hs : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hirr : Irreducible ((inc s).map (Nat.cast : ℕ → ℚ)).charpoly)
    (hc : ∀ z : ℂ, aeval z ((inc s).map (Nat.cast : ℕ → ℚ)).charpoly = 0 →
      z ≠ (β : ℂ) → ‖z‖ < 1) :
    ∀ T : WordPair, Equiv1 T.1 T.2 → BestPeresEstimate s ℓ β T := by
  let σ := sourceSubst s (image_nonempty s ℓ β hp hβ hs)
  obtain ⟨C, ε, hC, he, he1, hswap⟩ :=
    source_estimate_to_swap H σ ℓ β
      (source_irredPisot σ ℓ β hp hβ hs hirr hc) (source_lengths σ ℓ β hp hs)
  exact fun T hb => all_balanced_estimate s ℓ β C ε hp hβ hC he he1 hs hswap T hb

/-- Source-bound positivity of every integral positive-interior packet.
The estimate proposition remains an explicit input, never a native axiom. -/
theorem potential_productive_from_source (H : Pisot.AlignedEstimate)
    (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hp : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hs : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hirr : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
    (hc : ∀ z : ℂ, aeval z ((inc s).map (Nat.castRingHom ℚ)).charpoly = 0 →
      z ≠ (β : ℂ) → ‖z‖ < 1)
    {p : Packet} (hp' : p.Interior ℓ) :
    ∃ q, Relation.ReflTransGen (InteriorStep s ℓ) p q ∧ q.Diagonal := by
  exact Psc.C4PotentialQuantitative.potential_productive_of_estimate
    s ℓ β hp hβ hs hirr (Psc.BestPeresBHBounds.rational_left_eigen_of_scaling s ℓ β hs)
    (balanced_estimates_from_source H s ℓ β hp hβ hs hirr hc) hp'

/-- The actual finite native Pisot packet cover and all-packet source
productivity yield termination for each fixed irreducible balanced block. -/
theorem terminates_from_source (H : Pisot.AlignedEstimate)
    (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hp : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hs : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hirr : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
    (hc : ∀ z : ℂ, aeval z ((inc s).map (Nat.castRingHom ℚ)).charpoly = 0 →
      z ≠ (β : ℂ) → ‖z‖ < 1)
    (T : WordPair) (hT : Psc.Reduction.IsBlock T) :
    Psc.StrictSystem.TerminatesWithCoincidence s T := by
  apply Psc.BHPisotFiniteBPA.terminates_of_pisot_all_source_exit
    s ℓ β hp (lt_trans zero_lt_one hβ) hs hirr hc _ T hT
  intro p hp'
  obtain ⟨q, hpath, hd⟩ := potential_productive_from_source H s ℓ β hp hβ hs hirr hc hp'
  exact ⟨q, hpath, hd.1, hd.2⟩

end Psc.BestPeresSourceBinding
