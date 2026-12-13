/-
A complete literal strict system forces fast normalized Laurent growth.
Only the actual native cut-pair theorem and the upstream closed-chain
comparison/positive-parent argument are used. No spectral or G1 import.
-/
import PaperLibG1WordBinding
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeIndependent
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeFiniteComparison
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.CycleComparisonGrowth
import PscVerif.StrictSystemCore

namespace Psc.LaurentStrictObstruction

open PaperLib.Pisot.Native PaperLib.Pisot.Strip
open Psc.Binomial
open Psc.StrictSystem (StrictSystem CutPair StrongCoincidenceWitness)
open Filter
open scoped Topology BigOperators

noncomputable section
local instance : AlphabetSize 3 := ⟨by decide⟩
local notation "W" => List (Fin 3)

/-- The literal balanced-prefix condition is exactly population equality. -/
theorem population_eq_of_balanced {u v : W} (h : Equiv1 u v) :
    population u = population v := by
  funext a
  rw [population_apply_count, population_apply_count, h a]

theorem balanced_of_population_eq {u v : W} (h : population u = population v) :
    Equiv1 u v := by
  intro a
  have ha := congrFun h a
  rw [population_apply_count, population_apply_count] at ha
  exact_mod_cast ha

theorem balanced_literal_chain_closed (u v : W) (h : Equiv1 u v) :
    boundary (wordChain 0 u - wordChain 0 v) = 0 := by
  have he := population_eq_of_balanced h
  simp [boundary_sub, boundary_wordChain, he]

/-- Disjointness is not imposed on an abstract graph: a common positioned
descendant would give a prohibited literal witness for an actual cut pair. -/
theorem cutPair_disjoint (s : Fin 3 → W) (C : Finset (W × W))
    (hs : StrictSystem s C) {i j : Fin 3} (hc : CutPair C i j) :
    DisjointParentDescendants s i j 0 := by
  intro n E htop hbot
  obtain ⟨z,a⟩ := E
  rw [iterate_pushPopulation_zero] at hbot
  obtain ⟨p,q,hp,hz⟩ := (mem_occurrences_iff 0 z (iterWord s n [i]) a).1 htop
  obtain ⟨p',q',hp',hz'⟩ := (mem_occurrences_iff 0 z (iterWord s n [j]) a).1 hbot
  have he : population p = population p' := by
    simpa only [zero_add] using hz.symm.trans hz'
  apply hs.not_witness hc
  refine ⟨n,p,q,p',q',a,?_,?_,balanced_of_population_eq he⟩
  · rw [← Psc.ExternalStationary.iterate_agrees]
    exact hp
  · rw [← Psc.ExternalStationary.iterate_agrees]
    exact hp'

theorem common_origin_positive_overlap (s : Fin 3 → W) (β : ℝ)
    (ℓ : Fin 3 → ℝ) (hℓ : IsPerronLength s β ℓ) (i j : Fin 3) :
    PositiveParentOverlap ℓ i j 0 := by
  refine ⟨0, min (ℓ i) (ℓ j), lt_min (hℓ.1 i) (hℓ.1 j), le_rfl,
    min_le_left _ _, ?_, ?_⟩
  · simp
  · simpa using min_le_right (ℓ i) (ℓ j)

/-- The actual strict system provides an actual closed fast-growth cycle.
This preliminary endpoint only needs positive expansion and Perron lengths. -/
theorem strictSystem_fast_cycle (s : Fin 3 → W) (β : ℝ) (ℓ : Fin 3 → ℝ)
    (hβ : 0 < β) (hl : IsPerronLength s β ℓ)
    (C : Finset (W × W)) (hs : StrictSystem s C) :
    ∃ D : Chain, D ≠ 0 ∧ boundary D = 0 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
        c * β ^ n ≤ chainL1 ((edgeSubstitution s)^[n] D) := by
  obtain ⟨i,j,hij⟩ := hs.exists_cutPair
  exact fast_cycle_of_disjoint_parents s β ℓ hβ hl i j 0
    (common_origin_positive_overlap s β ℓ hl i j) (cutPair_disjoint s C hs hij)

/-- Actual Laurent cyclicity transfers the obstruction to *every specified*
nonzero closed chain. The positive constant is allowed to depend on the chain
and substitution; no uniform-in-substitution effectiveness is asserted. -/
theorem strictSystem_forces_fast_closed_chain (s : Fin 3 → W) (β : ℝ) (ℓ : Fin 3 → ℝ)
    (hP : IsIrreduciblePisot s β) (hl : IsPerronLength s β ℓ)
    (C : Finset (W × W)) (hs : StrictSystem s C)
    (A : Chain) (hne : A ≠ 0) (hA : boundary A = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ,
      ε * β ^ n ≤ chainL1 ((edgeSubstitution s)^[n] A) := by
  obtain ⟨D,_,hD,c,hc,hfast⟩ := strictSystem_fast_cycle s β ℓ
    (zero_lt_one.trans hP.2.1) hl C hs
  obtain ⟨K,hK,hcompare⟩ := native_cycle_comparison_from_finite_independence s β ℓ hP hl
    (Fintype.card (Fin 3) - 1) (by decide) A D hA hD
    (native_initial_iterates_fraction_independent s β ℓ hP hl A hne)
  refine ⟨c / K,div_pos hc hK,fun n => ?_⟩
  calc
    (c / K) * β ^ n = (c * β ^ n) / K := by ring
    _ ≤ chainL1 ((edgeSubstitution s)^[n] A) := (div_le_iff₀ hK).2
      (by simpa only [mul_comm] using (hfast n).trans (hcompare n))

/-- Exclusion from a supplied nonzero closed chain of subinflationary
growth. The small-cycle existence theorem is a separate source obligation. -/
theorem no_strictSystem_of_small_closed_chain (s : Fin 3 → W) (β : ℝ) (ℓ : Fin 3 → ℝ)
    (hP : IsIrreduciblePisot s β) (hl : IsPerronLength s β ℓ)
    (A : Chain) (hne : A ≠ 0) (hA : boundary A = 0)
    (hsmall : Tendsto (fun n : ℕ ↦ chainL1 ((edgeSubstitution s)^[n] A) / β ^ n)
      atTop (𝓝 0)) (C : Finset (W × W)) :
    ¬ StrictSystem s C := by
  intro hs
  obtain ⟨ε,hε,hfast⟩ := strictSystem_forces_fast_closed_chain s β ℓ hP hl C hs A hne hA
  have hβ : 0 < β := zero_lt_one.trans hP.2.1
  have hle : ε ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hsmall
    (Eventually.of_forall fun n ↦ (le_div_iff₀ (pow_pos hβ n)).mpr (hfast n))
  exact hε.not_ge hle

end
end Psc.LaurentStrictObstruction

#print axioms Psc.LaurentStrictObstruction.population_eq_of_balanced
#print axioms Psc.LaurentStrictObstruction.balanced_of_population_eq
#print axioms Psc.LaurentStrictObstruction.balanced_literal_chain_closed
#print axioms Psc.LaurentStrictObstruction.cutPair_disjoint
#print axioms Psc.LaurentStrictObstruction.common_origin_positive_overlap
#print axioms Psc.LaurentStrictObstruction.strictSystem_fast_cycle
#print axioms Psc.LaurentStrictObstruction.strictSystem_forces_fast_closed_chain
#print axioms Psc.LaurentStrictObstruction.no_strictSystem_of_small_closed_chain
