/-
# Exact intermediate correspondence, not a second stationary proof.
The native word and wedge declarations are recompiled from their actual source
with PaperLib in its pinned Lean environment. No spectral endpoint is imported.
-/
import PaperLibG1WordBinding
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeFastPairing
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeIndependent
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeFiniteComparison
import PscVerif.Intertwiner2
import PscVerif.OccurrenceTransport

noncomputable section
namespace Psc.IntermediateCorrespondence

open PaperLib.Pisot.Native
open PaperLib.Pisot.Strip
open Psc.Binomial Matrix
open Psc.OccurrenceTransport (Mark parikhZ)
open scoped BigOperators Matrix

local instance : AlphabetSize 3 := ⟨by decide⟩
local notation "W" => List (Fin 3)

theorem population_parikhZ (w : W) : population w = parikhZ w := by
  funext a
  exact population_apply_count w a

theorem population_eq_iff_equiv1 (u v : W) : population u = population v ↔ Equiv1 u v := by
  rw [population_parikhZ, population_parikhZ]
  exact ⟨Psc.OccurrenceTransport.equiv1_of_parikhZ_eq,
    Psc.OccurrenceTransport.parikhZ_eq_of_equiv1⟩

/-- A nonzero coefficient is precisely a genuine marked native occurrence:
both prefix and suffix are retained by the native Mark. -/
theorem coeff_ne_zero_iff_mark (z x : Population) (w : W) (a : Fin 3) :
    (wordChain z w a).coeff x ≠ 0 ↔
      ∃ m : Mark w, m.letter = a ∧ x = z + parikhZ m.before := by
  rw [wordChain_coeff_ne_zero_iff, mem_occurrences_iff]
  constructor
  · rintro ⟨p,q,h,hx⟩
    exact ⟨⟨p,a,q,h⟩, rfl, by simpa only [population_parikhZ] using hx⟩
  · rintro ⟨m,hm,hx⟩
    exact ⟨m.before,m.after,by simpa only [hm] using m.split,
      by simpa only [population_parikhZ] using hx⟩

theorem iterated_coeff_ne_zero_iff_mark (s : Fin 3 → W) (n : ℕ)
    (z x : Population) (w : W) (a : Fin 3) :
    ((edgeSubstitution s)^[n] (wordChain z w) a).coeff x ≠ 0 ↔
      ∃ m : Mark ((subst s)^[n] w),
        m.letter = a ∧ x = (pushPopulation s)^[n] z + parikhZ m.before := by
  rw [iterate_edgeSubstitution_wordChain, Psc.ExternalStationary.iterate_agrees,
    coeff_ne_zero_iff_mark]

/-- The actual prefix-matrix column, with the same occurrence convention. -/
theorem prefixMatrix_coeff_ne_zero_iff_mark (s : Fin 3 → W)
    (a j : Fin 3) (x : Population) :
    (prefixMatrix s a j).coeff x ≠ 0 ↔
      ∃ m : Mark (s j), m.letter = a ∧ x = parikhZ m.before := by
  rw [prefixMatrix_def, coeff_ne_zero_iff_mark]
  simp only [zero_add]

/-- Top minus bottom, with a shared lattice origin rather than two independent
translations. The boundary detects Parikh balance. -/
def pairChain (z : Population) (u v : W) : Chain :=
  wordChain z u - wordChain z v

theorem closed_iff_equiv1 (u v : W) : boundary (pairChain 0 u v) = 0 ↔ Equiv1 u v := by
  rw [pairChain, boundary_sub, boundary_wordChain, boundary_wordChain]
  simp only [zero_add]
  rw [← population_eq_iff_equiv1]
  constructor
  · intro h
    have he := sub_eq_zero.mp h
    have hm : monomial (population u) = monomial (population v) := by
      simpa only [sub_add_cancel] using congrArg (fun p : Laurent => p + monomial 0) he
    by_contra hne
    have hc := congrArg (fun p : Laurent => p.coeff (population u)) hm
    simp [monomial_def, hne] at hc
  · intro h
    rw [h, sub_self]

/-- Zeroth moment is exactly native balance at each label. -/
theorem augmentation_pairChain (z : Population) (u v : W) (a : Fin 3) :
    augmentation (pairChain z u v a) = (u.count a : ℚ) - (v.count a : ℚ) := by
  simp only [pairChain, Pi.sub_apply, map_sub, augmentation_wordChain]

/-- Repeated labels are distinct at distinct population positions; signed
coefficients are the difference of the two actual occurrence indicators. -/
theorem pairChain_coeff (z x : Population) (u v : W) (a : Fin 3) :
    (pairChain z u v a).coeff x =
      ((occurrences z u).count (x,a) : ℚ) - ((occurrences z v).count (x,a) : ℚ) := by
  simp only [pairChain, Pi.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    wordChain_coeff]

theorem pairChain_swap (z : Population) (u v : W) :
    pairChain z v u = - pairChain z u v := by
  unfold pairChain
  abel

theorem pairChain_iterate (s : Fin 3 → W) (n : ℕ) (z : Population) (u v : W) :
    (edgeSubstitution s)^[n] (pairChain z u v) =
      pairChain ((pushPopulation s)^[n] z) ((subst s)^[n] u) ((subst s)^[n] v) := by
  simp only [pairChain, iterate_edgeSubstitution_sub, iterate_edgeSubstitution_wordChain,
    Psc.ExternalStationary.iterate_agrees]

theorem pairChain_step (s : Fin 3 → W) (z : Population) (u v : W) :
    edgeSubstitution s (pairChain z u v) =
      pairChain (pushPopulation s z) (subst s u) (subst s v) := by
  simp only [pairChain, edgeSubstitution_sub, edgeSubstitution_wordChain,
    Psc.ExternalStationary.substitute_agrees]

theorem pairChain_append (z : Population) (u v x y : W) (h : Equiv1 u v) :
    pairChain z (u ++ x) (v ++ y) =
      pairChain z u v + pairChain (z + parikhZ u) x y := by
  have he := (population_eq_iff_equiv1 u v).2 h
  unfold pairChain
  rw [wordChain_append, wordChain_append, ← he, population_parikhZ]
  abel

/-- Translation remembers the actual ordered child prefix, even if two children
have identical labels. This is a sum of positioned chains, not a set of states. -/
def orderedChainSum (z : Population) : List (W × W) → Chain
  | [] => 0
  | T :: ts => pairChain z T.1 T.2 + orderedChainSum (z + parikhZ T.1) ts

theorem orderedChainSum_eq (z : Population) (ts : List (W × W))
    (h : ∀ T ∈ ts, Equiv1 T.1 T.2) :
    orderedChainSum z ts =
      pairChain z (ts.map Prod.fst).flatten (ts.map Prod.snd).flatten := by
  induction ts generalizing z with
  | nil => simp [orderedChainSum, pairChain]
  | cons T ts ih =>
    have ht := h T (by simp)
    have hs : ∀ U ∈ ts, Equiv1 U.1 U.2 := fun U hU => h U (by simp [hU])
    simp only [orderedChainSum, List.map_cons, List.flatten_cons]
    rw [pairChain_append z T.1 T.2 _ _ ht, ih _ hs]

/-- The canonical complete reduction, not an assumed abstract carrier, refines
the substituted signed chain into precisely its positioned native children. -/
theorem pairChain_step_red (s : Fin 3 → W) (u v : W) (h : Equiv1 u v) :
    edgeSubstitution s (pairChain 0 u v) =
      orderedChainSum 0 (Psc.Reduction.red (subst s u) (subst s v)) := by
  have hb := Psc.Reduction.equiv1_subst s h
  have hc : ∀ T ∈ Psc.Reduction.red (subst s u) (subst s v), Equiv1 T.1 T.2 :=
    fun T hT => (Psc.Reduction.red_isBlock hb T hT).2.1
  rw [pairChain_step, map_zero, orderedChainSum_eq 0 _ hc,
    Psc.Reduction.red_top hb.length_eq, Psc.Reduction.red_bot hb.length_eq]

/-- PaperLib's actual linear edge score with the coordinate of the prefix as
weight, not a surrogate defect. Its values below equal exact integer casts. -/
def prefixMoment (a b : Fin 3) (C : Chain) : ℝ :=
  edgeScore (fun e => if e.2 = b then (e.1 a : ℝ) else 0) C

set_option maxRecDepth 10000 in
theorem prefixMoment_wordChain (a b : Fin 3) (z : Population) (w : W) :
    prefixMoment a b (wordChain z w) =
      (n2 w a b : ℝ) + (z a : ℝ) * (w.count b : ℝ) := by
  induction w generalizing z with
  | nil =>
      unfold prefixMoment
      rw [wordChain_nil, edgeScore_zero]
      simp [n2]
  | cons c w ih =>
    unfold prefixMoment at *
    rw [wordChain_cons, edgeScore_add, edgeScore_edge, ih]
    have hs : step c a = if c = a then 1 else 0 := by
      by_cases hc : c = a
      · subst c
        simp [step_def]
      · simp [step_def, hc, Ne.symm hc]
    simp only [n2, List.count_cons, Pi.add_apply, hs]
    by_cases ha : c = a <;> by_cases hb : c = b <;>
      by_cases hab : a = b <;> by_cases hba : b = a <;>
      simp [ha, hb, hab, hba] <;> push_cast <;> ring

theorem prefixMoment_pairChain (a b : Fin 3) (z : Population) (u v : W)
    (h : Equiv1 u v) :
    prefixMoment a b (pairChain z u v) = (Psc.Intertwiner2.K2 u v a b : ℝ) := by
  unfold pairChain prefixMoment
  rw [edgeScore_sub]
  change prefixMoment a b (wordChain z u) - prefixMoment a b (wordChain z v) = _
  rw [prefixMoment_wordChain, prefixMoment_wordChain, h b]
  unfold Psc.Intertwiner2.K2
  push_cast
  ring

/-- This is the actual native wedge2 theorem transported to the PaperLib
operator. We do not equate wedge dimension with fraction-field dimension. -/
theorem prefixMoment_wedge_step (s : Fin 3 → W) (u v : W) (h : Equiv1 u v)
    (i : Fin 3) :
    prefixMoment (Psc.Cyclicity.pairFst i) (Psc.Cyclicity.pairSnd i)
      (edgeSubstitution s (pairChain 0 u v)) =
      ((Psc.Cyclicity.wedge2 ((Psc.Incidence.inc s).map (Nat.cast : ℕ → ℤ))
        *ᵥ Psc.Intertwiner2.kw u v) i : ℝ) := by
  rw [pairChain_step, prefixMoment_pairChain _ _ _ _ _ (Psc.Reduction.equiv1_subst s h)]
  change (Psc.Intertwiner2.kw (subst s u) (subst s v) i : ℝ) = _
  rw [Psc.Intertwiner2.kw_subst s h]

theorem pairChain_nonzero_of_defect (u v : W) (h : Equiv1 u v) (a b : Fin 3)
    (hne : Psc.Intertwiner2.K2 u v a b ≠ 0) : pairChain 0 u v ≠ 0 := by
  intro hz
  have hz' : prefixMoment a b (pairChain 0 u v) = 0 := by
    rw [hz]
    exact edgeScore_zero _
  have hm := (prefixMoment_pairChain a b 0 u v h).symm.trans hz'
  exact hne (by exact_mod_cast hm)

/-- In the ternary case the two initial iterates of a nonzero literal
closed cycle span every literal closed cycle over PaperLib's fraction field.
The spanning vectors on the right are actual native substituted words. -/
theorem literal_two_iterates_span (s : Fin 3 → W) (β : ℝ) (ℓ : Fin 3 → ℝ)
    (hP : IsIrreduciblePisot s β) (hℓ : IsPerronLength s β ℓ)
    (u v x y : W) (huv : Equiv1 u v) (hxy : Equiv1 x y)
    (hne : pairChain 0 u v ≠ 0) :
    (fun i : Fin 3 => algebraMap Laurent (FractionRing Laurent) (pairChain 0 x y i)) ∈
      Submodule.span (FractionRing Laurent) (Set.range (fun t : Fin 2 => fun i : Fin 3 =>
        algebraMap Laurent (FractionRing Laurent)
          (pairChain 0 ((subst s)^[t.val] u) ((subst s)^[t.val] v) i))) := by
  have hf := native_initial_iterates_fraction_independent s β ℓ hP hℓ (pairChain 0 u v) hne
  have hcard : Fintype.card Letter - 1 = 2 := by decide
  rw [hcard] at hf
  have hf' : LinearIndependent (FractionRing Laurent) (fun t : Fin 2 => fun i : Fin 3 =>
      algebraMap Laurent (FractionRing Laurent) ((edgeSubstitution s)^[t.val] (pairChain 0 u v) i)) := hf
  have hs := native_closed_mem_fraction_iterate_span s 2 (by decide)
    (pairChain 0 u v) (pairChain 0 x y) ((closed_iff_equiv1 u v).2 huv)
    ((closed_iff_equiv1 x y).2 hxy) hf'
  simpa only [pairChain_iterate, iterate_pushPopulation_zero] using hs

/-- The exact all-depth finite-cycle comparison, instantiated on real native
pairs. Nonzero cycle is explicit; it does not follow from arbitrary rank data. -/
theorem literal_cycle_comparison (s : Fin 3 → W) (β : ℝ) (ℓ : Fin 3 → ℝ)
    (hP : IsIrreduciblePisot s β) (hℓ : IsPerronLength s β ℓ)
    (u v x y : W) (huv : Equiv1 u v) (hxy : Equiv1 x y)
    (hne : pairChain 0 u v ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      chainL1 (pairChain 0 ((subst s)^[n] x) ((subst s)^[n] y)) ≤
        K * chainL1 (pairChain 0 ((subst s)^[n] u) ((subst s)^[n] v)) := by
  obtain ⟨K,hK,hbound⟩ := native_cycle_comparison_from_finite_independence s β ℓ hP hℓ
    (Fintype.card (Fin 3) - 1) (by decide)
    (pairChain 0 u v) (pairChain 0 x y) ((closed_iff_equiv1 u v).2 huv)
    ((closed_iff_equiv1 x y).2 hxy)
    (native_initial_iterates_fraction_independent s β ℓ hP hℓ (pairChain 0 u v) hne)
  refine ⟨K,hK,fun n => ?_⟩
  simpa only [pairChain_iterate, iterate_pushPopulation_zero] using hbound n

/-- The same quantitative comparison with PSC's actual incidence root and
length predicates, no stationarity spectral premise and no determinant guard. -/
theorem literal_cycle_comparison_native (s : Fin 3 → W) (β : ℝ) (ℓ : Fin 3 → ℝ)
    (hP : Irreducible ((Psc.Incidence.inc s).map (Nat.castRingHom ℚ)).charpoly ∧
      1 < β ∧
      ((Psc.Incidence.inc s).map (Nat.castRingHom ℚ)).charpoly.eval₂
        (algebraMap ℚ ℂ) (β : ℂ) = 0 ∧
      ∀ z : ℂ, ((Psc.Incidence.inc s).map (Nat.castRingHom ℚ)).charpoly.eval₂
        (algebraMap ℚ ℂ) z = 0 → z ≠ (β : ℂ) → 0 < ‖z‖ ∧ ‖z‖ < 1)
    (hl : Psc.ExternalStationary.PscPerronLength s β ℓ)
    (u v x y : W) (huv : Equiv1 u v) (hxy : Equiv1 x y) (hne : pairChain 0 u v ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      chainL1 (pairChain 0 ((subst s)^[n] x) ((subst s)^[n] y)) ≤
        K * chainL1 (pairChain 0 ((subst s)^[n] u) ((subst s)^[n] v)) := by
  have hp : IsIrreduciblePisot s β := by
    unfold IsIrreduciblePisot
    rw [Psc.ExternalStationary.charpoly_agrees]
    exact hP
  exact literal_cycle_comparison s β ℓ hp
    ((Psc.ExternalStationary.perron_length_agrees s β ℓ).2 hl) u v x y huv hxy hne

/-- Negative calibration: equal degree-two counts do not identify the
positive words or the full signed Laurent chain. -/
theorem zero_defect_nonzero_chain_control :
    Equiv2 ([0,1,1,0] : W) [1,0,0,1] ∧
      pairChain 0 ([0,1,1,0] : W) [1,0,0,1] ≠ 0 := by
  constructor
  · decide
  · intro h
    have ht : ((0 : Population), (0 : Fin 3)) ∈ occurrences 0 ([0,1,1,0] : W) := by
      decide
    have hb : ((0 : Population), (0 : Fin 3)) ∉ occurrences 0 ([1,0,0,1] : W) := by
      decide
    have he := congrArg (fun C : Chain => (C 0).coeff 0) h
    simp only [pairChain, Pi.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      wordChain_coeff_indicator, Pi.zero_apply] at he
    simp [ht, hb] at he

theorem unbalanced_control : boundary (pairChain 0 ([0] : W) [1]) ≠ 0 := by
  intro h
  have he := (closed_iff_equiv1 [0] [1]).1 h
  have hh := he 0
  have hn : ([0] : W).count 0 ≠ ([1] : W).count 0 := by decide
  exact hn hh

end Psc.IntermediateCorrespondence

#print axioms Psc.IntermediateCorrespondence.population_parikhZ
#print axioms Psc.IntermediateCorrespondence.population_eq_iff_equiv1
#print axioms Psc.IntermediateCorrespondence.coeff_ne_zero_iff_mark
#print axioms Psc.IntermediateCorrespondence.iterated_coeff_ne_zero_iff_mark
#print axioms Psc.IntermediateCorrespondence.prefixMatrix_coeff_ne_zero_iff_mark
#print axioms Psc.IntermediateCorrespondence.closed_iff_equiv1
#print axioms Psc.IntermediateCorrespondence.augmentation_pairChain
#print axioms Psc.IntermediateCorrespondence.pairChain_coeff
#print axioms Psc.IntermediateCorrespondence.pairChain_swap
#print axioms Psc.IntermediateCorrespondence.pairChain_iterate
#print axioms Psc.IntermediateCorrespondence.pairChain_step
#print axioms Psc.IntermediateCorrespondence.pairChain_append
#print axioms Psc.IntermediateCorrespondence.orderedChainSum_eq
#print axioms Psc.IntermediateCorrespondence.pairChain_step_red
#print axioms Psc.IntermediateCorrespondence.prefixMoment_wordChain
#print axioms Psc.IntermediateCorrespondence.prefixMoment_pairChain
#print axioms Psc.IntermediateCorrespondence.prefixMoment_wedge_step
#print axioms Psc.IntermediateCorrespondence.pairChain_nonzero_of_defect
#print axioms Psc.IntermediateCorrespondence.literal_two_iterates_span
#print axioms Psc.IntermediateCorrespondence.literal_cycle_comparison
#print axioms Psc.IntermediateCorrespondence.literal_cycle_comparison_native
#print axioms Psc.IntermediateCorrespondence.zero_defect_nonzero_chain_control
#print axioms Psc.IntermediateCorrespondence.unbalanced_control
