/-
Cross-source Laurent projections through degree five. Each input is the
actual shared-origin PaperLib wordChain difference (definitionally the
pairChain expression from #729). No #729 theorem or G1 result is imported.
-/
import HigherPrefixCounts
import Mathlib.Data.List.Induction
import PaperLibG1WordBinding
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeFastPairing

namespace Psc.HigherMomentCorrespondence

open PaperLib.Pisot.Native
open Psc.HigherPrefixCounts
open Psc.Binomial Psc.Incidence Psc.Intertwiner3 Psc.Defect4 Psc.Defect5
open scoped BigOperators
noncomputable section
local instance : AlphabetSize 3 := ⟨by decide⟩
local notation "W" => List (Fin 3)

theorem population_countVec (w : W) :
    (fun a : Fin 3 => (population w a : ℝ)) = countVec w := by
  funext a
  simp [population_apply_count, countVec]


def higherMoment3 (a b e : Fin 3) (C : Chain) : ℝ :=
  edgeScore (fun q => indicator q.2 e * fall2 (fun j => (q.1 j : ℝ)) a b) C

theorem higherMoment3_wordChain (w : W) (a b e : Fin 3) :
    higherMoment3 a b e (wordChain 0 w) = symLast2 w a b e := by
  induction w using List.reverseRecOn with
  | nil =>
    unfold higherMoment3
    rw [wordChain_nil, edgeScore_zero]
    simp [symLast2, Psc.Intertwiner3.n3]
  | append_singleton w x ih =>
    unfold higherMoment3 at *
    rw [wordChain_append, edgeScore_add, ih, symLast2_snoc]
    congr 1
    rw [wordChain_cons, wordChain_nil, add_zero, edgeScore_edge]
    simp only [zero_add]
    rw [population_countVec, ← sym2_count]

theorem higherMoment3_pair (u v : W) (a b e : Fin 3) :
    higherMoment3 a b e (wordChain 0 u - wordChain 0 v) =
      project3 (K3 u v) a b e := by
  unfold higherMoment3
  rw [edgeScore_sub]
  change higherMoment3 a b e (wordChain 0 u) -
    higherMoment3 a b e (wordChain 0 v) = _
  rw [higherMoment3_wordChain, higherMoment3_wordChain]
  exact symLast2_project u v a b e

theorem higherMoment3_iterate (s : Fin 3 → W) (n : ℕ) (u v : W) (a b e : Fin 3) :
    higherMoment3 a b e ((edgeSubstitution s)^[n] (wordChain 0 u - wordChain 0 v)) =
      project3 (K3 ((subst s)^[n] u) ((subst s)^[n] v)) a b e := by
  rw [iterate_edgeSubstitution_sub, iterate_edgeSubstitution_wordChain,
    iterate_edgeSubstitution_wordChain, iterate_pushPopulation_zero,
    Psc.ExternalStationary.iterate_agrees, Psc.ExternalStationary.iterate_agrees]
  exact higherMoment3_pair _ _ a b e

/-- Projection of the actual ordered tensor action at its exact lower
degree equivalence premise. It is not an injectivity claim. -/
theorem higherMoment3_step (s : Fin 3 → W) (u v : W)
    (h : Equiv2 u v) (a b e : Fin 3) :
    higherMoment3 a b e (edgeSubstitution s (wordChain 0 u - wordChain 0 v)) =
      project3 (fun a b e => ∑ i, ∑ j, ∑ k,
        (Psc.Incidence.inc s a i : ℤ) * (Psc.Incidence.inc s b j : ℤ) * (Psc.Incidence.inc s e k : ℤ) * K3 u v i j k) a b e := by
  have hh := higherMoment3_iterate s 1 u v a b e
  simp only [Function.iterate_one] at hh
  rw [hh]
  exact project3_subst s u v h a b e

def higherMoment4 (a b c e : Fin 3) (C : Chain) : ℝ :=
  edgeScore (fun q => indicator q.2 e * fall3 (fun j => (q.1 j : ℝ)) a b c) C

theorem higherMoment4_wordChain (w : W) (a b c e : Fin 3) :
    higherMoment4 a b c e (wordChain 0 w) = symLast3 w a b c e := by
  induction w using List.reverseRecOn with
  | nil =>
    unfold higherMoment4
    rw [wordChain_nil, edgeScore_zero]
    simp [symLast3, Psc.Defect4.n4]
  | append_singleton w x ih =>
    unfold higherMoment4 at *
    rw [wordChain_append, edgeScore_add, ih, symLast3_snoc]
    congr 1
    rw [wordChain_cons, wordChain_nil, add_zero, edgeScore_edge]
    simp only [zero_add]
    rw [population_countVec, ← sym3_count]

theorem higherMoment4_pair (u v : W) (a b c e : Fin 3) :
    higherMoment4 a b c e (wordChain 0 u - wordChain 0 v) =
      project4 (K4 u v) a b c e := by
  unfold higherMoment4
  rw [edgeScore_sub]
  change higherMoment4 a b c e (wordChain 0 u) -
    higherMoment4 a b c e (wordChain 0 v) = _
  rw [higherMoment4_wordChain, higherMoment4_wordChain]
  exact symLast3_project u v a b c e

theorem higherMoment4_iterate (s : Fin 3 → W) (n : ℕ) (u v : W) (a b c e : Fin 3) :
    higherMoment4 a b c e ((edgeSubstitution s)^[n] (wordChain 0 u - wordChain 0 v)) =
      project4 (K4 ((subst s)^[n] u) ((subst s)^[n] v)) a b c e := by
  rw [iterate_edgeSubstitution_sub, iterate_edgeSubstitution_wordChain,
    iterate_edgeSubstitution_wordChain, iterate_pushPopulation_zero,
    Psc.ExternalStationary.iterate_agrees, Psc.ExternalStationary.iterate_agrees]
  exact higherMoment4_pair _ _ a b c e

/-- Projection of the actual ordered tensor action at its exact lower
degree equivalence premise. It is not an injectivity claim. -/
theorem higherMoment4_step (s : Fin 3 → W) (u v : W)
    (h : Equiv3 u v) (a b c e : Fin 3) :
    higherMoment4 a b c e (edgeSubstitution s (wordChain 0 u - wordChain 0 v)) =
      project4 (fun a b c e => ∑ i, ∑ j, ∑ k, ∑ l,
        (Psc.Incidence.inc s a i : ℤ) * (Psc.Incidence.inc s b j : ℤ) * (Psc.Incidence.inc s c k : ℤ) * (Psc.Incidence.inc s e l : ℤ) * K4 u v i j k l) a b c e := by
  have hh := higherMoment4_iterate s 1 u v a b c e
  simp only [Function.iterate_one] at hh
  rw [hh]
  exact project4_subst s u v h a b c e

def higherMoment5 (a b c d e : Fin 3) (C : Chain) : ℝ :=
  edgeScore (fun q => indicator q.2 e * fall4 (fun j => (q.1 j : ℝ)) a b c d) C

theorem higherMoment5_wordChain (w : W) (a b c d e : Fin 3) :
    higherMoment5 a b c d e (wordChain 0 w) = symLast4 w a b c d e := by
  induction w using List.reverseRecOn with
  | nil =>
    unfold higherMoment5
    rw [wordChain_nil, edgeScore_zero]
    simp [symLast4, Psc.Defect5.n5]
  | append_singleton w x ih =>
    unfold higherMoment5 at *
    rw [wordChain_append, edgeScore_add, ih, symLast4_snoc]
    congr 1
    rw [wordChain_cons, wordChain_nil, add_zero, edgeScore_edge]
    simp only [zero_add]
    rw [population_countVec, ← sym4_count]

theorem higherMoment5_pair (u v : W) (a b c d e : Fin 3) :
    higherMoment5 a b c d e (wordChain 0 u - wordChain 0 v) =
      project5 (K5 u v) a b c d e := by
  unfold higherMoment5
  rw [edgeScore_sub]
  change higherMoment5 a b c d e (wordChain 0 u) -
    higherMoment5 a b c d e (wordChain 0 v) = _
  rw [higherMoment5_wordChain, higherMoment5_wordChain]
  exact symLast4_project u v a b c d e

theorem higherMoment5_iterate (s : Fin 3 → W) (n : ℕ) (u v : W) (a b c d e : Fin 3) :
    higherMoment5 a b c d e ((edgeSubstitution s)^[n] (wordChain 0 u - wordChain 0 v)) =
      project5 (K5 ((subst s)^[n] u) ((subst s)^[n] v)) a b c d e := by
  rw [iterate_edgeSubstitution_sub, iterate_edgeSubstitution_wordChain,
    iterate_edgeSubstitution_wordChain, iterate_pushPopulation_zero,
    Psc.ExternalStationary.iterate_agrees, Psc.ExternalStationary.iterate_agrees]
  exact higherMoment5_pair _ _ a b c d e

/-- Projection of the actual ordered tensor action at its exact lower
degree equivalence premise. It is not an injectivity claim. -/
theorem higherMoment5_step (s : Fin 3 → W) (u v : W)
    (h : Equiv4 u v) (a b c d e : Fin 3) :
    higherMoment5 a b c d e (edgeSubstitution s (wordChain 0 u - wordChain 0 v)) =
      project5 (fun a b c d e => ∑ i, ∑ j, ∑ k, ∑ l, ∑ m,
        (Psc.Incidence.inc s a i : ℤ) * (Psc.Incidence.inc s b j : ℤ) * (Psc.Incidence.inc s c k : ℤ) * (Psc.Incidence.inc s d l : ℤ) * (Psc.Incidence.inc s e m : ℤ) * K5 u v i j k l m) a b c d e := by
  have hh := higherMoment5_iterate s 1 u v a b c d e
  simp only [Function.iterate_one] at hh
  rw [hh]
  exact project5_subst s u v h a b c d e

end
end Psc.HigherMomentCorrespondence

#print axioms Psc.HigherMomentCorrespondence.population_countVec
#print axioms Psc.HigherMomentCorrespondence.higherMoment3_wordChain
#print axioms Psc.HigherMomentCorrespondence.higherMoment3_pair
#print axioms Psc.HigherMomentCorrespondence.higherMoment3_iterate
#print axioms Psc.HigherMomentCorrespondence.higherMoment3_step
#print axioms Psc.HigherMomentCorrespondence.higherMoment4_wordChain
#print axioms Psc.HigherMomentCorrespondence.higherMoment4_pair
#print axioms Psc.HigherMomentCorrespondence.higherMoment4_iterate
#print axioms Psc.HigherMomentCorrespondence.higherMoment4_step
#print axioms Psc.HigherMomentCorrespondence.higherMoment5_wordChain
#print axioms Psc.HigherMomentCorrespondence.higherMoment5_pair
#print axioms Psc.HigherMomentCorrespondence.higherMoment5_iterate
#print axioms Psc.HigherMomentCorrespondence.higherMoment5_step
