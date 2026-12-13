/-
A nonzero symmetric leading-defect projection certifies a nonzero native
literal closed chain. Combine with the actual strict-system growth theorem.
-/
import HigherMomentCorrespondence
import LiteralRecurrentExclusion

namespace Psc.MomentStrictTransfer
open PaperLib.Pisot.Native PaperLib.Pisot.Strip
open Psc.Binomial Psc.Intertwiner3 Psc.Defect4 Psc.Defect5
open Psc.HigherPrefixCounts Psc.HigherMomentCorrespondence
open Psc.LaurentStrictObstruction
open Psc.StrictSystem (StrictSystem)
noncomputable section
local instance : AlphabetSize 3 := ⟨by decide⟩
local notation "W" => List (Fin 3)

theorem project3_nonzero_chain (u v : W) (a b e : Fin 3)
    (h : project3 (K3 u v) a b e ≠ 0) : wordChain 0 u - wordChain 0 v ≠ 0 := by
  intro hz
  have hm := higherMoment3_pair u v a b e
  rw [hz] at hm
  have hz' : higherMoment3 a b e 0 = 0 := edgeScore_zero _
  exact h (hm.symm.trans hz')

theorem strictSystem_forces_fast_project3 (s : Fin 3 → W) (β : ℝ) (ℓ : Fin 3 → ℝ)
    (hP : IsIrreduciblePisot s β) (hl : IsPerronLength s β ℓ)
    (C : Finset (W × W)) (hs : StrictSystem s C)
    (u v : W) (hb : Equiv1 u v) (a b e : Fin 3)
    (hne : project3 (K3 u v) a b e ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ,
      ε * β ^ k ≤ chainL1 ((edgeSubstitution s)^[k] (wordChain 0 u - wordChain 0 v)) :=
  strictSystem_forces_fast_closed_chain s β ℓ hP hl C hs
    (wordChain 0 u - wordChain 0 v) (project3_nonzero_chain u v a b e hne)
    (balanced_literal_chain_closed u v hb)

theorem project4_nonzero_chain (u v : W) (a b c e : Fin 3)
    (h : project4 (K4 u v) a b c e ≠ 0) : wordChain 0 u - wordChain 0 v ≠ 0 := by
  intro hz
  have hm := higherMoment4_pair u v a b c e
  rw [hz] at hm
  have hz' : higherMoment4 a b c e 0 = 0 := edgeScore_zero _
  exact h (hm.symm.trans hz')

theorem strictSystem_forces_fast_project4 (s : Fin 3 → W) (β : ℝ) (ℓ : Fin 3 → ℝ)
    (hP : IsIrreduciblePisot s β) (hl : IsPerronLength s β ℓ)
    (C : Finset (W × W)) (hs : StrictSystem s C)
    (u v : W) (hb : Equiv1 u v) (a b c e : Fin 3)
    (hne : project4 (K4 u v) a b c e ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ,
      ε * β ^ k ≤ chainL1 ((edgeSubstitution s)^[k] (wordChain 0 u - wordChain 0 v)) :=
  strictSystem_forces_fast_closed_chain s β ℓ hP hl C hs
    (wordChain 0 u - wordChain 0 v) (project4_nonzero_chain u v a b c e hne)
    (balanced_literal_chain_closed u v hb)

theorem project5_nonzero_chain (u v : W) (a b c d e : Fin 3)
    (h : project5 (K5 u v) a b c d e ≠ 0) : wordChain 0 u - wordChain 0 v ≠ 0 := by
  intro hz
  have hm := higherMoment5_pair u v a b c d e
  rw [hz] at hm
  have hz' : higherMoment5 a b c d e 0 = 0 := edgeScore_zero _
  exact h (hm.symm.trans hz')

theorem strictSystem_forces_fast_project5 (s : Fin 3 → W) (β : ℝ) (ℓ : Fin 3 → ℝ)
    (hP : IsIrreduciblePisot s β) (hl : IsPerronLength s β ℓ)
    (C : Finset (W × W)) (hs : StrictSystem s C)
    (u v : W) (hb : Equiv1 u v) (a b c d e : Fin 3)
    (hne : project5 (K5 u v) a b c d e ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ,
      ε * β ^ k ≤ chainL1 ((edgeSubstitution s)^[k] (wordChain 0 u - wordChain 0 v)) :=
  strictSystem_forces_fast_closed_chain s β ℓ hP hl C hs
    (wordChain 0 u - wordChain 0 v) (project5_nonzero_chain u v a b c d e hne)
    (balanced_literal_chain_closed u v hb)

end
end Psc.MomentStrictTransfer

#print axioms Psc.MomentStrictTransfer.project3_nonzero_chain
#print axioms Psc.MomentStrictTransfer.strictSystem_forces_fast_project3
#print axioms Psc.MomentStrictTransfer.project4_nonzero_chain
#print axioms Psc.MomentStrictTransfer.strictSystem_forces_fast_project4
#print axioms Psc.MomentStrictTransfer.project5_nonzero_chain
#print axioms Psc.MomentStrictTransfer.strictSystem_forces_fast_project5
