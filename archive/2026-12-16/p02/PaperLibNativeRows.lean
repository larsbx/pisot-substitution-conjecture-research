/- P0.2 candidate: actual native legal rows and physical placed hull.
   Intended for isolated PaperLib 4.36 source replay. Not an accepted receipt. -/
import PaperLibG1WordBinding
import C4GenericSymbolicLanguage

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Psc.ExternalP02
open Function Set Topology
open scoped PaperLib.Pisot.Native BigOperators
open PaperLib.Pisot.Native (AlphabetSize)
open Psc.PeriodicPartnerHull (LengthSubst)
open Psc.PeriodicPartnerLocalTopology (LocalHull)

variable {n : ℕ} [AlphabetSize n]
local instance : NeZero n := ⟨AlphabetSize.pos.ne'⟩

/-- Same literal word operator, including empty words and order. -/
theorem word_operator (S : LengthSubst (Fin n)) :
    (fun w : List (Fin n) => w.flatMap S.σ) = Psc.Binomial.subst S.σ := by
  funext w
  exact List.flatMap_def

theorem iter_word (S : LengthSubst (Fin n)) (k : ℕ) (a : Fin n) :
    S.iterWord k a = PaperLib.Pisot.Native.iterWord S.σ k [a] := by
  rw [LengthSubst.iterWord, word_operator, Psc.ExternalStationary.iterate_agrees]

theorem block_agrees (x : ℤ → Fin n) (i : ℤ) (k : ℕ) :
    Psc.GenericSymbolicLanguage.block x i k = PaperLib.Pisot.Native.block x i k := by
  have hb : PaperLib.Pisot.Native.block x i k = (List.range k).map (fun j : ℕ => x (i + (j : ℤ))) := by
    rw [PaperLib.Pisot.Native.block_def]
    have h := List.map_eq_flatMap (l := List.range k) (f := fun a : ℕ => (a : ℤ))
    exact (congrArg (List.map (fun j : ℤ => x (i+j))) h.symm).trans List.map_map
  rw [hb]
  apply List.ext_getElem
  · simp [Psc.GenericSymbolicLanguage.block]
  · intro j hj hj'
    simp only [Psc.GenericSymbolicLanguage.block, List.getElem_ofFn, List.getElem_map, List.getElem_range]

theorem legal_word (S : LengthSubst (Fin n)) (w : List (Fin n)) :
    Psc.GenericSymbolicLanguage.LegalWord S w ↔ PaperLib.Pisot.Native.LegalWord S.σ w := by
  rw [Psc.ExternalStationary.legal_word_agrees]
  constructor
  · rintro ⟨a,k,p,q,h⟩
    exact ⟨k,a,p,q,by simpa only [LengthSubst.iterWord, word_operator] using h.symm⟩
  · rintro ⟨k,a,p,q,h⟩
    exact ⟨a,k,p,q,by simpa only [LengthSubst.iterWord, word_operator] using h.symm⟩

theorem legal_sequence (S : LengthSubst (Fin n)) (x : ℤ → Fin n) :
    Psc.GenericSymbolicLanguage.LegalSequence S x ↔ ∀ i k, PaperLib.Pisot.Native.LegalWord S.σ (PaperLib.Pisot.Native.block x i k) := by
  constructor <;> intro h i k
  · rw [← block_agrees]
    exact (legal_word S _).mp (h i k)
  · apply (legal_word S _).mpr
    rw [block_agrees]
    exact h i k

/-- No relabeling, reversal, orbit quotient or spectral premise. -/
def legalShiftHomeomorph (S : LengthSubst (Fin n)) :
    Psc.GenericSymbolicLanguage.SymbolicHull S ≃ₜ PaperLib.Pisot.Native.Subshift S.σ where
  toFun x := ⟨x.val,(legal_sequence S x.val).mp x.property⟩
  invFun x := ⟨x.val,(legal_sequence S x.val).mpr x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

@[simp] theorem legalShiftHomeomorph_apply (S : LengthSubst (Fin n))
    (x : Psc.GenericSymbolicLanguage.SymbolicHull S) (j : ℤ) : (legalShiftHomeomorph S x).val j = x.val j := rfl

theorem shift_equivariant (S : LengthSubst (Fin n)) (x : Psc.GenericSymbolicLanguage.SymbolicHull S) :
    legalShiftHomeomorph S (Psc.GenericSymbolicLanguage.shift x) = PaperLib.Pisot.Native.shift S.σ (legalShiftHomeomorph S x) := by
  apply Subtype.ext
  funext j
  change x.val (j+1) = x.val (1+j)
  rw [add_comm]

end Psc.ExternalP02
#print axioms Psc.ExternalP02.word_operator
#print axioms Psc.ExternalP02.iter_word
#print axioms Psc.ExternalP02.block_agrees
#print axioms Psc.ExternalP02.legal_word
#print axioms Psc.ExternalP02.legal_sequence
#print axioms Psc.ExternalP02.legalShiftHomeomorph
#print axioms Psc.ExternalP02.shift_equivariant
