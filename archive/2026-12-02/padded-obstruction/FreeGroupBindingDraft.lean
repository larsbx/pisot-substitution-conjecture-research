/- Candidate only, outside the governed proof bank. Compile after
   LiteralRunBindingDraft. Binds the literal reduced-list detector to Mathlib's
   `FreeGroup`: its normal form `toWord` and its universal property `lift`. -/
import LiteralRunBindingDraft
import Mathlib.GroupTheory.FreeGroup.Reduce

namespace Psc.FreeGroupBindingDraft
open Psc.CutBandDraft Psc.SignedRunDetectorDraft Psc.LiteralRunBindingDraft

variable {α : Type*} [DecidableEq α]

/-- Mathlib's reduced words are reduced in the literal sense: equal unsigned labels of
neighbours force equal letters. -/
theorem reduced_of_isReduced : ∀ {w : List (Letter α)}, FreeGroup.IsReduced w → Reduced w
  | [], _ => trivial
  | [_], _ => ⟨by simp, trivial⟩
  | a :: b :: w, h => by
    rw [FreeGroup.IsReduced, List.isChain_cons_cons] at h
    refine ⟨fun c hc => ?_, reduced_of_isReduced h.2⟩
    obtain rfl : b = c := Option.some.inj hc
    by_cases he : a.1 = b.1
    · exact .inr (Prod.ext he (h.1 he))
    · exact .inl he

/-- The normal form of any free-group element is a literal reduced list. -/
theorem reduced_toWord (g : FreeGroup α) : Reduced g.toWord :=
  reduced_of_isReduced FreeGroup.isReduced_toWord

/-- The signed-run evaluation as a group homomorphism out of the free group. -/
def evalHom (v : List α) (h : NoRepeat v) : FreeGroup α →* (Mat ℚ v.length)ˣ :=
  FreeGroup.lift fun x => letterUnit v h (x, true)

theorem letterUnit_false (v : List α) (h : NoRepeat v) (x : α) :
    letterUnit v h (x, false) = (letterUnit v h (x, true))⁻¹ := by
  simp [letterUnit]

/-- **Factorization through the quotient.** On every word, reduced or not, the literal
evaluation is the homomorphism applied to its class. -/
theorem evalHom_mk (v : List α) (h : NoRepeat v) (w : List (Letter α)) :
    evalHom v h (FreeGroup.mk w) = eval (letterUnit v h) w := by
  rw [evalHom, FreeGroup.lift_mk, eval]
  congr 1
  apply List.map_congr_left
  rintro ⟨x, b⟩ -
  cases b <;> simp [letterUnit_false]

/-- Words with the same free-group class evaluate equally. -/
theorem eval_eq_of_mk_eq (v : List α) (h : NoRepeat v) {w w' : List (Letter α)}
    (hw : FreeGroup.mk w = FreeGroup.mk w') :
    eval (letterUnit v h) w = eval (letterUnit v h) w' := by
  rw [← evalHom_mk, ← evalHom_mk, hw]

/-- The homomorphism evaluates an element through its normal form. -/
theorem evalHom_apply (v : List α) (h : NoRepeat v) (g : FreeGroup α) :
    evalHom v h g = eval (letterUnit v h) g.toWord := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := g)]
  exact evalHom_mk v h g.toWord

/-- The detector's cut word for `g`: the run labels of its normal form. -/
def cutWord (g : FreeGroup α) : List α := labels (compress g.toWord)

theorem cutWord_noRepeat (g : FreeGroup α) : NoRepeat (cutWord g) :=
  good_noRepeat _ (compress_good _ (reduced_toWord g))

/-- **Free-group separation.** Every nontrivial element of a free group is detected by
the unitriangular signed-run evaluation on its own cut word. -/
theorem evalHom_ne_one {g : FreeGroup α} (hg : g ≠ 1) :
    evalHom (cutWord g) (cutWord_noRepeat g) g ≠ 1 := by
  intro he
  have hval := congrArg Units.val he
  rw [evalHom_apply, Units.val_one, eval_unit_val] at hval
  exact literal_detects g.toWord (reduced_toWord g)
    (fun hn => hg (FreeGroup.toWord_eq_nil_iff.mp hn)) hval

/-- Equivalently: an element killed by every signed-run evaluation is trivial. -/
theorem eq_one_of_forall_evalHom {g : FreeGroup α}
    (h : ∀ (v : List α) (hv : NoRepeat v), evalHom v hv g = 1) : g = 1 := by
  by_contra hg
  exact evalHom_ne_one hg (h _ _)

end Psc.FreeGroupBindingDraft
