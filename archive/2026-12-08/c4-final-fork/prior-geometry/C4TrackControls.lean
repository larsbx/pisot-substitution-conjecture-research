/- Exact length and literal-list bindings; negative controls for two
otherwise tempting but invalid geometric shortcuts. -/
import C4PoweredStrictTrack

set_option autoImplicit false
namespace Psc.C4TrackControls
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization
open Psc.Binomial Psc.Reduction Psc.StrictSystem
open Psc.C4TrackExpansion Psc.C4TrackPairRecovery Psc.C4StrictTrackRealization

variable {A : Type*} [Fintype A] [DecidableEq A] (S : LengthSubst A)

/-- Precisely the length-independence interface from the #700
C4LengthCoordinates.independent_lengths theorem. -/
theorem exact_lengths_of_independent (hi : LinearIndependent ℚ S.ℓ) :
    ExactLengths S := by
  intro u v he
  rw [Fintype.linearIndependent_iff] at hi
  have hsum : (∑ a, ((u.count a : ℚ) - (v.count a : ℚ)) • S.ℓ a) = 0 := by
    simp only [Rat.smul_def,Rat.cast_sub,Rat.cast_natCast,sub_mul,Finset.sum_sub_distrib]
    simp only [mul_comm _ (S.ℓ _)]
    change (S.ℓ ⬝ᵥ ab u) - (S.ℓ ⬝ᵥ ab v) = 0
    rw [dot_ab,dot_ab,he,sub_self]
  intro a
  have hz := hi (fun a => (u.count a : ℚ) - (v.count a : ℚ)) hsum a
  have heq := sub_eq_zero.mp hz
  exact_mod_cast heq

/-- A map to literal labels which is injective on the alphabet is
injective on ordered lists, including duplicate occurrences. -/
theorem list_map_injective {B D : Type*} (f : B → D) (hf : Injective f) :
    Injective (List.map f) := by
  intro xs ys he
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at he
  | cons x xs ih =>
    cases ys with
    | nil => simp at he
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at he
      rw [hf he.1,ih he.2]

omit [Fintype A] in
/-- Every source consumer that maps its child list back to the same
literal red-list is using exactly the carrier child list. In particular
this is the interface to C4StrictLiteralBinding.children_literal. -/
theorem children_source_unique {C : Finset (Words (A:=A))}
    (h : StrictSystem S.σ C) (p : States C) (w : List (States C))
    (hw : w.map Subtype.val = red (subst S.σ p.val.1) (subst S.σ p.val.2)) :
    w = children S h p :=
  list_map_injective Subtype.val Subtype.val_injective (hw.trans (children_literal S h p).symm)

/-- Reducible equal-length calibration: different one-letter words
have equal physical length; positive length alone is not enough. -/
theorem equal_width_not_exact : ¬ ExactLengths PeriodicPartnerHull.thueMorse := by
  intro h
  have he : (([0] : List (Fin 2)).map PeriodicPartnerHull.thueMorse.ℓ).sum =
      (([1] : List (Fin 2)).map PeriodicPartnerHull.thueMorse.ℓ).sum := by
    simp [PeriodicPartnerHull.thueMorse]
  have hc := h [0] [1] he 0
  norm_num at hc

/-- The irreducible balanced symbolic swap has an extra physical
common cut at 1 when its two letters have the same length. -/
theorem equal_width_extra_cut :
    ¬ CommonStart PeriodicPartnerHull.thueMorse (fun _ : Unit => [0,1]) (fun _ : Unit => [1,0]) := by
  intro h
  have he := h () 0 1
    ⟨1,by norm_num [LengthSubst.place,PeriodicPartnerHull.thueMorse]⟩
    ⟨0,by norm_num [LengthSubst.place,PeriodicPartnerHull.thueMorse]⟩
  norm_num at he

end Psc.C4TrackControls
