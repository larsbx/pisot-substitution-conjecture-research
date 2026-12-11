/- The exact finite counting and pair-realization conditions for the
remaining periodic fork. A noninjective *parametrization* alone does
not provide two different partners. -/
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Basic

set_option autoImplicit false
namespace Psc.C4PeriodicForkGate
open Function

-- No parity or eventual-range hypothesis is needed for these bounds.
theorem fixed_count_bounds (count trace left right seams b : ℕ)
    (he : count+left+right=trace+seams)
    (hl : left≤b) (hr : right≤b) (hs : seams≤b*b) :
    trace≤count+2*b ∧ count≤trace+b*b := by omega

/-- The fixed-point surplus bound used in TT is one-sided. No
surjectivity of the top track is needed. -/
theorem trace_surplus_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (track : X→Y) (hi : Injective track)
    (N M b d : ℕ)
    (hN : N≤Fintype.card X+2*b)
    (hM : Fintype.card Y≤M+d*d) :
    N≤M+2*b+d*d := by
  have h := Fintype.card_le_of_injective track hi
  omega

theorem noninjective_of_trace_surplus {X Y : Type*} [Fintype X] [Fintype Y]
    (track : X→Y) (N M b d : ℕ)
    (hN : N≤Fintype.card X+2*b)
    (hM : Fintype.card Y≤M+d*d)
    (hs : M+2*b+d*d<N) : ¬Injective track :=
  fun hi=>not_le_of_gt hs (trace_surplus_bound track hi N M b d hN hM)

/-- Once a periodic carrier point determines its actual *ordered
pair* of hull tilings injectively, a top-track collision yields a
genuine fork. The relation can be actual stable disjointness; it is
an explicit premise for both tracks, not inferred from equal periods. -/
theorem fork_of_noninjective_top {X Y : Type*} (rel : Y→Y→Prop)
    (top bottom : X→Y) (hpair : Injective (fun x=>(top x,bottom x)))
    (hrel : ∀ x,rel (top x) (bottom x)) (hni : ¬Injective top) :
    ∃ T U V : Y,rel T U ∧ rel T V ∧ U≠V := by
  obtain ⟨x,y,hxy,hn⟩ := Function.not_injective_iff.mp hni
  refine ⟨top x,bottom x,bottom y,hrel x,?_,?_⟩
  · rw [hxy];exact hrel y
  · intro he
    exact hn (hpair (Prod.ext hxy he))

/-- Consequently injectivity of the ordered-pair realization and
uniqueness of companions force injectivity of the top projection. -/
theorem top_injective_of_unique {X Y : Type*} (rel : Y→Y→Prop)
    (top bottom : X→Y) (hpair : Injective (fun x=>(top x,bottom x)))
    (hrel : ∀ x,rel (top x) (bottom x))
    (hu : ∀ T U V, rel T U → rel T V → U=V) : Injective top := by
  intro x y he
  apply hpair
  refine Prod.ext he (hu (top x) (bottom x) (bottom y) (hrel x) ?_)
  rw [he]
  exact hrel y

/-- A two-point redundant parametrization of one pair is not a fork.
This refuses the stronger theorem without injective pair recovery. -/
theorem redundant_pair_control :
    (¬Injective (fun _ : Bool=>())) ∧
    ¬(∃ T U V : Unit,True ∧ True ∧ U≠V) := by
  constructor
  · exact Function.not_injective_iff.mpr ⟨true,false,rfl,by decide⟩
  · rintro ⟨_,u,v,_,_,hne⟩
    exact hne (Subsingleton.elim u v)

end Psc.C4PeriodicForkGate
