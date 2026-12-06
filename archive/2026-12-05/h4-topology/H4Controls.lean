/- Negative controls for H4. These are exact theorems, not a new census. -/
import H4Binding
import H4NerveGraph
import H4StandardGraph

set_option autoImplicit false

namespace Psc.H4Controls
open Function Set Psc.BDInverseLimit
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.H4CollarHull
open Psc.H4Cech Psc.H4Cech.Cover

theorem zero_collar_indiscrete {α : Type*} (S : LengthSubst α) (T U : LocalHull S) :
    project S 0 T = project S 0 U := by
  apply project_eq_iff.mpr
  intro p hp
  simp at hp

theorem constant_history_subsingleton {K : Type*} (k : K) :
    Subsingleton (InverseLimit (fun _ : K => k)) := by
  refine ⟨fun x y => ?_⟩
  apply Subtype.ext
  funext n
  exact (x.property n).symm.trans (y.property n)

/-- Homotopy of bonding maps cannot replace an inverse-limit homeomorphism.
The identity has a distinct constant history for every point; the constant
map has a single history. This applies to the interval maps id and 0. -/
theorem no_equiv_identity_constant {K : Type*} (a b k : K) (hne : a ≠ b) :
    ¬ Nonempty (InverseLimit (id : K → K) ≃ InverseLimit (fun _ : K => k)) := by
  rintro ⟨e⟩
  have h := constant_history_subsingleton k
  let x : InverseLimit (id : K → K) := ⟨fun _ => a,fun _ => rfl⟩
  let y : InverseLimit (id : K → K) := ⟨fun _ => b,fun _ => rfl⟩
  exact hne (congrArg (fun z : InverseLimit (id : K → K) => z.val 0)
    (e.injective (h.allEq (e x) (e y))))

abbrev duplicateCover : Cover Unit where
  n := 2
  sets _ := univ
  isOpen _ := isOpen_univ
  covers _ := ⟨0,mem_univ _⟩

def constantAssignment : Over duplicateCover duplicateCover id where
  index _ := 0
  maps _ _ _ := mem_univ _

/-- Two valid refinement assignments differ on a representative, but not on
its cohomology class. Literal representative equality is an invalid gate. -/
theorem representative_choice_control : ∃ c : duplicateCover.Z1,
    pullZ1 duplicateCover.identity c ≠ pullZ1 constantAssignment c ∧
      pullH1 duplicateCover.identity = pullH1 constantAssignment := by
  let c := duplicateCover.delta (fun i => if i = 0 then 0 else 1)
  refine ⟨c,?_,pullH1_choice _ _⟩
  intro he
  have hh := congrArg (fun z : duplicateCover.Z1 => z.val 0 1) he
  have hn : ∀ i j, duplicateCover.overlap i j := fun _ _ => ⟨(),mem_univ _,mem_univ _⟩
  change duplicateCover.mask (fun i j => c.val i j) 0 1 =
    duplicateCover.mask (fun _ _ => c.val 0 0) 0 1 at hh
  simp [mask,hn,c,delta] at hh

end Psc.H4Controls
