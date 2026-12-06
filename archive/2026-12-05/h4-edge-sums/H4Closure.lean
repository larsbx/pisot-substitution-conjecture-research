/- Candidate unconditional discharge of the path witness, with the original
   recognizability/bijective-inflation hypothesis retained at the hull. -/
import H4TileAlignment

set_option autoImplicit false
namespace Psc.H4Closure
open Function Psc.BDCohomology Psc.H4Cech Psc.H4Cech.Cover
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.H4Binding
open Psc.H4AlignedBinding Psc.H4FlapAlignment Psc.H4TileAlignment
open Psc.BDInverseLimit

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable (S : LengthSubst α) (ε : ℝ) (hε : 0<ε) (hsmall : ∀ a, 2*ε<S.ℓ a)
variable (hβ : 1<S.β) {e : ℕ} (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)
variable (hc : ∀ a, 2*(S.β*ε)<S.ℓ a)

/-- All original edges, from the actual geometric collar. -/
noncomputable def geometryBinding :
    GeometryPathBinding S ε hε hsmall hβ hprim hc := by
  let witness := compressedBond_mesh_refines S ε hε hsmall hβ hprim hc
  let mesh := Classical.choose witness
  have spec := Classical.choose_spec witness
  let over := Classical.choice spec.2
  refine bindingOfAligned S ε hε hsmall hβ hprim hc mesh over spec.1 ?_
  intro f
  cases f with
  | inl a => exact alignedTile S ε hε hsmall hβ hprim hc mesh over a
  | inr p => exact alignedFlap S ε hε hsmall hβ hprim hc mesh over p

variable (hR : Bijective (inflateH (S:=S)))

noncomputable def ordinaryHullH1 :
    BDH1 (ofSubst S) ≃ₗ[ℚ] CechH1 (LocalHull S) :=
  h4OfGeometryPaths S ε hε hsmall hβ hprim hR hc (geometryBinding S ε hε hsmall hβ hprim hc)

theorem ordinaryHullH1_equivariant (z : BDH1 (ofSubst S)) :
    ordinaryHullH1 S ε hε hsmall hβ hprim hc hR
      (stationMap (bdH1Map (ofSubst S)) (bdH1Map (ofSubst S)) (bdH1Map (ofSubst S)) (fun _ => rfl) z) =
    pullCech (PeriodicPartnerLocalTopology.inflate S) (continuous_inflate S)
      (ordinaryHullH1 S ε hε hsmall hβ hprim hc hR z) :=
  h4OfGeometryPaths_equivariant S ε hε hsmall hβ hprim hR hc
    (geometryBinding S ε hε hsmall hβ hprim hc) z

section General
variable (S' : LengthSubst α) (hβ' : 1<S'.β) {k : ℕ}
variable (hprim' : ∀ a c, ∃ t, (a,t) ∈ S'.supertile c k)
variable (hR' : Bijective (inflateH (S:=S')))

noncomputable def chosenCollar : ℝ :=
  Classical.choose (H4InflatedCells.exists_small_collar S')

theorem chosenCollar_pos : 0<chosenCollar S' :=
  (Classical.choose_spec (H4InflatedCells.exists_small_collar S')).1

theorem chosenCollar_compressed : ∀ a, 2*(S'.β*chosenCollar S')<S'.ℓ a :=
  (Classical.choose_spec (H4InflatedCells.exists_small_collar S')).2

include hβ' in
theorem chosenCollar_small : ∀ a, 2*chosenCollar S'<S'.ℓ a := by
  intro a
  have hp := chosenCollar_pos S'
  have hc := chosenCollar_compressed S' a
  nlinarith [mul_pos (sub_pos.mpr hβ') hp]

/-- H4 with only the original substitution hypotheses. The small collar
    is selected internally from finiteness and positivity of lengths. -/
noncomputable def h4 :
    BDH1 (ofSubst S') ≃ₗ[ℚ] CechH1 (LocalHull S') :=
  ordinaryHullH1 S' (chosenCollar S') (chosenCollar_pos S') (chosenCollar_small S' hβ')
    hβ' hprim' (chosenCollar_compressed S') hR'

theorem h4_equivariant (z : BDH1 (ofSubst S')) :
    h4 S' hβ' hprim' hR'
      (stationMap (bdH1Map (ofSubst S')) (bdH1Map (ofSubst S')) (bdH1Map (ofSubst S')) (fun _ => rfl) z) =
    pullCech (PeriodicPartnerLocalTopology.inflate S') (continuous_inflate S')
      (h4 S' hβ' hprim' hR' z) :=
  ordinaryHullH1_equivariant S' (chosenCollar S') (chosenCollar_pos S') (chosenCollar_small S' hβ')
    hβ' hprim' (chosenCollar_compressed S') hR' z

end General
end Psc.H4Closure
