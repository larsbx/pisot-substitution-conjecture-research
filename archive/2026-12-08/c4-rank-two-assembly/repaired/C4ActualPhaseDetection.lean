import C4LiteralHullDetection
import C4StackBondingClosure

/-!
Connect the general theorem to the existing literal local hull, the
compatible torus history, no-small-shift result and stack graph.
No further phase detection premise is carried into these endpoints.
-/
namespace Psc.C4ActualPhaseDetection
open Function Set Matrix
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.PeriodicPartnerLocalRealization Psc.CoincidenceRank
open Psc.C4EigenphaseSaturation Psc.C4PhaseDetectionBinding Psc.C4ActualEigenphases
open Psc.C4CollarChainQuotient Psc.C4CollarChainBound Psc.C4StackInverseLimit Psc.C4StackRelation
open Psc.C4StackBindingEndpoint Psc.BDInverseLimit
open Psc.C4InvariantFlow

variable {S : LengthSubst (Fin 3)}

theorem eigenphaseDetectsRP_of_primitive (hβ : 1<S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e) :
    EigenphaseDetectsRP S :=
  Psc.C4LiteralHullDetection.literal_hull_detect hβ hprim

variable (P : PisotData S) (hR : Bijective (inflateH (S := S)))
variable (hβ : 1<S.β) (hi : Irreducible (incidenceQ S).charpoly) {e : ℕ}
variable (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)

include hβ hi hprim in
theorem fibre_iff_RP (A B : LocalHull S) :
    realizeLocal P hR A=realizeLocal P hR B ↔
      @RegionallyProximal _ (hullUniformity S) (PeriodicPartnerLocalTopology.translate S) A B :=
  fibre_iff_RP_of_detection P hR hβ hi hprim
    (eigenphaseDetectsRP_of_primitive hβ hprim) A B

include hβ hi hprim in
theorem noSmallDenseShift_rankTwo
    (hrank : @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 2)
    (T : LocalHull S) {ε : ℝ} (hε : 0<ε) : NoSmallDenseShift S ε :=
  noSmallDenseShift_rankTwo_of_detection P hR hβ hi hprim hrank T
    (eigenphaseDetectsRP_of_primitive hβ hprim) hε

noncomputable def rankTwoStackHistory
    (hrank : @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 2)
    (T : LocalHull S) {ε : ℝ} (hε : 0<ε) :
    StackHull P hR ≃ₜ InverseLimit (chainBond P hR hβ hε.le) :=
  Psc.C4PhaseDetectionBinding.rankTwoStackHistory P hR hβ hi hprim hrank T
    (eigenphaseDetectsRP_of_primitive hβ hprim) hε

include hi in
theorem rankTwo_binding
    (hrank : @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 2)
    (T : LocalHull S) : Nonempty (ActualStackBinding P hR hβ hprim) :=
  Psc.C4StackBindingEndpoint.rankTwo_binding P hR hβ hprim hi hrank T
    (eigenphaseDetectsRP_of_primitive hβ hprim)

end Psc.C4ActualPhaseDetection
