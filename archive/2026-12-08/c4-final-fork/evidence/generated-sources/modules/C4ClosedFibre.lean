import PscVerif.PeriodicPartnerLocalRealization

namespace Psc.C4ClosedFibre
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalRealization
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S:=S)))
-- Verbatim source: archive/2026-12-06/c4-twin-transport/C4ClosedFibre.lean SHA256 677143a0ba8ef72ee1734a87a65421222e68a7efb3dcd6f696dfcb94165cbb42
/-- Disjointness of actual tiles, not just of the vertices. -/
def Rel (T U : LocalHull S) : Prop :=
  realizeLocal P hR T = realizeLocal P hR U ∧
    ∀ p, p ∈ T.toHull.1 → p ∉ U.toHull.1


end Psc.C4ClosedFibre
