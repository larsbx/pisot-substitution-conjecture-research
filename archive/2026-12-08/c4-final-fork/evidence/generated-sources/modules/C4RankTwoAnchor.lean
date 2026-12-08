import C4ClosedFibre

namespace Psc.C4RankTwoAnchor
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalRealization
open Psc.C4ClosedFibre
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S:=S)))
-- Verbatim source: archive/2026-12-06/c4-twin-transport/C4RankTwoAnchor.lean SHA256 950ab3905451c544c3747a59f339322492e26dcf09e1454b4c11d6e4c8e484d6
/-- Forward-stable disjointness, including the zeroth level. -/
def StableRel (A B : LocalHull S) : Prop :=
  ∀ n : ℕ, Rel P hR ((PeriodicPartnerLocalTopology.inflate S)^[n] A)
    ((PeriodicPartnerLocalTopology.inflate S)^[n] B)


-- Verbatim source: archive/2026-12-06/c4-twin-transport/C4RankTwoAnchor.lean SHA256 950ab3905451c544c3747a59f339322492e26dcf09e1454b4c11d6e4c8e484d6
theorem toHull_iterate (k : ℕ) (A : LocalHull S) :
    ((PeriodicPartnerLocalTopology.inflate S)^[k] A).toHull = inflateH^[k] A.toHull := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    change inflateH (((PeriodicPartnerLocalTopology.inflate S)^[k] A).toHull) = _
    rw [ih]


end Psc.C4RankTwoAnchor
