import C4RankTwoAnchor
import PscVerif.CoincidenceRankFoundations
import PscVerif.StrictSystemCore

namespace Psc.C4StrictAssembly
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerRealization Psc.CoincidenceRank
open Psc.C4RankTwoAnchor Psc.StrictSystem
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S:=S)))
-- Verbatim source: archive/2026-12-07/c4-graded-paths/C4StrictAssembly.lean SHA256 de90eb629b635daf65832bcb55fffc93d9d3e03fafb3a3fcdd0405015d38eb31
/-- Two distinct actual stable companions of the same tiling. These
companions are not asserted to be densely coincident with the tiling. -/
def StableFork : Prop :=
  ∃ T U V : LocalHull S, StableRel P hR T U ∧ StableRel P hR T V ∧ U≠V

theorem no_fork (h : UniquePartner (StableRel P hR)) :
    ¬ StableFork P hR := by
  rintro ⟨T,U,V,hU,hV,hne⟩
  obtain ⟨W,_,hu⟩ := h T
  exact hne ((hu U hU).trans (hu V hV).symm)

theorem no_strict_of_fork (h : UniquePartner (StableRel P hR))
    (hfork : ∀ C, StrictSystem S.σ C → StableFork P hR) :
    ∀ C, ¬ StrictSystem S.σ C :=
  fun C hC => no_fork P hR h (hfork C hC)


end Psc.C4StrictAssembly
