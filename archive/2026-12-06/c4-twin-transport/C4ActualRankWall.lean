import C4CircleKernel

namespace Psc.C4ActualRankWall
open Function Set Module
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerLocalRealization Psc.PeriodicPartnerEventualCoincidence
open Psc.C4StackPathBinding Psc.C4IntervalWords Psc.C4RankTwoAnchor Psc.CoincidenceRank
open Psc.C4ActualEigenphases Psc.C4AntiPhase
open Psc.C4CircleClass Psc.C4CircleKernel Psc.H4Cech Psc.H4Cech.Cover

variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

/-- Rank two and actual Čech dimension three cannot coexist once the
remaining two source bindings are supplied: literal stack certificates
and regional proximality of the forward-stable partners.

The anti-phase, rational circle-class map, real-lift kernel, three
independent actual eigenfrequencies, and rank-three basis argument are
constructed, not assumed. -/
theorem rank_two_wall_actual (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e) (T : LocalHull S)
    (hi : Irreducible (incidenceQ S).charpoly)
    (hdim : finrank ℚ (CechH1 (LocalHull S)) = 3)
    (hcert : ∀ A B : S.Hull, realize P hR A = realize P hR B →
      Dense (eventual S A.1 B.1) → ∀ a b : ℝ, a < b →
      ∀ u v, Reads A a b u → Reads B a b v →
      Nonempty (IntervalCertificate u v))
    (hrp : ∀ A B : LocalHull S, StableRel P hR A B →
      @RegionallyProximal _ (hullUniformity S) (PeriodicPartnerLocalTopology.translate S) A B) :
    ¬ @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 2 := by
  let : CompactSpace (LocalHull S) :=
    Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  let : AddCommGroup (CechH1 (LocalHull S)) := Module.addCommMonoidToAddCommGroup ℚ
  let : FiniteDimensional ℚ (CechH1 (LocalHull S)) :=
    FiniteDimensional.of_finrank_eq_succ hdim
  exact Psc.C4HullRankWall.rank_two_wall_of_sources hR P hβ hprim T hcert hrp
    (exists_stable_antiphase P hR hβ) phaseClass phaseClass_kernelLift hdim
    (eigenphases P hR hβ) P.u (eigenphases_flow P hR hβ)
    (independent_frequencies P hi)

end Psc.C4ActualRankWall
