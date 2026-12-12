import C4HullQuantitativeRankOne
import C4PotentialQuantitative

/-! # The all-balanced quantitative estimate consumed by native actual geometry. -/

namespace Psc.C4HullPacketRealization

open Function Matrix Set
open Psc.Binomial Psc.Incidence Psc.OccurrenceNewborn Psc.OccurrenceTransport
open Psc.BestPeresTransfer
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalRealization
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerOrdinaryProximal Psc.CoincidenceRank
open Psc.C4HullPacketRealization Psc.C4HullQuantitativeProximal Psc.C4HullQuantitativeRankOne

variable (S : LengthSubst (Fin 3))

/-- Arbitrary balanced estimates, and the literal irreducible-length
dictionary, imply productivity of every integral strict packet, not just
those already seen in a selected swap seed. -/
theorem potential_productive_of_balanced_estimate
    (hβ : 1 < S.β)
    (hM : Irreducible ((inc S.σ).map (Nat.castRingHom ℚ)).charpoly)
    (hℓ : S.ℓ ᵥ* (((inc S.σ).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) =
      S.β • S.ℓ)
    (he : ∀ T : WordPair, Equiv1 T.1 T.2 → BestPeresEstimate S.σ S.ℓ S.β T)
    {p : Packet} (hp : p.Interior S.ℓ) :
    ∃ q, Relation.ReflTransGen (InteriorStep S.σ S.ℓ) p q ∧ q.Diagonal := by
  exact Psc.C4PotentialQuantitative.potential_productive_of_estimate
    S.σ S.ℓ S.β S.ℓ_pos hβ (exact_scaling S) hM hℓ he hp


end Psc.C4HullPacketRealization

namespace Psc.C4HullQuantitativeProximal

open Function Matrix Set
open Psc.Binomial Psc.Incidence Psc.OccurrenceNewborn Psc.OccurrenceTransport
open Psc.BestPeresTransfer
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalRealization
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerOrdinaryProximal Psc.CoincidenceRank
open Psc.C4HullPacketRealization Psc.C4HullQuantitativeProximal Psc.C4HullQuantitativeRankOne

variable (S : LengthSubst (Fin 3))
variable (P : PisotData S) (hR : Bijective (inflateH (S:=S)))

/-- Direct conditional native C4 geometry consumer: ordinary proximality of
every actual compatible-history pair follows from all-balanced quantitative
estimates. No additional stack relation or maximality of realization is
assumed, nor is a cross-toolchain spectral theorem imported. -/
theorem same_history_topologicallyProximal_of_balanced_estimate
    (hβ : 1 < S.β)
    (hM : Irreducible ((inc S.σ).map (Nat.castRingHom ℚ)).charpoly)
    (hℓ : S.ℓ ᵥ* (((inc S.σ).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) =
      S.β • S.ℓ)
    (he : ∀ T : WordPair, Equiv1 T.1 T.2 → BestPeresEstimate S.σ S.ℓ S.β T)
    {T U : Psc.PeriodicPartnerLocalTopology.LocalHull S}
    (hTU : realizeLocal P hR T = realizeLocal P hR U) :
    TopologicallyProximal (Psc.PeriodicPartnerLocalTopology.translate S) T U := by
  exact topologicallyProximal_of_exactProximal S
    (same_history_exactProximal_of_productive S P hR hβ
      (fun p hp => potential_productive_of_balanced_estimate S hβ hM hℓ he hp)
      (T:=T.toHull) (U:=U.toHull) hTU)


end Psc.C4HullQuantitativeProximal

namespace Psc.C4HullQuantitativeRankOne

open Function Matrix Set
open Psc.Binomial Psc.Incidence Psc.OccurrenceNewborn Psc.OccurrenceTransport
open Psc.BestPeresTransfer
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalRealization
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerOrdinaryProximal Psc.CoincidenceRank
open Psc.C4HullPacketRealization Psc.C4HullQuantitativeProximal Psc.C4HullQuantitativeRankOne

variable (S : LengthSubst (Fin 3))
variable (P : PisotData S) (hR : Bijective (inflateH (S:=S)))

/-- The canonical native rank-one definition holds whenever every balanced
literal word pair has the quantitative estimate. -/
theorem rank_one_of_balanced_estimate (hβ : 1 < S.β)
    (hM : Irreducible ((inc S.σ).map (Nat.castRingHom ℚ)).charpoly)
    (hℓ : S.ℓ ᵥ* (((inc S.σ).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) =
      S.β • S.ℓ)
    (he : ∀ T : WordPair, Equiv1 T.1 T.2 → BestPeresEstimate S.σ S.ℓ S.β T) :
    @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 1 :=
  rank_one_of_productive S P hR hβ
    (fun p hp => potential_productive_of_balanced_estimate S hβ hM hℓ he hp)


end Psc.C4HullQuantitativeRankOne
