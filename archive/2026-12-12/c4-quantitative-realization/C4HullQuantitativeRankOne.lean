import C4HullQuantitativeProximal
import PscVerif.CoincidenceRankFoundations
import PscVerif.PeriodicPartnerHullNonempty

namespace Psc.C4HullQuantitativeRankOne
open Function Matrix Set
open Psc.OccurrenceTransport
open Psc.C4HullPacketRealization Psc.C4HullQuantitativeProximal
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalRealization
open Psc.PeriodicPartnerLocalTopology Psc.CoincidenceRank
open Psc.PeriodicPartnerOrdinaryProximal

variable (S : LengthSubst (Fin 3))
variable (P : PisotData S) (hR : Bijective (inflateH (S:=S)))

theorem rank_one_of_productive (hβ : 1 < S.β)
    (hproductive : ∀ p : Packet, p.Interior S.ℓ →
      ∃ q, Relation.ReflTransGen (InteriorStep S.σ S.ℓ) p q ∧ q.Diagonal) :
    @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 1 := by
  classical
  let : UniformSpace (LocalHull S) := hullUniformity S
  change HasCoincidenceRank (PeriodicPartnerLocalTopology.translate S)
    (realizeLocal P hR) 1
  intro x
  constructor
  · exact ⟨{x}, ⟨by simp, by simp⟩, by simp⟩
  · intro F hF
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra hab
    have hpair : realizeLocal P hR a = realizeLocal P hR b :=
      (hF.1 a ha).trans (hF.1 b hb).symm
    exact hF.2 ha hb hab
      (proximal_of_topologicallyProximal
        (topologicallyProximal_of_exactProximal S
          (same_history_exactProximal_of_productive S P hR hβ hproductive
            (T:=a.toHull) (U:=b.toHull) hpair)))

theorem no_higher_rank_of_productive (hβ : 1 < S.β)
    (hproductive : ∀ p : Packet, p.Interior S.ℓ →
      ∃ q, Relation.ReflTransGen (InteriorStep S.σ S.ℓ) p q ∧ q.Diagonal)
    {r : ℕ} (hr : 1 < r) :
    ¬ @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) r := by
  intro hbad
  obtain ⟨T⟩ := S.hull_nonempty hβ
  let x := ofExact S T
  obtain ⟨F, hF, hcard⟩ := (hbad x).1
  have h1 := (rank_one_of_productive S P hR hβ hproductive x).2 F hF
  omega

end Psc.C4HullQuantitativeRankOne
