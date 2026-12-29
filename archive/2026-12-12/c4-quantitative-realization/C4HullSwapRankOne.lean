import C4HullEstimateConsumer
import BestPeresBalancedExtension

/-!
# Conditional actual rank-one result from the literal swap estimate

This composes the balanced-word bound extension and the actual packet
realization/finite-depth proof with the very same ordinary-hull uniformity
and full native realization used by the rank-two assembly. It never assumes
that a torus coordinate alone separates solenoid histories.
-/
namespace Psc.C4HullSwapRankOne

open Function Matrix Set
open Psc.Binomial Psc.Incidence Psc.OccurrenceTransport
open Psc.BestPeresTransfer Psc.BestPeresBalancedExtension
open Psc.C4HullPacketRealization Psc.C4HullQuantitativeRankOne
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalRealization
open Psc.PeriodicPartnerLocalTopology Psc.CoincidenceRank

variable (S : LengthSubst (Fin 3))
variable (P : PisotData S) (hR : Bijective (inflateH (S:=S)))

/-- Direct composition from the original swap-pair polarity and count
contract. It is conditional on the literal tagged-count bound, not a new
native proof of the external estimate. -/
theorem rank_one_of_swap_bound (hβ : 1 < S.β)
    (hM : Irreducible ((inc S.σ).map (Nat.castRingHom ℚ)).charpoly)
    (hℓ : S.ℓ ᵥ* (((inc S.σ).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) =
      S.β • S.ℓ)
    (C ε : ℝ) (hC : 0 ≤ C) (he : 0 < ε) (he1 : ε < 1)
    (h : SwapBound S.σ S.ℓ S.β C ε) :
    @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 1 :=
  rank_one_of_balanced_estimate S P hR hβ hM hℓ
    (all_balanced_estimate S.σ S.ℓ S.β C ε S.ℓ_pos hβ hC he he1
      (exact_scaling S) h)

/-- The genuine geometric hull already carries the exact length row.
This wrapper derives the incidence/Perron binding from the intrinsic
literal image scaling of its LengthSubst input. -/
theorem rank_one_of_intrinsic_swap_bound (hβ : 1 < S.β)
    (hM : Irreducible ((inc S.σ).map (Nat.castRingHom ℚ)).charpoly)
    (C ε : ℝ) (hC : 0 ≤ C) (he : 0 < ε) (he1 : ε < 1)
    (h : SwapBound S.σ S.ℓ S.β C ε) :
    @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 1 :=
  rank_one_of_swap_bound S P hR hβ hM (exact_left_eigen S) C ε hC he he1 h

/-- Any proposed higher rank in the same actual full-history factor is
excluded, regardless of determinant. The genuine hull nonemptiness
theorem prevents a vacuous rank assertion. -/
theorem no_higher_rank_of_swap_bound (hβ : 1 < S.β)
    (hM : Irreducible ((inc S.σ).map (Nat.castRingHom ℚ)).charpoly)
    (hℓ : S.ℓ ᵥ* (((inc S.σ).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) =
      S.β • S.ℓ)
    (C ε : ℝ) (hC : 0 ≤ C) (he : 0 < ε) (he1 : ε < 1)
    (h : SwapBound S.σ S.ℓ S.β C ε) {r : ℕ} (hr : 1 < r) :
    ¬ @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) r := by
  intro hbad
  obtain ⟨T⟩ := S.hull_nonempty hβ
  let x := ofExact S T
  obtain ⟨F, hF, hcard⟩ := (hbad x).1
  have h1 := (rank_one_of_swap_bound S P hR hβ hM hℓ C ε hC he he1 h x).2 F hF
  omega

end Psc.C4HullSwapRankOne
