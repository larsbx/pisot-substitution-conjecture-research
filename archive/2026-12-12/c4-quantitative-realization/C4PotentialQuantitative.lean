import C4BalancedPacketCompletion
import BestPeresTransfer

/-! # Every integral strict packet has diagonal reachability

This is the general literal potential-packet consequence of the estimate
on *all* balanced pairs. No assumption of generation-zero realization by a
single swap seed, finite carrier or geometric hull is needed. -/
namespace Psc.C4PotentialQuantitative

open Psc.Binomial Psc.Incidence Psc.OccurrenceNewborn
open Psc.OccurrenceTransport Psc.BHBoundedFactors Matrix
open Psc.C4BalancedPacketCompletion Psc.BestPeresTransfer

/-- The actual balanced completion yields generation-zero membership in
the actual seed graph. This is a native literal graph, not a proxy carrier. -/
theorem balanced_mark_seed (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ)
    (p : Packet) (hp : p.Interior ℓ) :
    p ∈ seedPackets s ℓ (balancedMark p).words := by
  let m := balancedMark p
  refine ⟨0, ?_⟩
  change ∃ top : Mark m.words.1, ∃ bot : Mark m.words.2,
    (MarkedPair.mk m.words top bot).Overlaps ℓ ∧
    (MarkedPair.mk m.words top bot).packet = p
  exact ⟨m.top,m.bottom,balancedMark_overlaps ℓ p hp,balancedMark_packet p⟩

/-- The #709 native transfer plus constructive literal completion yields
productivity of every integral strict potential packet, not merely the
known members of a finite or swap-specific source carrier. -/
theorem potential_productive_of_estimate (s : Fin 3 → Word)
    (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hM : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
    (hℓ : ℓ ᵥ* (((inc s).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) =
      β • ℓ)
    (h : ∀ T : WordPair, Equiv1 T.1 T.2 → BestPeresEstimate s ℓ β T)
    {p : Packet} (hp : p.Interior ℓ) :
    ∃ q, Relation.ReflTransGen (InteriorStep s ℓ) p q ∧ q.Diagonal := by
  let m := balancedMark p
  exact seed_packets_diagonal_of_estimate s ℓ β hpos hβ hscale hM hℓ m.words
    (h m.words (balancedMark_balanced p)) p (balanced_mark_seed s ℓ p hp)

end Psc.C4PotentialQuantitative
