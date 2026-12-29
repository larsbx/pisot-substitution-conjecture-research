import PacketPremiseReflection

namespace Psc.RenewalPacketReflection
open Psc.Incidence Psc.OccurrenceTransport Psc.OccurrenceAncestry
open Psc.OccurrenceNewborn Psc.Binomial Psc.Reduction Psc.Descendants Psc.RenewalPacketBound Psc.RenewalEnumeration

theorem reflected_length (s : Sigma) (inside : Packet → Option Bool)
    (ps : List Packet) (rank : Packet → Nat) (ℓ : Fin 3 → ℝ) (β : ℝ) (K : Nat)
    (sound : ∀ p b, inside p = some b → (b = true ↔ p.Interior ℓ))
    (h : check s inside ps rank = true)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 ≤ β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hk : primitiveCheck s K = true)
    (U : WordPair) (hU : U ∈ bpaStatesNC s) :
    U.1.length ≤ lengthBudget s K ps.toFinset rank ∧
    U.2.length ≤ lengthBudget s K ps.toFinset rank :=
  actual_length_bound s ℓ β K hpos hβ hscale ((primitiveCheck_iff s K).mp hk)
    ps.toFinset rank (check_sound s inside ps rank ℓ sound h) U hU

theorem reflected_enumeration (s : Sigma) (inside : Packet → Option Bool)
    (ps : List Packet) (rank : Packet → Nat) (ℓ : Fin 3 → ℝ) (β : ℝ) (K : Nat)
    (sound : ∀ p b, inside p = some b → (b = true ↔ p.Interior ℓ))
    (h : check s inside ps rank = true)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 ≤ β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hk : primitiveCheck s K = true) :
    let L := lengthBudget s K ps.toFinset rank
    ∃ A, scan s (wordCount L * wordCount L - 6) seeds = some A ∧
      (↑A : Set WordPair) = bpaStatesNC s :=
  certified_enumeration s ℓ β K hpos hβ hscale ((primitiveCheck_iff s K).mp hk)
    ps.toFinset rank (check_sound s inside ps rank ℓ sound h)

theorem reflected_selected_hit (s : Sigma) (inside : Packet → Option Bool)
    (ps : List Packet) (rank : Packet → Nat) (ℓ : Fin 3 → ℝ) (β : ℝ) (K : Nat)
    (sound : ∀ p b, inside p = some b → (b = true ↔ p.Interior ℓ))
    (h : check s inside ps rank = true)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 ≤ β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hk : primitiveCheck s K = true) (p : WordPair) (hp : p ∈ bpaStatesNC s) :
    let L := lengthBudget s K ps.toFinset rank
    ∃ q : WordPair, q.1 = q.2 ∧ ∃ k ≤ wordCount L * wordCount L - 1,
      Psc.RenewalReflection.PathN s k p q :=
  certified_selected_hit s ℓ β K hpos hβ hscale ((primitiveCheck_iff s K).mp hk)
    ps.toFinset rank (check_sound s inside ps rank ℓ sound h) p hp

#print axioms reflected_selected_hit
#print axioms reflected_enumeration
#print axioms reflected_length
end Psc.RenewalPacketReflection
