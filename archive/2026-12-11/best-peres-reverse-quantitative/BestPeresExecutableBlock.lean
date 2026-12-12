import BestPeresReverse

/-! Explicit block parameters, rather than existentially choosing them.
The executable comparison and native literal packet correspondence remain
premises until their serialized witness is independently reflected in Lean. -/
namespace Psc.BestPeresExecutableBlock

open Psc.BestPeresReverse Psc.OccurrenceTransport Psc.OccurrenceMass
open Psc.OccurrenceNewborn PscVerif.PhysicalMass

theorem consume (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (S : Finset Packet) (D : ℕ) (q : ℚ)
    (hD : 0 < D) (hq : 0 < q) (hq1 : q < 1)
    (hn : ∀ i j : PacketState S, 0 ≤ normalizedCounts s S β i j)
    (hb : ∀ i : PacketState S,
      action (normalizedCounts s S β) (fun r => packetMass ℓ r.val) i ≤ packetMass ℓ i.val)
    (hblock : ∀ i : PacketState S,
      evolve (normalizedCounts s S β) (fun r => packetMass ℓ r.val) D i ≤
        (q : ℝ) * packetMass ℓ i.val) :
    ∀ k (i : PacketState S),
      evolve (normalizedCounts s S β) (fun r => packetMass ℓ r.val) k i ≤
        (q : ℝ) ^ (k / D) * packetMass ℓ i.val := by
  intro k i
  exact block_decay (normalizedCounts s S β) (fun r => packetMass ℓ r.val)
    hn hb (q : ℝ) (by exact_mod_cast hq.le) D hblock k i

#print axioms consume
end Psc.BestPeresExecutableBlock
