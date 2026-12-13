import PscVerif.OccurrenceTransport

/-! # Literal balanced completion of any integral packet

The positive and negative coordinate words of the integral displacement
give two actual prefix addresses. Appending the opposite marked-prefix
block balances the pair without changing either occurrence. The constructed
balanced pair need not be a legal language word. No arbitrary legal-pair
or swap-seed membership is asserted. -/
namespace Psc.C4BalancedPacketCompletion

open Psc.Binomial Psc.OccurrenceTransport Psc.OccurrenceNewborn

/-- A literal ordered word with prescribed nonnegative integral Parikh counts. -/
def countWord (c : Fin 3 → ℕ) : Word :=
  List.replicate (c 0) 0 ++ List.replicate (c 1) 1 ++ List.replicate (c 2) 2

theorem parikhZ_countWord (c : Fin 3 → ℕ) (a : Fin 3) :
    parikhZ (countWord c) a = (c a : ℤ) := by
  fin_cases a <;> simp [countWord, parikhZ, List.count_replicate]

/-- The residual of the positive/negative parts is exactly the supplied
integer vector, with the native top-minus-bottom sign convention. -/
theorem residual_countWords (d : Fin 3 → ℤ) :
    Psc.OccurrenceTransport.residual (countWord fun a => (d a).toNat)
      (countWord fun a => (-d a).toNat) = d := by
  ext a
  rw [Psc.OccurrenceTransport.residual, Pi.sub_apply, parikhZ_countWord, parikhZ_countWord]
  omega

/-- Actual selected parent marks are carried through the balanced completion.
The opposite full marked-prefix blocks are appended to close the counts. -/
def balancedMark (p : Packet) : MarkedPair :=
  let u := countWord fun a => (p.delta a).toNat
  let v := countWord fun a => (-p.delta a).toNat
  ⟨(u ++ p.top :: (v ++ [p.bottom]), v ++ p.bottom :: (u ++ [p.top])),
    ⟨u, p.top, v ++ [p.bottom], rfl⟩,
    ⟨v, p.bottom, u ++ [p.top], rfl⟩⟩

theorem balancedMark_balanced (p : Packet) :
    Equiv1 (balancedMark p).words.1 (balancedMark p).words.2 := by
  apply equiv1_of_parikhZ_eq
  let u := countWord fun a => (p.delta a).toNat
  let v := countWord fun a => (-p.delta a).toNat
  change parikhZ (u ++ p.top :: (v ++ [p.bottom])) =
    parikhZ (v ++ p.bottom :: (u ++ [p.top]))
  rw [show u ++ p.top :: (v ++ [p.bottom]) = (u ++ [p.top]) ++ (v ++ [p.bottom]) by simp,
      show v ++ p.bottom :: (u ++ [p.top]) = (v ++ [p.bottom]) ++ (u ++ [p.top]) by simp]
  simp only [parikhZ_append]
  abel

/-- This is an exact literal marked occurrence, not merely a pair of labels
or a numerical displacement of an unrelated word. -/
theorem balancedMark_packet (p : Packet) : (balancedMark p).packet = p := by
  cases p with
  | mk a b d =>
    change (Packet.mk a b (Psc.OccurrenceTransport.residual (countWord fun a => (d a).toNat)
      (countWord fun a => (-d a).toNat))) = Packet.mk a b d
    rw [residual_countWords]

/-- Every potential packet with positive strict overlap is an actual
generation-zero source in its own balanced literal word pair. -/
theorem balancedMark_overlaps (ℓ : Fin 3 → ℝ) (p : Packet)
    (hp : p.Interior ℓ) : (balancedMark p).Overlaps ℓ := by
  exact ((balancedMark p).overlaps_iff ℓ).mpr (by rwa [balancedMark_packet])

theorem exists_balanced_mark (ℓ : Fin 3 → ℝ) (p : Packet)
    (hp : p.Interior ℓ) : ∃ m : MarkedPair,
    Equiv1 m.words.1 m.words.2 ∧ m.packet = p ∧ m.Overlaps ℓ :=
  ⟨balancedMark p, balancedMark_balanced p, balancedMark_packet p, balancedMark_overlaps ℓ p hp⟩

/-! The repeated zeros retain their occurrence ordinals; signs are not
erased by the balancing suffix. -/
def mixedPacket : Packet :=
  ⟨1, 2, fun a => if a = 0 then 2 else if a = 1 then -1 else 1⟩

theorem mixed_completion_control :
    (balancedMark mixedPacket).top.before = [0,0,2] ∧
    (balancedMark mixedPacket).bottom.before = [1] ∧
    (balancedMark mixedPacket).top.index = 3 ∧
    (balancedMark mixedPacket).bottom.index = 1 := by
  decide

end Psc.C4BalancedPacketCompletion
