import BestPeresExecutableBlock

/-! Literal digit addresses and a decreasing natural rank suffice to
reconstruct the reachability premise of the finite native certificate.
The source-to-native carrier identification is a separate obligation. -/
namespace Psc.BestPeresRankBinding

open Psc.BestPeresReverse Psc.OccurrenceTransport Psc.OccurrenceMass
open Psc.OccurrenceFinite Psc.OccurrenceNewborn Psc.OccurrenceInverse
open Psc.OccurrenceSuccessor Matrix
open scoped BigOperators

/-- The executable displacement convention is bottom minus top. -/
theorem digit_shift (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (p : Packet) (i : Fin (s p.top).length) (j : Fin (s p.bottom).length) :
    -offset ℓ (digitPacket s p i j).delta =
      β * (-offset ℓ p.delta) +
      physicalLength ℓ ((s p.bottom).take j) -
      physicalLength ℓ ((s p.top).take i) := by
  simp only [digitPacket, markAt, offset_affine s ℓ β hscale]
  ring

/-- In the irreducible rational incidence regime the physical
offset does not collapse distinct integral residuals. -/
theorem offset_injective (M : Matrix (Fin 3) (Fin 3) ℚ)
    (hM : Irreducible M.charpoly) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hℓ : ℓ ᵥ* M.map (algebraMap ℚ ℝ) = β • ℓ) (hℓ0 : ℓ ≠ 0) :
    Function.Injective (offset ℓ) := by
  intro r t he
  let w : Fin 3 → ℚ := fun a => (r a : ℚ) - (t a : ℚ)
  have hw : ℓ ⬝ᵥ (algebraMap ℚ ℝ ∘ w) = 0 := by
    have hcast : algebraMap ℚ ℝ ∘ w =
        (fun a => (r a : ℝ)) - (fun a => (t a : ℝ)) := by
      ext a
      simp [w]
    rw [hcast, dotProduct_sub]
    exact sub_eq_zero.mpr he
  have hz := rational_length_injective M hM ℓ β hℓ hℓ0 w hw
  funext a
  have ha := congrFun hz a
  change (r a : ℚ) - (t a : ℚ) = 0 at ha
  exact_mod_cast sub_eq_zero.mp ha

/-- Physical zero with the correct equal-letter test is literally diagonal,
not just a zero-overlap or equal-label surrogate. -/
theorem diagonal_of_physical (ℓ : Fin 3 → ℝ)
    (hinj : Function.Injective (offset ℓ)) (p : Packet)
    (ht : p.top = p.bottom) (hs : -offset ℓ p.delta = 0) :
    p.Diagonal := by
  refine ⟨ht, hinj ?_⟩
  have h : offset ℓ p.delta = 0 := by linarith
  rw [h]
  simp [offset, dotProduct]

/-- A positive literal retained address gives the native normalized edge,
without assuming a separately supplied graph multiplicity. -/
theorem address_edge (s : Fin 3 → Word) (S : Finset Packet) (β : ℝ)
    (hβ : 0 < β) (p q : PacketState S)
    (i : Fin (s p.val.top).length) (j : Fin (s p.val.bottom).length)
    (he : digitPacket s p.val i j = q.val) :
    0 < normalizedCounts s S β p q := by
  have hd := digitPacket_digitStep s p.val i j
  rw [he] at hd
  have hc : 0 < Psc.OccurrenceMassStrict.forwardCounts s S p q :=
    (Psc.OccurrencePhysicalBudget.inverseCounts_pos_iff s S q p).mpr
      ((nonempty_inverse_iff_digitStep s q.val p.val).mpr hd)
  exact div_pos hc hβ

/-- Rank zero must carry a genuine positive diagonal digit address. -/
def Exit (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (p : Packet) : Prop :=
  ∃ i : Fin (s p.top).length, ∃ j : Fin (s p.bottom).length,
    (digitPacket s p i j).Diagonal ∧ 0 < packetMass ℓ (digitPacket s p i j)

/-- Every certified rank yields a native path to a literal loss row.
No BFS implementation or numeric rank optimality is trusted. -/
theorem rank_reach (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (S : Finset Packet) (hβ : 0 < β) (rank : PacketState S → ℕ)
    (zero : ∀ p, rank p = 0 → Exit s ℓ p.val)
    (step : ∀ p, 0 < rank p → ∃ q : PacketState S,
      ∃ i : Fin (s p.val.top).length, ∃ j : Fin (s p.val.bottom).length,
      digitPacket s p.val i j = q.val ∧ rank q < rank p) :
    ∀ p : PacketState S, ∃ q : PacketState S,
      Relation.ReflTransGen (fun a b => 0 < normalizedCounts s S β a b) p q ∧
      Exit s ℓ q.val := by
  have aux : ∀ n : ℕ, ∀ p : PacketState S, rank p = n →
      ∃ q : PacketState S,
        Relation.ReflTransGen (fun a b => 0 < normalizedCounts s S β a b) p q ∧
        Exit s ℓ q.val := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p hp
      by_cases hz : rank p = 0
      · exact ⟨p, .refl, zero p hz⟩
      · obtain ⟨q, i, j, he, hlt⟩ := step p (Nat.pos_of_ne_zero hz)
        obtain ⟨r, hr, hx⟩ := ih (rank q) (by simpa only [hp] using hlt) q rfl
        exact ⟨r, .head (address_edge s S β hβ p q i j he) hr, hx⟩
  intro p
  exact aux (rank p) p rfl

/-- The original native existence result now consumes literal ranks. -/
theorem rank_block_certificate (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (S : Finset Packet) [Nonempty (PacketState S)]
    (hℓ : ∀ a, 0 ≤ ℓ a) (hβ : 0 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hstrict : ∀ p ∈ S, ¬p.Diagonal)
    (hmass : ∀ p : PacketState S, 0 < packetMass ℓ p.val)
    (rank : PacketState S → ℕ)
    (zero : ∀ p, rank p = 0 → Exit s ℓ p.val)
    (step : ∀ p, 0 < rank p → ∃ q : PacketState S,
      ∃ i : Fin (s p.val.top).length, ∃ j : Fin (s p.val.bottom).length,
      digitPacket s p.val i j = q.val ∧ rank q < rank p) :
    ∃ (D : ℕ) (q : ℚ), 0 < D ∧ 0 < q ∧ q < 1 ∧
      ∀ k (p : PacketState S),
        evolve (normalizedCounts s S β) (fun r => packetMass ℓ r.val) k p ≤
          (q : ℝ) ^ (k / D) * packetMass ℓ p.val := by
  exact literal_strict_block_certificate s ℓ β S hℓ hβ hscale hstrict hmass
    (rank_reach s ℓ β S hβ rank zero step)

#print axioms Psc.BestPeresRankBinding.digit_shift
#print axioms Psc.BestPeresRankBinding.offset_injective
#print axioms Psc.BestPeresRankBinding.diagonal_of_physical
#print axioms Psc.BestPeresRankBinding.address_edge
#print axioms Psc.BestPeresRankBinding.rank_reach
#print axioms Psc.BestPeresRankBinding.rank_block_certificate
end Psc.BestPeresRankBinding
