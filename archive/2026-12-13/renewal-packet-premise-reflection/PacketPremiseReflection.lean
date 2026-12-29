import PacketLengthBound
import PscVerif.OccurrenceFinite

namespace Psc.RenewalPacketReflection
open Psc.Incidence Psc.OccurrenceTransport Psc.OccurrenceAncestry
open Psc.OccurrenceFinite Psc.Descendants Psc.RenewalPacketBound

instance : DecidableEq Packet := fun p q =>
  decidable_of_iff (p.top = q.top ∧ p.bottom = q.bottom ∧ ∀ i, p.delta i = q.delta i) (by
    constructor
    · rintro ⟨ht,hb,hd⟩
      cases p with
      | mk a b d =>
        cases q with
        | mk a' b' d' =>
          change a = a' at ht
          change b = b' at hb
          change ∀ i, d i = d' i at hd
          subst a'; subst b'
          have he : d = d' := funext hd
          subst d'
          rfl
    · intro h
      subst q
      simp)

def seedPacket (T : WordPair) (i : Fin T.1.length) (j : Fin T.2.length) : Packet :=
  (MarkedPair.mk T (markAt T.1 i) (markAt T.2 j)).packet

def child (s : Sigma) (p : Packet) (i : Fin (s p.top).length)
    (j : Fin (s p.bottom).length) : Packet :=
  ⟨(markAt _ i).letter, (markAt _ j).letter,
    (incidenceZ s).mulVec p.delta + residual (markAt _ i).before (markAt _ j).before⟩

theorem child_step (s : Sigma) (p : Packet) (i : Fin (s p.top).length)
    (j : Fin (s p.bottom).length) : DigitStep s p (child s p i j) :=
  ⟨markAt _ i, markAt _ j, rfl⟩

theorem step_child (s : Sigma) (p q : Packet) (h : DigitStep s p q) :
    ∃ i j, q = child s p i j := by
  obtain ⟨a,b,rfl⟩ := h
  refine ⟨markIndex a, markIndex b, ?_⟩
  simp [child, markAt_markIndex]

/-- Unknown signs must reject, even for a target not in the carrier. -/
def contained (inside : Packet → Option Bool) (C : Finset Packet) (q : Packet) : Bool :=
  match inside q with
  | none => false
  | some false => true
  | some true => decide (q ∈ C)

def diag (p : Packet) : Bool :=
  decide (p.top = p.bottom ∧ ∀ i, p.delta i = 0)

theorem diag_iff (p : Packet) : diag p = true ↔ p.Diagonal := by
  simp [diag, Packet.Diagonal, funext_iff]

def seedCheck (inside : Packet → Option Bool) (C : Finset Packet) : Bool :=
  (List.finRange 3).all fun a => (List.finRange 3).all fun b =>
    if a = b then true else
    let T : WordPair := ([a,b],[b,a])

    (List.finRange T.1.length).all fun i =>
      (List.finRange T.2.length).all fun j => contained inside C (seedPacket T i j)

def rowCheck (s : Sigma) (inside : Packet → Option Bool) (C : Finset Packet)
    (rank : Packet → Nat) (p : Packet) : Bool :=
  inside p == some true &&
  (List.finRange (s p.top).length).all (fun i =>
    (List.finRange (s p.bottom).length).all fun j => contained inside C (child s p i j)) &&
  (diag p || (List.finRange (s p.top).length).any fun i =>
    (List.finRange (s p.bottom).length).any fun j =>
      let q := child s p i j
      inside q == some true && decide (q ∈ C ∧ rank q < rank p))

def check (s : Sigma) (inside : Packet → Option Bool) (ps : List Packet)
    (rank : Packet → Nat) : Bool :=
  seedCheck inside ps.toFinset && ps.all (rowCheck s inside ps.toFinset rank)

theorem contained_sound (inside : Packet → Option Bool) (C : Finset Packet)
    (ℓ : Fin 3 → ℝ) (q : Packet)
    (sound : ∀ p b, inside p = some b → (b = true ↔ p.Interior ℓ))
    (h : contained inside C q = true) (hi : q.Interior ℓ) : q ∈ C := by
  unfold contained at h
  split at h
  · simp at h
  · rename_i he
    have := (sound q false he).mpr hi
    contradiction
  · simpa using h

theorem check_sound (s : Sigma) (inside : Packet → Option Bool) (ps : List Packet)
    (rank : Packet → Nat) (ℓ : Fin 3 → ℝ)
    (sound : ∀ p b, inside p = some b → (b = true ↔ p.Interior ℓ))
    (h : check s inside ps rank = true) : RankedCover s ℓ ps.toFinset rank := by
  simp only [check, Bool.and_eq_true, seedCheck, List.all_eq_true,
    List.mem_finRange, forall_const] at h
  refine ⟨?_, ?_, ?_⟩
  · intro T hT a b hab
    obtain ⟨x,y,hxy,rfl⟩ := mem_seeds.mp hT
    have hc := h.1 x y
    simp only [if_neg hxy, List.all_eq_true, List.mem_finRange, forall_const] at hc
    specialize hc (markIndex a) (markIndex b)
    have hi := (MarkedPair.overlaps_iff ℓ _).mp hab
    apply contained_sound inside ps.toFinset ℓ _ sound _ hi
    simpa [seedPacket, markAt_markIndex] using hc
  · intro p hp q hq
    obtain ⟨i,j,rfl⟩ := step_child s p q hq.1
    have hr := h.2 p (List.mem_toFinset.mp hp)
    simp only [rowCheck, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      forall_const] at hr
    exact contained_sound inside ps.toFinset ℓ _ sound (hr.1.2 i j) hq.2
  · intro p hp hd
    have hr := h.2 p (List.mem_toFinset.mp hp)
    simp only [rowCheck, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
      List.mem_finRange, true_and, beq_iff_eq, decide_eq_true_eq] at hr
    rcases hr.2 with hg | he
    · exact (hd ((diag_iff p).mp hg)).elim
    · obtain ⟨i,j,hij,hmem,hlt⟩ := he
      exact ⟨child s p i j,hmem,⟨child_step s p i j,(sound _ true hij).mp rfl⟩,hlt⟩

#print axioms check_sound
end Psc.RenewalPacketReflection
