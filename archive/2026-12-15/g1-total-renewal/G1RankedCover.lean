import PaperLibG1Native
import PacketLengthBound

/-! Supply the mathematical ranked cover required by the packet budget.
The rank is the least length of a strict literal path to a labelled diagonal.
The construction makes no computability claim about real comparisons. -/

namespace Psc.G1RankedCover

open Polynomial
open Psc.Binomial Psc.Incidence Psc.Reduction Psc.Descendants
open Psc.OccurrenceNewborn Psc.OccurrenceTransport Psc.OccurrenceAncestry
open Psc.ExternalG1 Psc.RenewalPacketBound

local instance : PaperLib.Pisot.Native.AlphabetSize 3 := ⟨by decide⟩
local instance : Nat.AtLeastTwo 3 := ⟨by decide⟩

/-- The ordered marks live in each InteriorStep. At depth zero both
the labels and the entire integral offset must agree. -/
def Hit (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) : Nat → Packet → Prop
  | 0, p => p.Diagonal
  | n+1, p => ∃ q, InteriorStep s ℓ p q ∧ Hit s ℓ n q

theorem hit_of_path {s : Fin 3 → Word} {ℓ : Fin 3 → ℝ} {p q : Packet}
    (path : Relation.ReflTransGen (InteriorStep s ℓ) p q) (hd : q.Diagonal) :
    ∃ n, Hit s ℓ n p := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, hd⟩
  | @head a b edge _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n+1, b, edge, hn⟩

/-- Only one child needs to decrease. Closure is needed for every child. -/
theorem rank_of_paths (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (C : Finset Packet)
    (cover : ∀ T ∈ (seeds : Finset WordPair), CoversWords ℓ T (↑C : Set Packet))
    (closed : ∀ p ∈ C, ∀ q, InteriorStep s ℓ p q → q ∈ C)
    (paths : ∀ p ∈ C, ∃ q, Relation.ReflTransGen (InteriorStep s ℓ) p q ∧ q.Diagonal) :
    ∃ rank : Packet → Nat, RankedCover s ℓ C rank ∧
      ∀ p ∈ C, Hit s ℓ (rank p) p ∧ ∀ n, Hit s ℓ n p → rank p ≤ n := by
  classical
  have total : ∀ p : Packet, ∃ n, p ∈ C → Hit s ℓ n p := by
    intro p
    by_cases hp : p ∈ C
    · obtain ⟨q, hq, hd⟩ := paths p hp
      obtain ⟨n, hn⟩ := hit_of_path hq hd
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  let rank : Packet → Nat := fun p => Nat.find (total p)
  have least : ∀ p ∈ C, Hit s ℓ (rank p) p ∧ ∀ n, Hit s ℓ n p → rank p ≤ n := by
    intro p hp
    exact ⟨Nat.find_spec (total p) hp, fun _ hn => Nat.find_min' (total p) (fun _ => hn)⟩
  refine ⟨rank, ⟨cover, closed, ?_⟩, least⟩
  intro p hp hd
  have h := (least p hp).1
  cases e : rank p with
  | zero =>
    rw [e] at h
    exact (hd h).elim
  | succ n =>
    rw [e] at h
    change ∃ q, InteriorStep s ℓ p q ∧ Hit s ℓ n q at h
    obtain ⟨q, he, hq⟩ := h
    have hc := closed p hp q he
    exact ⟨q, hc, he, Nat.lt_succ_of_le ((least q hc).2 n hq)⟩

-- Separate set membership from finite union membership while both
-- carriers are variables, before specializing to a computed union.
private theorem enlarge_cover (ℓ : Fin 3 → ℝ) (T : WordPair)
    (U V : Finset Packet) (h : CoversWords ℓ T (↑U : Set Packet))
    (sub : ∀ p ∈ U, p ∈ V) : CoversWords ℓ T (↑V : Set Packet) := by
  intro a b hab
  exact Finset.mem_coe.mpr (sub _ (Finset.mem_coe.mp (h a b hab)))

set_option maxHeartbeats 1000000 in
private theorem union_covers (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ)
    (S : Finset WordPair) (F : WordPair → Finset Packet)
    (spec : ∀ T, CoversWords ℓ T (↑(F T) : Set Packet) ∧
      (∀ p ∈ F T, ∀ q, InteriorStep s ℓ p q → q ∈ F T) ∧
      (∀ p ∈ F T, p.Interior ℓ)) :
    ∃ C : Finset Packet,
      (∀ T ∈ S, CoversWords ℓ T (↑C : Set Packet)) ∧
      (∀ p ∈ C, ∀ q, InteriorStep s ℓ p q → q ∈ C) ∧
      (∀ p ∈ C, p.Interior ℓ) := by
  classical
  let C := S.biUnion F
  have mem : ∀ p : Packet, p ∈ C ↔ ∃ T ∈ S, p ∈ F T :=
    fun _ => Finset.mem_biUnion
  refine ⟨C, ?_, ?_, ?_⟩
  · intro T hT
    exact enlarge_cover ℓ T (F T) C (spec T).1
      (fun p ht => (mem p).mpr ⟨T,hT,ht⟩)
  · intro p hpc q he
    obtain ⟨T,hT,ht⟩ := (mem p).mp hpc
    exact (mem q).mpr ⟨T,hT,(spec T).2.1 p ht q he⟩
  · intro p hpc
    obtain ⟨T,_,ht⟩ := (mem p).mp hpc
    exact (spec T).2.2 p ht

set_option maxHeartbeats 800000 in
/-- Take the finite union of the strict covers for the actual ordered seeds.
No separate finite graph, exit premise or determinant condition is input. -/
theorem native_ranked_cover (s : Fin 3 → Word) (β : ℝ) (h : NativePIP s β) :
    ∃ (ℓ : Fin 3 → ℝ) (C : Finset Packet) (rank : Packet → Nat),
      PaperLib.Pisot.Native.IsPerronLength s β ℓ ∧
      (∀ p ∈ C, p.Interior ℓ) ∧ RankedCover s ℓ C rank ∧
      ∀ p ∈ C, Hit s ℓ (rank p) p ∧ ∀ n, Hit s ℓ n p → rank p ≤ n := by
  classical
  obtain ⟨hp,hP⟩ := nativePIP_upstream s β h
  obtain ⟨ℓ,hl⟩ := PaperLib.Pisot.Native.exists_native_perron_length s β hp hP
  have hcast : (Nat.cast : ℕ → ℚ) = ⇑(Nat.castRingHom ℚ) := rfl
  have hirr : Irreducible ((inc s).map (Nat.cast : ℕ → ℚ)).charpoly := by
    rw [hcast]
    exact h.2.1
  have hpisot : ∀ z : ℂ, aeval z ((inc s).map (Nat.cast : ℕ → ℚ)).charpoly = 0 →
      z ≠ (β : ℂ) → ‖z‖ < 1 := by
    intro z hz hne
    rw [hcast, Polynomial.aeval_def] at hz
    exact (h.2.2.2.2 z hz hne).2
  have pieces :=
    Psc.BHPisotFiniteBPA.finite_closed_packet_cover_of_pisot s ℓ β hl.1
      (scaling_of_perron s β ℓ hl) hirr hpisot
  let F := fun T => Classical.choose (pieces T)
  have spec := fun T => Classical.choose_spec (pieces T)
  obtain ⟨C,cover,closed,strict⟩ := union_covers s ℓ seeds F spec
  obtain ⟨rank,cert,least⟩ := rank_of_paths s ℓ C cover closed
    (fun p hpc => all_source_diagonal s β ℓ hp hP hl p (strict p hpc))
  exact ⟨ℓ,C,rank,hl,strict,cert,least⟩

/-- Supply the previously conditional packet premise for the actual track
bound. K can be any independently checked positive incidence power. -/
theorem native_track_budget (s : Fin 3 → Word) (β : ℝ) (h : NativePIP s β)
    (K : Nat) (hk : primitiveCheck s K = true) :
    ∃ (ℓ : Fin 3 → ℝ) (C : Finset Packet) (rank : Packet → Nat),
      PaperLib.Pisot.Native.IsPerronLength s β ℓ ∧ RankedCover s ℓ C rank ∧
      ∀ U ∈ bpaStatesNC s, U.1.length ≤ lengthBudget s K C rank ∧
        U.2.length ≤ lengthBudget s K C rank := by
  obtain ⟨ℓ,C,rank,hl,_,cert,_⟩ := native_ranked_cover s β h
  exact ⟨ℓ,C,rank,hl,cert,actual_length_bound s ℓ β K hl.1 h.2.2.1.le
    (scaling_of_perron s β ℓ hl) ((primitiveCheck_iff s K).mp hk) C rank cert⟩

theorem mixed_zero_refused (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (p : Packet)
    (hne : p.top ≠ p.bottom) : ¬ Hit s ℓ 0 p := by
  intro h
  have hd : p.Diagonal := h
  exact hne hd.1

theorem trapped_refused (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (C : Finset Packet)
    (p : Packet) (hp : p ∈ C) (hd : ¬ p.Diagonal)
    (trap : ∀ q, InteriorStep s ℓ p q → q = p) (rank : Packet → Nat) :
    ¬ RankedCover s ℓ C rank := by
  intro cert
  obtain ⟨q,_,he,hlt⟩ := cert.descend p hp hd
  rw [trap q he] at hlt
  exact (Nat.lt_irrefl _ hlt)

end Psc.G1RankedCover

#print axioms Psc.G1RankedCover.hit_of_path
#print axioms Psc.G1RankedCover.rank_of_paths
#print axioms Psc.G1RankedCover.native_ranked_cover
#print axioms Psc.G1RankedCover.native_track_budget
#print axioms Psc.G1RankedCover.mixed_zero_refused
#print axioms Psc.G1RankedCover.trapped_refused
