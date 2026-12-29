/-
Conditional source-native BH, residual A1' and canonical strict-system
exclusion from the Best–Peres estimate on literal swap seeds.

The finite closed carrier is obtained by the existing Pisot arithmetic
certificate, and the selected bounded path retains the ordered literal
digit marks on both tracks. An arbitrary C4 carrier is not claimed to
be seed-realizable.
-/
import BestPeresFirstHit
import BestPeresTransfer
import PscVerif.StrictSystemCore

namespace Psc.BestPeresBHBounds

open Psc.Binomial Psc.Incidence Psc.Reduction Psc.Descendants
open Psc.OccurrenceNewborn Psc.OccurrenceTransport Psc.OccurrenceFinite
open Psc.BHFiniteReachability Psc.BHFiniteCarrier Psc.BHBoundedFactors
open Psc.BestPeresTransfer
open Matrix Polynomial

theorem Steps.reach {α : Type} {r : α → α → Prop} {a b : α} {n : ℕ}
    (h : Steps r a b n) : Relation.ReflTransGen r a b := by
  induction h with
  | refl => exact .refl
  | cons e _ ih => exact .head e ih

theorem steps_of_reach {α : Type} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) : ∃ n, Steps r a b n := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .refl _⟩
  | head e _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n+1, .cons e hn⟩

theorem hit_of_reach {α : Type} {r : α → α → Prop} {goal : α → Prop}
    {a b : α} (h : Relation.ReflTransGen r a b) (hg : goal b) :
    ∃ xs, Hit r goal a xs := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[_], .target _ hg⟩
  | head e _ ih =>
    obtain ⟨xs,hxs⟩ := ih
    exact ⟨_, .step e hxs⟩

/-- Native exact finite-carrier bound on the length of a selected diagonal
witness from ANY actual member, not inevitable hitting. -/
theorem seed_diagonal_bounded_of_estimate (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hM : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
    (hℓ : ℓ ᵥ* (((inc s).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) = β • ℓ)
    (T : WordPair) (he : BestPeresEstimate s ℓ β T)
    (hfin : (seedPackets s ℓ T).Finite) {p : Packet} (hp : p ∈ seedPackets s ℓ T) :
    ∃ n < hfin.toFinset.card, ∃ q, Steps (InteriorStep s ℓ) p q n ∧ q.Diagonal := by
  classical
  obtain ⟨q,hq,hdiag⟩ := seed_packets_diagonal_of_estimate s ℓ β hpos hβ hscale hM hℓ T he p hp
  obtain ⟨xs,hxs⟩ := hit_of_reach hq hdiag
  let C := hfin.toFinset
  have hpc : p ∈ C.toList := by
    exact Finset.mem_toList.mpr (hfin.mem_toFinset.mpr hp)
  have hclosed : ∀ a ∈ C.toList, ∀ b, InteriorStep s ℓ a b → b ∈ C.toList := by
    intro a ha b hb
    exact Finset.mem_toList.mpr (hfin.mem_toFinset.mpr
      (seedPackets_closed (hfin.mem_toFinset.mp (Finset.mem_toList.mp ha)) hb))
  obtain ⟨n,hn,q,hsteps,hq⟩ := finite_hit_steps hxs C.toList hpc hclosed
  rw [Finset.length_toList] at hn
  exact ⟨n,hn,q,hsteps,hq⟩

/-- Displacement-zero boundary hitting for every actual source, including
every cyclic source. Full diagonal hitting is stronger. -/
theorem seed_boundary_bounded_of_estimate (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hM : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
    (hℓ : ℓ ᵥ* (((inc s).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) = β • ℓ)
    (T : WordPair) (he : BestPeresEstimate s ℓ β T)
    (hfin : (seedPackets s ℓ T).Finite) {p : Packet} (hp : p ∈ seedPackets s ℓ T) :
    ∃ n < hfin.toFinset.card, ∃ q, Steps (InteriorStep s ℓ) p q n ∧ q.delta = 0 := by
  obtain ⟨n,hn,q,hq,hdiag⟩ :=
    seed_diagonal_bounded_of_estimate s ℓ β hpos hβ hscale hM hℓ T he hfin hp
  exact ⟨n,hn,q,hq,hdiag.2⟩

/-- A target-specific first-hit witness for BH itself: all intermediate
vertices have nonzero integral displacement, with no repeated state.
Stopping at an earlier boundary is allowed even if labels differ, so
this certificate does not confuse BH and the diagonal condition. -/
theorem seed_boundary_firstHit_of_estimate
    (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hM : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
    (hℓ : ℓ ᵥ* (((inc s).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) = β • ℓ)
    (T : WordPair) (he : BestPeresEstimate s ℓ β T)
    (hfin : (seedPackets s ℓ T).Finite) {p : Packet} (hp : p ∈ seedPackets s ℓ T) :
    ∃ xs, FirstHit (InteriorStep s ℓ) (fun q => q.delta = 0) p xs ∧
      xs.Nodup ∧ (∀ q ∈ xs, q ∈ seedPackets s ℓ T) ∧
      xs.length - 1 < hfin.toFinset.card := by
  classical
  obtain ⟨q,hq,hdiag⟩ := seed_packets_diagonal_of_estimate s ℓ β
    hpos hβ hscale hM hℓ T he p hp
  obtain ⟨ws,hws⟩ := hit_of_reach (goal := fun q : Packet => q.delta = 0) hq hdiag.2
  let C := hfin.toFinset
  have hpc : p ∈ C.toList := Finset.mem_toList.mpr (hfin.mem_toFinset.mpr hp)
  have hclosed : ∀ a ∈ C.toList, ∀ b, InteriorStep s ℓ a b → b ∈ C.toList := by
    intro a ha b hb
    exact Finset.mem_toList.mpr (hfin.mem_toFinset.mpr
      (seedPackets_closed (hfin.mem_toFinset.mp (Finset.mem_toList.mp ha)) hb))
  obtain ⟨xs,hxs,hnd,hcover,hlen⟩ := firstHit_bound hws C.toList hpc hclosed
  rw [Finset.length_toList] at hlen
  exact ⟨xs,hxs,hnd,fun _ hmem => hfin.mem_toFinset.mp
    (Finset.mem_toList.mp (hcover _ hmem)),hlen⟩

/-- Transfer a selected finite packet walk to exact whole-word occurrences
with the SAME number of edges. Both original ordered digit marks and
their source words are retained at each WholeStep, including repeated
letter labels. No chosen localization or block-balance premise is used. -/
theorem whole_steps_lift (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ)
    {p q : Packet} {n : ℕ} (hpath : Steps (InteriorStep s ℓ) p q n)
    (m : MarkedPair) (hp : m.packet = p) :
    ∃ m', Steps (WholeStep s ℓ) m m' n ∧ m'.packet = q := by
  induction hpath generalizing m with
  | refl => exact ⟨m, .refl _, hp⟩
  | @cons p r q n hedge _ ih =>
      subst p
      obtain ⟨⟨dt,db,hq⟩, hint⟩ := hedge
      let mnext := m.inflate s dt db
      have hnext := (m.inflate_packet s dt db).trans hq.symm
      have hint' : mnext.packet.Interior ℓ := by
        rw [hnext]
        exact hint
      have hov : mnext.Overlaps ℓ := (MarkedPair.overlaps_iff ℓ _).mpr hint'
      obtain ⟨m',hpath,hfinal⟩ := ih mnext hnext
      exact ⟨m', .cons ⟨dt,db,rfl,hov⟩ hpath, hfinal⟩

theorem whole_steps_words (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ)
    {m m' : MarkedPair} {n : ℕ} (h : Steps (WholeStep s ℓ) m m' n) :
    m'.words = (((subst s)^[n] m.words.1), ((subst s)^[n] m.words.2)) := by
  induction h with
  | refl => simp
  | @cons p r q n hedge _ ih =>
      obtain ⟨dt,db,hedge',_⟩ := hedge
      have hewords := congrArg MarkedPair.words hedge'
      change (subst s p.words.1, subst s p.words.2) = r.words at hewords
      rw [← hewords] at ih
      change q.words =
        (((subst s)^[n] (subst s p.words.1)), ((subst s)^[n] (subst s p.words.2))) at ih
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact ih

/-- A replay transcript records the actual pair of zero-based child
ordinals at every edge of a whole marked-word history, retaining its source
and literal inflated target. This strengthens a list of packet labels:
equal-target parallel digits are not identified. -/
inductive WholeTrace (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) :
    MarkedPair → List (ℕ × ℕ) → MarkedPair → Prop
  | refl (m : MarkedPair) : WholeTrace s ℓ m [] m
  | cons {m t : MarkedPair} {xs : List (ℕ × ℕ)}
      (dt : Mark (s m.top.letter)) (db : Mark (s m.bottom.letter))
      (h : (m.inflate s dt db).Overlaps ℓ)
      (tail : WholeTrace s ℓ (m.inflate s dt db) xs t) :
      WholeTrace s ℓ m ((dt.index,db.index) :: xs) t

theorem whole_trace_of_steps (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ)
    {m t : MarkedPair} {n : ℕ} (h : Steps (WholeStep s ℓ) m t n) :
    ∃ xs, WholeTrace s ℓ m xs t ∧ xs.length = n := by
  induction h with
  | refl => exact ⟨[], .refl _, rfl⟩
  | cons hedge _ ih =>
      obtain ⟨dt,db,rfl,hov⟩ := hedge
      obtain ⟨xs,hxs,hlen⟩ := ih
      exact ⟨_, .cons dt db hov hxs, by simp [hlen]⟩

theorem WholeTrace.steps {s : Fin 3 → Word} {ℓ : Fin 3 → ℝ}
    {m t : MarkedPair} {xs : List (ℕ × ℕ)} (h : WholeTrace s ℓ m xs t) :
    Steps (WholeStep s ℓ) m t xs.length := by
  induction h with
  | refl => exact .refl _
  | cons dt db hov _ ih =>
    exact .cons ⟨dt, db, rfl, hov⟩ ih

/-- The bounded selected witness from the complete seed domain replays
from ANY concrete marked overlap, not just a graph representative. -/
theorem whole_seed_bounded_target_of_estimate (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hM : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
    (hℓ : ℓ ᵥ* (((inc s).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) = β • ℓ)
    (T : WordPair) (he : BestPeresEstimate s ℓ β T)
    (hfin : (seedPackets s ℓ T).Finite)
    (k : ℕ) (top : Mark ((subst s)^[k] T.1)) (bot : Mark ((subst s)^[k] T.2))
    (hover : (MarkedPair.mk (((subst s)^[k] T.1), ((subst s)^[k] T.2)) top bot).Overlaps ℓ) :
    let m := MarkedPair.mk (((subst s)^[k] T.1), ((subst s)^[k] T.2)) top bot
    ∃ n < hfin.toFinset.card, ∃ m', Steps (WholeStep s ℓ) m m' n ∧ m'.packet.Diagonal := by
  dsimp only
  let m := MarkedPair.mk (((subst s)^[k] T.1), ((subst s)^[k] T.2)) top bot
  have hp : m.packet ∈ seedPackets s ℓ T := ⟨k, top, bot, hover, rfl⟩
  obtain ⟨n,hn,q,hq,hd⟩ := seed_diagonal_bounded_of_estimate s ℓ β hpos hβ hscale
    hM hℓ T he hfin hp
  obtain ⟨m',hm',heq⟩ := whole_steps_lift s ℓ hq m rfl
  exact ⟨n,hn,m',hm',heq.symm ▸ hd⟩

/-- Exact bounded occurrence transcript for a selected witness from
a supplied actual occurrence, with diagonal checked at the terminal mark.
The proof is existential rather than an executable shortest-path
algorithm. -/
theorem whole_seed_addressed_target_of_estimate
    (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hM : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
    (hℓ : ℓ ᵥ* (((inc s).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) = β • ℓ)
    (T : WordPair) (he : BestPeresEstimate s ℓ β T)
    (hfin : (seedPackets s ℓ T).Finite)
    (k : ℕ) (top : Mark ((subst s)^[k] T.1)) (bot : Mark ((subst s)^[k] T.2))
    (hover : (MarkedPair.mk (((subst s)^[k] T.1), ((subst s)^[k] T.2)) top bot).Overlaps ℓ) :
    let m := MarkedPair.mk (((subst s)^[k] T.1), ((subst s)^[k] T.2)) top bot
    ∃ xs, xs.length < hfin.toFinset.card ∧
      ∃ m', WholeTrace s ℓ m xs m' ∧ m'.packet.Diagonal := by
  dsimp only
  obtain ⟨n,hn,m',hm,hd⟩ := whole_seed_bounded_target_of_estimate s ℓ β
    hpos hβ hscale hM hℓ T he hfin k top bot hover
  obtain ⟨xs,ht,hlen⟩ := whole_trace_of_steps s ℓ hm
  exact ⟨xs, hlen.symm ▸ hn, m', ht, hd⟩

/-- Exact aligned first-letter packet of the swap pair, in both tracks. -/
def alignedSwap (a b : Fin 3) : MarkedPair :=
  ⟨([a,b],[b,a]), ⟨[],a,[b],rfl⟩, ⟨[],b,[a],rfl⟩⟩

theorem alignedSwap_mem (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (hpos : ∀ a, 0 < ℓ a)
    (a b : Fin 3) : (alignedSwap a b).packet ∈ seedPackets s ℓ ([a,b],[b,a]) := by
  let m := alignedSwap a b
  have hov : m.Overlaps ℓ := by
    change ∃ x : ℝ, physicalLength ℓ [] < x ∧
      x < physicalLength ℓ [] + ℓ a ∧ physicalLength ℓ [] < x ∧
      x < physicalLength ℓ [] + ℓ b
    simp only [physicalLength_nil, zero_add]
    have hmin : 0 < min (ℓ a) (ℓ b) := lt_min (hpos a) (hpos b)
    refine ⟨min (ℓ a) (ℓ b) / 2, ?_⟩
    have ha := min_le_left (ℓ a) (ℓ b)
    have hb := min_le_right (ℓ a) (ℓ b)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact ⟨0, m.top, m.bottom, hov, rfl⟩

/-- The offset-zero first-letter packet of the swap seed is exactly the
singleton-letter initial pair. A path lifts without changing its depth,
so endpoint equality gives the canonical prefix-Parikh witness. -/
theorem alignedSwap_path_witness (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ)
    (a b : Fin 3) {q : Packet} {n : ℕ}
    (hpath : Steps (InteriorStep s ℓ) (alignedSwap a b).packet q n)
    (hdiag : q.Diagonal) : Psc.StrictSystem.WitnessAt s a b n := by
  let m₀ : MarkedPair := ⟨([a],[b]), ⟨[],a,[],rfl⟩, ⟨[],b,[],rfl⟩⟩
  have heq : m₀.packet = (alignedSwap a b).packet := rfl
  obtain ⟨t,ht,htq⟩ := whole_steps_lift s ℓ hpath m₀ heq
  have hwords := whole_steps_words s ℓ ht
  have hd : t.packet.Diagonal := htq.symm ▸ hdiag
  have hletter : t.top.letter = t.bottom.letter := hd.1
  have hres : parikhZ t.top.before - parikhZ t.bottom.before = 0 := hd.2
  have hbal := equiv1_of_parikhZ_eq (sub_eq_zero.mp hres)
  have hw1 := congrArg Prod.fst hwords
  have hw2 := congrArg Prod.snd hwords
  refine ⟨t.top.before,t.top.after,t.bottom.before,t.bottom.after,t.top.letter,
    ?_,?_,hbal⟩
  · exact hw1.symm.trans t.top.split
  · rw [hletter]
    exact hw2.symm.trans t.bottom.split

/-- All pairwise aligned swap estimates imply precisely the canonical
left strong-coincidence statement, without requiring any finite cover. -/
theorem swap_prefix_witness (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hM : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
    (hℓ : ℓ ᵥ* (((inc s).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) = β • ℓ)
    (a b : Fin 3) (he : BestPeresEstimate s ℓ β ([a,b],[b,a])) :
    Psc.StrictSystem.StrongCoincidenceWitness s a b := by
  obtain ⟨q,hq,hd⟩ := seed_packets_diagonal_of_estimate s ℓ β hpos hβ hscale hM hℓ
    ([a,b],[b,a]) he _ (alignedSwap_mem s ℓ hpos a b)
  obtain ⟨n,hn⟩ := steps_of_reach hq
  exact Psc.StrictSystem.strongCoincidenceWitness_iff_exists_witnessAt.mpr
    ⟨n, alignedSwap_path_witness s ℓ a b hn hd⟩

theorem swap_prefix_witness_bounded (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hM : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
    (hℓ : ℓ ᵥ* (((inc s).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) = β • ℓ)
    (a b : Fin 3) (he : BestPeresEstimate s ℓ β ([a,b],[b,a]))
    (hfin : (seedPackets s ℓ ([a,b],[b,a])).Finite) :
    ∃ n < hfin.toFinset.card, Psc.StrictSystem.WitnessAt s a b n := by
  obtain ⟨n,hn,q,hq,hd⟩ := seed_diagonal_bounded_of_estimate s ℓ β
    hpos hβ hscale hM hℓ ([a,b],[b,a]) he hfin (alignedSwap_mem s ℓ hpos a b)
  exact ⟨n,hn,alignedSwap_path_witness s ℓ a b hq hd⟩

/-- Exact conditional C4 strict-system consumer. Every distinct pair's
actual swap estimate produces the existing left strong coincidence
witness. The canonical theorem excludes *all* finite StrictSystems s C.
This addresses that predicate, not arbitrary unreconciled strict
operators, hull realization, or the external estimate itself. -/
theorem no_strictSystem_of_swap_estimates (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hM : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
    (hℓ : ℓ ᵥ* (((inc s).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) = β • ℓ)
    (he : ∀ a b : Fin 3, a ≠ b → BestPeresEstimate s ℓ β ([a,b],[b,a]))
    (C : Finset WordPair) : ¬ Psc.StrictSystem.StrictSystem s C := by
  exact Psc.StrictSystem.no_strictSystem_of_strongCoincidence
    (fun a b hab => swap_prefix_witness s ℓ β hpos hβ hscale hM hℓ a b (he a b hab)) C


end Psc.BestPeresBHBounds
