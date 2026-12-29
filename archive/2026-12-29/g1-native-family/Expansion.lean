import ProducerBudget
import QueueMarker
import NativeCover

namespace Psc.ProducerBudget
open Psc.Binomial Psc.Descendants Psc.RenewalReflection Psc.RenewalProducerRefinement
open Psc.RenewalFIFO Psc.QueueMarker
open Psc.RenewalPacketBound (imageBound)

def expansion (s : Sigma) (S L : ℕ) :=
  max (L * imageBound s) (S * (2 * (L * imageBound s)))

theorem cost (s : Sigma) (L : ℕ) (ps : List Pair)
    (fit : ∀ p ∈ ps, p.1.length ≤ L) :
    (ps.map (normalizedWork s)).sum ≤ ps.length * (2 * (L * imageBound s)) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    apply Nat.add_le_add (ih (fun q h => fit q (List.mem_cons_of_mem _ h)))
    unfold normalizedWork
    split
    · exact Nat.zero_le _
    · exact Nat.mul_le_mul_left 2 ((subst_len s p.1).trans
        (Nat.mul_le_mul_right _ (fit p (List.mem_cons_self ..))))

theorem expanded (s : Sigma) (S L f : ℕ) (out : Work)
    (hr : run s S L f initial = some out) :
    L * imageBound s ≤ expansion s S L ∧
      ((out.revOrder.reverse.flatMap liftPair).map (work s)).sum ≤ expansion s S L := by
  obtain ⟨he,hnd,hsame,hc⟩ := run_exact _ _ _ _ _ hr
  have mem : ∀ p ∈ out.revOrder.reverse, p ∈ out.seen := by
    intro p hp
    rw [← hsame, List.mem_toFinset]
    exact List.mem_reverse.mp hp
  have bal : ∀ p ∈ out.revOrder.reverse, Equiv1 p.1 p.2 := by
    intro p hp
    have hm : p ∈ normalizedCarrier s := he ▸ (show p ∈ (↑out.seen : Set Pair) from mem _ hp)
    exact bpaStates_equiv1 s p (bpaStatesNC_subset_bpaStates s (normalized_native s p hm))
  have hlen : out.revOrder.reverse.length ≤ S := by
    rw [List.length_reverse, ← List.toFinset_card_of_nodup hnd, hsame]
    exact hc.1
  rw [work_lift_exact _ _ bal]
  exact ⟨le_max_left _ _, (cost _ L _ (fun p hp => hc.2 p (mem p hp))).trans
    ((Nat.mul_le_mul_right _ hlen).trans (le_max_right _ _))⟩

/-- Simultaneous sufficiency, including duplicate dequeue slots and both
orientations of all nonterminal expansions. No carrier input is required. -/
theorem producer (k : ℕ) (hk : 1 ≤ k) :
    let s := G1Family.sigma k
    let L := G1Family.envelope k
    let S := stateCap L
    let f := fuel s L
    ∃ out, run s S L f initial = some out ∧
      stream s S L f ∅ [] (pack L roots) = answer .complete out.seen out.revOrder ∧
      out.revOrder.Nodup ∧ out.revOrder.toFinset = out.seen ∧
      (∀ p : Pair, p ∈ bpaStatesNC s ↔ p ∈ out.seen ∨ p.swap ∈ out.seen) ∧
      3 + appendedSlots s out ≤ f ∧
      L * imageBound s ≤ expansion s S L ∧
      ((out.revOrder.reverse.flatMap liftPair).map (work s)).sum ≤ expansion s S L := by
  obtain ⟨out,hr,hn,hs,hp,_,hf⟩ := complete _ _ (G1Family.tracks hk)
  exact ⟨out,hr,stream_complete _ _ _ _ _ hr,hn,hs,hp,hf,expanded _ _ _ _ _ hr⟩
end Psc.ProducerBudget
