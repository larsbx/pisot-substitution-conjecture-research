import PacketLengthBound
import FIFOCompleteness

namespace Psc.ProducerBudget
open Psc.Binomial Psc.Reduction Psc.Descendants Psc.RenewalReflection
open Psc.RenewalEnumeration Psc.RenewalProducerRefinement Psc.RenewalFIFO
open Psc.RenewalPacketBound (imageBound image_len_le)

theorem subst_len (s : Sigma) (w : List (Fin 3)) :
    (subst s w).length ≤ w.length * imageBound s := by
  induction w with
  | nil => simp [subst]
  | cons a w ih =>
    change (s a ++ subst s w).length ≤ (w.length+1) * imageBound s
    rw [List.length_append,Nat.add_mul,one_mul,add_comm]
    exact Nat.add_le_add ih (image_len_le _ _)

theorem slots (pu pv u v : List (Fin 3)) :
    (redAux pu pv u v).length ≤ u.length + 1 := by
  induction u generalizing pu pv v with
  | nil => rw [redAux_of_nil _ _ (.inl rfl)]; split <;> simp
  | cons a u ih =>
    cases v with
    | nil => rw [redAux_of_nil _ _ (.inr rfl)]; split <;> simp
    | cons b v =>
      rw [redAux_cons_cons]
      split
      · exact Nat.succ_le_succ (ih _ _ _)
      · exact Nat.le.step (ih _ _ _)

theorem row_bound (s : Sigma) (p : Pair) (L : ℕ) (hp : p.1.length ≤ L) :
    (normRow s p).length ≤ L * imageBound s + 1 := by
  rw [normRow,List.length_map,terminalRow]
  split
  · simp
  · exact (slots _ _ _ _).trans (Nat.succ_le_succ
      ((subst_len s p.1).trans (Nat.mul_le_mul_right _ hp)))

def stateCap (L : ℕ) := wordCount L * wordCount L
def fuel (s : Sigma) (L : ℕ) := 3 + stateCap L * (L * imageBound s + 1)

theorem complete (s : Sigma) (L : ℕ)
    (bound : ∀ p ∈ bpaStatesNC s, p.1.length ≤ L ∧ p.2.length ≤ L) :
    ∃ out, run s (stateCap L) L (fuel s L) initial = some out ∧
      out.revOrder.Nodup ∧ out.revOrder.toFinset = out.seen ∧
      (∀ p : Pair, p ∈ bpaStatesNC s ↔ p ∈ out.seen ∨ p.swap ∈ out.seen) ∧
      EnqueueTrace s initial.seen initial.revOrder
        (stableUnseen initial.seen initial.queue) out.revOrder ∧
      3 + appendedSlots s out ≤ fuel s L := by
  have hd : normalizedCarrier s ⊆ (↑(pairBall L) : Set Pair) :=
    fun p hp => pairBall_contains s L bound (normalized_native s p hp)
  have hL : ∀ p ∈ pairBall L, p.1.length ≤ L :=
    fun p hp => (mem_wordBall L _).mp (Finset.mem_product.mp hp).1
  have hS : (pairBall L).card ≤ stateCap L := card_pairBall_le L
  obtain ⟨out,hr⟩ := run_complete s (pairBall L) (stateCap L) L (L * imageBound s + 1)
    (fuel s L) initial hd hS hL (fun p hp => row_bound s p L (hL p hp)) (initial_inv s)
    (by simpa [initial,roots,fuel] using Nat.mul_le_mul_right (L * imageBound s + 1) hS)
  obtain ⟨hseen,hnd,hsame,_⟩ := run_exact _ _ _ _ _ hr
  obtain ⟨n,hn,_,he⟩ := exact_dequeue_budget _ _ _ _ _ hr
  refine ⟨out,hr,hnd,hsame,?_,successful_enqueue_trace _ _ _ _ _ hr,he ▸ hn⟩
  intro p
  rw [ordered_lift_exact,← hseen]
  rfl
end Psc.ProducerBudget
