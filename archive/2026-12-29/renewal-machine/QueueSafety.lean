import Binding
namespace Renewal64
open Psc.RenewalFIFO Psc.RenewalReflection Psc.RenewalProducerRefinement
open Psc.SerializedRenewal Psc.Binomial

theorem width_subst (s : Sigma) (w : List (Fin 3)) :
    (subst s w).length ≤ w.length * width s := by
  induction w with
  | nil => simp [subst]
  | cons a w ih =>
    change (s a ++ subst s w).length ≤ (w.length+1) * width s
    rw [List.length_append,Nat.add_mul,one_mul,add_comm]
    exact Nat.add_le_add ih (width_le _ _)

theorem sum_rows (s : Sigma) (l : Nat) (ws : List Pair)
    (h : ∀ p ∈ ws, p.1.length ≤ l) :
    (ws.map fun p => (normRow s p).length).sum ≤ ws.length*(l*width s+1) := by
  induction ws with
  | nil => simp
  | cons p ws ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    apply Nat.add_le_add (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [normRow,List.length_map,terminalRow]
    split
    · simp
    · exact (Psc.ProducerBudget.slots _ _ _ _).trans (Nat.succ_le_succ
        ((width_subst s p.1).trans (Nat.mul_le_mul_right _ (h p (by simp)))))

/-- This counts *all* queue slots, including duplicate children and repeated
seeds, using the accepted wire caps rather than the abstract word ball. -/
theorem queue_machine (a : Canonical) :
    ∃ k, Counted a.raw.marks.graph.sigma initial k a.out ∧
      k = 3 + appendedSlots a.raw.marks.graph.sigma a.out ∧
      k ≤ 9999999900000003 ∧ (Int64.ofInt k).toInt = (k:Int) := by
  obtain ⟨_,nd,same,hcap⟩ := run_exact _ _ _ _ _ a.done
  obtain ⟨k,_,hk,eq⟩ := exact_dequeue_budget _ _ _ _ _ a.done
  have hl : a.out.revOrder.length ≤ a.raw.caps.states := by
    rw [← List.toFinset_card_of_nodup nd,same]
    exact hcap.1
  have hw : ∀ p ∈ a.out.revOrder, p.1.length ≤ a.raw.caps.length := by
    intro p hp
    apply hcap.2 p
    rw [← same]
    exact List.mem_toFinset.mpr hp
  have h : k ≤ 9999999900000003 := by
    rw [eq,appendedSlots]
    exact (Nat.add_le_add_left ((sum_rows _ _ _ hw).trans (Nat.mul_le_mul_right _ hl)) 3).trans
      (budget a.raw).headroom.1
  exact ⟨k,hk,eq,h,repr64 (by unfold Fits; omega)⟩
end Renewal64
#print axioms Renewal64.width_subst
#print axioms Renewal64.sum_rows
#print axioms Renewal64.queue_machine
