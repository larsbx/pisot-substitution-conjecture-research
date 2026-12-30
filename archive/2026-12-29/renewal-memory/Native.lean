import Containers

namespace Renewal64.Memory
open Psc.RenewalFIFO Psc.RenewalProducerRefinement Psc.SerializedRenewal
open Psc.Binomial Psc.Descendants Renewal64.Containers Renewal64.Elf

theorem track_length (s : Sigma) (w : Word) : (lengths s w).sum = (subst s w).length := by
  induction w with
  | nil => simp [lengths,subst]
  | cons a w ih =>
    change (s a).length + (lengths s w).sum = (s a ++ subst s w).length
    rw [List.length_append,ih]

theorem rows_cost (s : Sigma) (ps : List State) :
    cost (rowsOf s ps) = (ps.map (normalizedWork s)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [rowsOf,List.map_cons,List.sum_cons,normalizedWork]
    split
    · simpa using ih
    · rw [cost_cons,track_length,ih]

theorem layout_states (ps : List State) (k : Nat) :
    (liftLayout k ps).map Slot.value = ps.flatMap liftPair := by
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih =>
    rw [liftLayout,List.map_cons,List.map_append,List.flatMap_cons,liftPair,ih]
    split <;> rfl

theorem graph_tracks (a : Canonical) (p : State) (hp : p ∈ a.out.revOrder.reverse) :
    p.1.length ≤ a.raw.caps.length ∧ Equiv1 p.1 p.2 := by
  obtain ⟨seen,_,same,cap⟩ := run_exact _ _ _ _ _ a.done
  rw [List.mem_reverse,← List.mem_toFinset,same] at hp
  refine ⟨cap.2 p hp,?_⟩
  have mem : p ∈ normalizedCarrier a.raw.marks.graph.sigma := by rw [← seen]; exact hp
  exact bpaStates_equiv1 _ _ (bpaStatesNC_subset_bpaStates _ (normalized_native _ _ mem))

theorem graph_cost (a : Canonical) :
    cost (rowsOf a.raw.marks.graph.sigma a.out.revOrder.reverse) = a.raw.summary.expansion := by
  rw [rows_cost,← work_lift_exact _ _ (fun p h => (graph_tracks a p h).2)]
  rw [← layout_states _ 0,← a.layout,a.raw.summary_exact.1]
  change (((Psc.SerializedRenewal.observed a.raw.marks a.raw.extra).map Slot.value).map
    (work a.raw.marks.graph.sigma)).sum = expansionUnits a.raw.marks
  rw [Psc.SerializedRenewal.observed,List.map_map,List.map_map]
  rfl

theorem accepted_total {rs : Rows} {v : Verdict} {e : Nat}
    (valid : validOutcome 0 e 0 rs v) (fits : cost rs ≤ e) :
    v = .accepted (cost rs) := by
  cases v with
  | fault => contradiction
  | accepted total =>
    have eq := valid.2
    simp only [Nat.zero_add] at eq
    rw [eq]
  | stopped j x =>
    obtain ⟨pre,r,post,rfl,_,_,big,_⟩ := valid
    unfold cost at fits big
    simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at fits
    omega

theorem canonical_execution (a : Canonical) (i : Build) {μ : Heap} {g t : Header}
    (tab : Table μ t a.raw.marks.graph.sigma)
    (gr : Graph μ g a.out.revOrder.reverse) :
    execute μ g t i (Int64.ofInt a.raw.caps.expansion) = .accepted a.raw.summary.expansion := by
  have valid := full_budget tab gr i (budget a.raw)
    (fun p hp => (graph_tracks a p hp).1) (width_le _)
  have fit := a.raw.resource_bounds.2.2.2.2.2.2
  have eq : a.raw.summary.expansion = expansionUnits a.raw.marks := by
    rw [a.raw.summary_exact.1]; rfl
  rw [← eq,← graph_cost a] at fit
  exact (accepted_total valid fit).trans (by rw [graph_cost])

theorem complete_loop (a : Canonical) :
    ∃ p q, realize a = some (p,q) ∧ Indexed p ∧
      p.data.toList = normals (Psc.SerializedRenewal.observed a.raw.marks a.raw.extra) ∧
      (∀ x ∈ p.data.toList, ∃ ids,
        resolve p (normRow a.raw.marks.graph.sigma x) = some ids ∧
        ids.map (fun j => p.data.toList[j]?) = (normRow a.raw.marks.graph.sigma x).map some) ∧
      ∀ μ g t, Table μ t a.raw.marks.graph.sigma → Graph μ g p.data.toList →
        ∀ i, execute μ g t i (Int64.ofInt a.raw.caps.expansion) =
          .accepted a.raw.summary.expansion := by
  obtain ⟨p,q,ok,idx,eq⟩ := generated a
  refine ⟨p,q,ok,idx,eq.trans a.order.symm,?_,?_⟩
  · intro x hx
    apply resolve_order idx
    intro c hc
    obtain ⟨inv,_,endq⟩ := run_sound _ _ _ _ _ _ (initial_inv _) (by
      simp [Psc.RenewalFIFO.Caps,initial]) a.done
    rw [eq,List.mem_reverse,← List.mem_toFinset,inv.same] at hx ⊢
    exact (inv.childrenCovered x hx c hc).resolve_right (by simp [endq])
  · intro μ g t tab gr i
    rw [eq] at gr
    exact canonical_execution a i tab gr

end Renewal64.Memory
#print axioms Renewal64.Memory.track_length
#print axioms Renewal64.Memory.rows_cost
#print axioms Renewal64.Memory.layout_states
#print axioms Renewal64.Memory.graph_tracks
#print axioms Renewal64.Memory.graph_cost
#print axioms Renewal64.Memory.accepted_total
#print axioms Renewal64.Memory.canonical_execution
#print axioms Renewal64.Memory.complete_loop
