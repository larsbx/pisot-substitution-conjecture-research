import Packed
import Native

namespace Renewal64.Memory
open Psc.SerializedRenewal Psc.Reduction Containers Elf

theorem flat_bound (ws : List Word) (h : ∀ w ∈ ws, w.length ≤ 99999999) :
    ws.flatten.length ≤ ws.length * 99999999 := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have le := h w List.mem_cons_self
    have rest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.flatten_cons,List.length_append,List.length_cons]
    omega

theorem packed_fits (a : Canonical) :
    LayoutFits (fields a.raw.marks.graph.sigma a.out.revOrder.reverse) := by
  have hs : a.out.revOrder.reverse.length ≤ 99999999 := by
    rw [← a.order]
    exact a.raw.resource_bounds.2.2.2.1.trans (budget a.raw).states.2
  have hw (i : Fin 3) : (a.raw.marks.graph.sigma i).length ≤ 99999999 :=
    (width_le _ i).trans ((budget a.raw).image.trans (budget a.raw).expansion.2)
  have short : ∀ w ∈ fields a.raw.marks.graph.sigma a.out.revOrder.reverse, w.length ≤ 99999999 := by
    intro w h
    simp only [fields,tracks,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      List.mem_flatMap] at h
    rcases h with (rfl|rfl|rfl)|⟨p,hp,rfl|rfl⟩
    · exact hw _
    · exact hw _
    · exact hw _
    · exact (graph_tracks a p hp).1.trans (budget a.raw).length.2
    · obtain ⟨le,bal⟩ := graph_tracks a p hp
      rw [← (equiv1_iff_perm.mp bal).length_eq]
      exact le.trans (budget a.raw).length.2
  have total := flat_bound _ short
  unfold LayoutFits
  have h : (fields a.raw.marks.graph.sigma a.out.revOrder.reverse).length =
      3 + 2*a.out.revOrder.reverse.length := by
    rw [fields,List.length_append,track_count]
    rfl
  omega

theorem packed_execution (a : Canonical) :
    ∃ p q, realize a = some (p,q) ∧ Indexed p ∧
      p.data.toList = normals (Psc.SerializedRenewal.observed a.raw.marks a.raw.extra) ∧
      ∀ i, execute (packed a.raw.marks.graph.sigma p.data.toList)
        (graphHeader p.data.toList.length) tableHeader i (Int64.ofInt a.raw.caps.expansion) =
        .accepted a.raw.summary.expansion := by
  obtain ⟨p,q,ok,idx,eq⟩ := generated a
  refine ⟨p,q,ok,idx,eq.trans a.order.symm,?_⟩
  rw [eq]
  intro i
  exact canonical_execution a i (packed_table _ _ (packed_fits a)) (packed_graph _ _ (packed_fits a))

end Renewal64.Memory
#print axioms Renewal64.Memory.flat_bound
#print axioms Renewal64.Memory.packed_fits
#print axioms Renewal64.Memory.packed_execution
