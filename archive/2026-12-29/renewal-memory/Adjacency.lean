import EndToEnd
import ReductionLoop

namespace Renewal64.Containers
open Memory Psc.RenewalFIFO Psc.RenewalProducerRefinement Psc.SerializedRenewal
open Psc.Binomial Psc.Reduction

theorem short_cut (L : Nat) (cs : List State) (short : ∀ p ∈ cs, p.1.length ≤ L) :
    Stream.cut L cs = (cs,false) := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    rw [Stream.cut,ite_eq_left (short a List.mem_cons_self),ih (fun p h => short p (List.mem_cons_of_mem _ h))]

theorem covered (a : Canonical) (p : State) (hp : p ∈ a.out.revOrder.reverse) :
    ∀ c ∈ normRow a.raw.marks.graph.sigma p, c ∈ a.out.revOrder.reverse := by
  intro c hc
  obtain ⟨inv,_,endq⟩ := run_sound _ _ _ _ _ _ (initial_inv _) (by
    simp [Psc.RenewalFIFO.Caps,initial]) a.done
  rw [List.mem_reverse,← List.mem_toFinset,inv.same] at hp ⊢
  exact (inv.childrenCovered p hp c hc).resolve_right (by simp [endq])

def resolveLoaded (μ : Heap) (g t : Header) (store : Store) (L E j : Nat) : Option (List Nat) := do
  let (u,v) ← readPair μ g j
  let r ← Stream.row μ t u v L E
  if r.over then none else resolve store r.children

def RowOK (a : Canonical) (j : Nat) (ids : List Nat) : Prop :=
  ∃ p, a.out.revOrder.reverse[j]? = some p ∧
    ids.map (fun i => a.out.revOrder.reverse[i]?) = (normRow a.raw.marks.graph.sigma p).map some

theorem resolve_ok (a : Canonical) {μ : Heap} {g t : Header}
    (tab : Table μ t a.raw.marks.graph.sigma)
    (ne : Stream.Nonerasing a.raw.marks.graph.sigma) (gr : Graph μ g a.out.revOrder.reverse)
    (store : Store) (idx : Indexed store) (eq : store.data.toList = a.out.revOrder.reverse)
    (j : Nat) (hj : j < a.out.revOrder.reverse.length) :
    ∃ ids, resolveLoaded μ g t store a.raw.caps.length a.raw.caps.expansion j =
      some ids ∧ RowOK a j ids := by
  let p := a.out.revOrder.reverse[j]
  have hp : p ∈ a.out.revOrder.reverse := List.getElem_mem _
  obtain ⟨u,v,hu,top,bot⟩ := pair_read gr hj
  obtain ⟨length,bal⟩ := graph_tracks a p hp
  have size := (equiv1_iff_perm.mp (equiv1_subst a.raw.marks.graph.sigma bal)).length_eq
  have cost := (width_subst a.raw.marks.graph.sigma p.1).trans
    ((Nat.mul_le_mul_right _ length).trans a.raw.resource_bounds.2.2.2.2.2.1)
  have r := Stream.row_eq tab ne top bot a.raw.caps.length a.raw.caps.expansion size cost
  have all := Stream.streamed_eq a.raw.marks.graph.sigma a.raw.caps.length p bal
  rw [short_cut _ _ (fun c h => (graph_tracks a c (covered a p hp c h)).1)] at all
  obtain ⟨ids,he,hi⟩ := resolve_order idx (normRow a.raw.marks.graph.sigma p)
    (by rw [eq]; exact covered a p hp)
  rw [eq] at hi
  refine ⟨ids,?_,p,List.getElem?_eq_getElem hj,hi⟩
  have parts := Prod.mk.inj all
  simp only [resolveLoaded,hu,Option.bind_eq_bind,Option.bind_some,r]
  change (if (Stream.children _ _ p).over then none else
    resolve store (Stream.children _ _ p).children) = _
  rw [parts.1,parts.2]
  exact he

def adjacency (μ : Heap) (g t : Header) (store : Store) (L E : Nat) :=
  (List.range g.size).mapM (resolveLoaded μ g t store L E)

theorem map_all {f : Nat → Option (List Nat)} {P : Nat → List Nat → Prop} (js : List Nat)
    (h : ∀ j ∈ js, ∃ ids, f j = some ids ∧ P j ids) :
    ∃ rows, js.mapM f = some rows ∧ List.Forall₂ P js rows := by
  induction js with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons j js ih =>
    obtain ⟨row,eq,hr⟩ := h j List.mem_cons_self
    obtain ⟨rows,rest,hs⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    exact ⟨row::rows,by simp [List.mapM_cons,eq,rest],.cons hr hs⟩

theorem all_rows (a : Canonical) (ne : Stream.Nonerasing a.raw.marks.graph.sigma) :
    ∃ p q, realize a = some (p,q) ∧ Indexed p ∧
      ∃ rows, adjacency (packed a.raw.marks.graph.sigma p.data.toList)
        (graphHeader p.data.toList.length) tableHeader p a.raw.caps.length a.raw.caps.expansion =
          some rows ∧ List.Forall₂ (RowOK a) (List.range p.data.toList.length) rows := by
  obtain ⟨p,q,ok,idx,eq⟩ := generated a
  refine ⟨p,q,ok,idx,?_⟩
  rw [eq]
  apply map_all
  intro j hj
  exact resolve_ok a (packed_table _ _ (packed_fits a)) ne (packed_graph _ _ (packed_fits a))
    p idx eq j (List.mem_range.mp hj)

end Renewal64.Containers
#print axioms Renewal64.Containers.short_cut
#print axioms Renewal64.Containers.covered
#print axioms Renewal64.Containers.resolve_ok
#print axioms Renewal64.Containers.map_all
#print axioms Renewal64.Containers.all_rows
