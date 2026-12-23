import MarkedDecoder

/-! Remaining typed serialized fields, on the same accepted indexed graph
and marked rows. No new enumeration or geometric semantics. -/
namespace Psc.SerializedRenewal
open Psc.IndexedCuts Psc.RenewalCutReflection Psc.OccurrenceTransport Psc.Binomial

def cachedPath (p : Pair) : List Int :=
  let t := table idSub p.1
  let b := table idSub p.2
  (List.range (p.1.length+1)).flatMap fun k => coords (cachedResidual t b k k)

theorem cachedPath_eq (p : Pair) (h : p.1.length = p.2.length) :
    cachedPath p = prefixDefects p := by
  unfold cachedPath prefixDefects
  apply List.flatMap_congr
  intro k hk
  have hu : k ≤ p.1.length := by
    have hh := List.mem_range.mp hk
    omega
  have hv : k ≤ p.2.length := by rw [← h]; exact hu
  rw [cachedResidual_eq idSub p k k hu hv]

structure Extra where
  normalizedId : Nat
  orientation : Int
  labels : List Nat
  path : List Int

structure Slot where
  value : Pair
  normalizedId : Nat
  orientation : Int
  deriving DecidableEq

def slot (a : AcceptedMarks) (e : Fin a.graph.n → Extra) (i : Fin a.graph.n) : Slot :=
  ⟨(a.graph.table i).value,(e i).normalizedId,(e i).orientation⟩

def observed (a : AcceptedMarks) (e : Fin a.graph.n → Extra) : List Slot :=
  (List.finRange a.graph.n).map (slot a e)

def normals (ss : List Slot) : List Pair :=
  (ss.filter fun x => x.orientation == 1).map Slot.value

def liftLayout : Nat → List Pair → List Slot
  | _, [] => []
  | n, p::ps =>
    ⟨p,n,1⟩ :: ((if p.1 = p.2 then [] else [⟨(p.2,p.1),n,-1⟩]) ++ liftLayout (n+1) ps)

def LayoutOK (ss : List Slot) : Prop :=
  ss = liftLayout 0 (normals ss) ∧
  ∀ p ∈ normals ss, ¬ _root_.render p.2 < _root_.render p.1

instance (ss : List Slot) : Decidable (LayoutOK ss) := by
  unfold LayoutOK
  infer_instance

structure Caps where
  states : Nat
  length : Nat
  expansion : Nat
  deriving Repr

structure Totals where
  states : Nat
  edges : Nat
  cuts : Nat
  length : Nat
  depth : Nat
  hit : Int
  nonproductive : Nat
  expansion : Nat
  deriving DecidableEq, Repr

def lengths (a : AcceptedMarks) : Array Nat :=
  ((List.finRange a.graph.n).map fun i => (a.graph.table i).value.1.length).toArray

def expansionUnits (a : AcceptedMarks) : Nat :=
  ((List.finRange a.graph.n).map fun i =>
    let p := (a.graph.table i).value
    if p.1 = p.2 then 0 else (subst a.graph.sigma p.1).length).sum

def totals (a : AcceptedMarks) : Totals :=
  let ids := List.finRange a.graph.n
  ⟨a.graph.n,
   (ids.map fun i => (a.graph.table i).children.length).sum,
   (ids.map fun i => (a.metadata i).cuts.length).sum,
   (lengths a).toList.foldl max 0,
   (ids.map fun i => (a.graph.table i).depth).foldl max 0,
   (ids.map fun i => ((a.graph.table i).hit.map fun k => (k : Int)).getD (-1)).foldl max (-1),
   (ids.filter fun i => (a.graph.table i).hit.isNone).length,
   expansionUnits a⟩

def positiveCap (n : Nat) : Prop := 0 < n ∧ n ≤ 99999999
instance (n : Nat) : Decidable (positiveCap n) := by unfold positiveCap; infer_instance

def CapsOK (a : AcceptedMarks) (ss : List Slot) (c : Caps) : Prop :=
  positiveCap c.states ∧ positiveCap c.length ∧ positiveCap c.expansion ∧
  (normals ss).length ≤ c.states ∧
  (∀ i : Fin a.graph.n, (a.graph.table i).value.1.length ≤ c.length ∧
    (a.graph.table i).value.2.length ≤ c.length) ∧
  c.length * ((List.finRange 3).map fun i => (a.graph.sigma i).length).foldl max 0 ≤ c.expansion ∧
  expansionUnits a ≤ c.expansion

instance (a : AcceptedMarks) (ss : List Slot) (c : Caps) : Decidable (CapsOK a ss c) := by
  unfold CapsOK
  infer_instance

def FirstLongest (a : AcceptedMarks) (k : Nat) : Prop :=
  let ls := lengths a
  let m := ls.toList.foldl max 0
  k < a.graph.n ∧ ls[k]?.getD 0 = m ∧
    ∀ j ∈ List.range k, ls[j]?.getD 0 < m

instance (a : AcceptedMarks) (k : Nat) : Decidable (FirstLongest a k) := by
  unfold FirstLongest
  infer_instance

def ExtrasOK (a : AcceptedMarks) (e : Fin a.graph.n → Extra) (c : Caps)
    (summary : Totals) (longest : Nat) : Prop :=
  (∀ i, let p := (a.graph.table i).value
    p.1.length = p.2.length ∧ (e i).labels = labels p ∧ (e i).path = cachedPath p) ∧
  LayoutOK (observed a e) ∧ CapsOK a (observed a e) c ∧
  summary = totals a ∧ FirstLongest a longest

instance (a : AcceptedMarks) (e : Fin a.graph.n → Extra) (c : Caps)
    (summary : Totals) (longest : Nat) : Decidable (ExtrasOK a e c summary longest) := by
  unfold ExtrasOK
  infer_instance

structure AcceptedFull where
  marks : AcceptedMarks
  extra : Fin marks.graph.n → Extra
  caps : Caps
  summary : Totals
  longest : Nat
  checked : ExtrasOK marks extra caps summary longest

theorem AcceptedFull.native_paths (a : AcceptedFull) (i : Fin a.marks.graph.n) :
    (a.extra i).labels = labels (a.marks.graph.table i).value ∧
    (a.extra i).path = prefixDefects (a.marks.graph.table i).value := by
  obtain ⟨hlen,hl,hp⟩ := a.checked.1 i
  exact ⟨hl,hp.trans (cachedPath_eq _ hlen)⟩

theorem AcceptedFull.normalized_layout (a : AcceptedFull) :
    LayoutOK (observed a.marks a.extra) := a.checked.2.1

theorem AcceptedFull.resource_bounds (a : AcceptedFull) :
    CapsOK a.marks (observed a.marks a.extra) a.caps := a.checked.2.2.1

theorem AcceptedFull.summary_exact (a : AcceptedFull) :
    a.summary = totals a.marks ∧ FirstLongest a.marks a.longest := a.checked.2.2.2

theorem AcceptedFull.carrier_exact (a : AcceptedFull) :
    Psc.RenewalReflection.carrier (Psc.IndexedRenewal.entries a.marks.graph.table) =
      Psc.Descendants.bpaStatesNC a.marks.graph.sigma := a.marks.graph.exact

end Psc.SerializedRenewal

#print axioms Psc.SerializedRenewal.cachedPath_eq
#print axioms Psc.SerializedRenewal.AcceptedFull.native_paths
#print axioms Psc.SerializedRenewal.AcceptedFull.normalized_layout
#print axioms Psc.SerializedRenewal.AcceptedFull.resource_bounds
#print axioms Psc.SerializedRenewal.AcceptedFull.summary_exact
#print axioms Psc.SerializedRenewal.AcceptedFull.carrier_exact
