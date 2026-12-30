import RawDecoder
import FIFOCompleteness

namespace Psc.SerializedRenewal
open Psc.RenewalFIFO Psc.IndexedRenewal

/-- No metadata from the wire is used to populate this array. Roots are
enqueued in literal order, and child slots are visited including duplicates. -/
structure Stamp (n : Nat) where
  parent : Option (Fin n × Nat)
  seed : Fin n
  depth : Nat
  deriving DecidableEq, Repr

def rebuild {n : Nat} (rs : List (Fin n)) (edges : Fin n → List (Fin n)) :
    Array (Option (Stamp n)) := Id.run do
  let mut tags : Array (Option (Stamp n)) := Array.replicate n none
  let mut todo : Array (Fin n × Stamp n) := #[]
  for i in rs do
    let r : Stamp n := ⟨none,i,0⟩
    tags := tags.set! i.val (some r)
    todo := todo.push (i,r)
  for cursor in [:n] do
    let some (v,t) := todo[cursor]? | break
    for w in edges v, j in [: (edges v).length] do
      if tags[w.val]?.join |>.isNone then
        let r : Stamp n := ⟨some (v,j),t.seed,t.depth+1⟩
        tags := tags.set! w.val (some r)
        todo := todo.push (w,r)
  return tags

def stamps {n : Nat} (t : Fin n → Row n) (i : Fin n) : Stamp n :=
  ⟨(t i).parent,(t i).seed,(t i).depth⟩

def First {n : Nat} (rs : List (Fin n)) (t : Fin n → Row n) : Prop :=
  let tags := rebuild rs (fun i => (t i).children)
  ∀ i, tags[i.val]? = some (some (stamps t i))

instance {n : Nat} (rs : List (Fin n)) (t : Fin n → Row n) : Decidable (First rs t) := by
  unfold First
  infer_instance

theorem provenance_unique {n : Nat} {rs : List (Fin n)} {t u : Fin n → Row n}
    (ht : First rs t) (hu : First rs u) (h : ∀ i, (t i).children = (u i).children) :
    stamps t = stamps u := by
  funext i
  have a := ht i
  rw [show (fun j => (t j).children) = (fun j => (u j).children) from funext h] at a
  exact Option.some.inj (Option.some.inj (a.symm.trans (hu i)))

def orderRun (a : AcceptedFull) :=
  run a.marks.graph.sigma a.caps.states a.caps.length (3+a.summary.edges) initial

structure Canonical where
  raw : AcceptedFull
  out : Work
  done : orderRun raw = some out
  order : normals (observed raw.marks raw.extra) = out.revOrder.reverse
  provenance : First raw.marks.graph.roots raw.marks.graph.table

def enforce (a : AcceptedFull) : Except String Canonical := do
  match h : orderRun a with
  | none => throw "normalized FIFO refused"
  | some w =>
    if ho : normals (observed a.marks a.extra) = w.revOrder.reverse then
      if hp : First a.marks.graph.roots a.marks.graph.table then
        return ⟨a,w,h,ho,hp⟩
      else throw "noncanonical discovery ancestry"
    else throw "noncanonical normalized order"

def decodeCanonical (input source literal : String) : Except String Canonical :=
  (decodeRaw input source literal).bind enforce

theorem Canonical.layout (a : Canonical) :
    observed a.raw.marks a.raw.extra = liftLayout 0 a.out.revOrder.reverse := by
  rw [← a.order]
  exact a.raw.normalized_layout.1

theorem Canonical.trace (a : Canonical) :
    EnqueueTrace a.raw.marks.graph.sigma initial.seen initial.revOrder
      (stableUnseen initial.seen initial.queue) a.out.revOrder :=
  successful_enqueue_trace _ _ _ _ _ a.done

theorem Canonical.ordered (a : Canonical) :
    Psc.RenewalReflection.carrier (entries a.raw.marks.graph.table) =
      Psc.Descendants.bpaStatesNC a.raw.marks.graph.sigma := a.raw.carrier_exact

/-- Repeated target within row 0 and a same-depth alternative from row 1.
Slot 0 of parent 0 wins both ties. -/
theorem first_ties :
    (rebuild ([0,1] : List (Fin 3)) (fun i => if i = 0 then [2,2] else [2]))[2]? =
      some (some ⟨some (0,0),0,1⟩) := by decide +kernel
end Psc.SerializedRenewal
