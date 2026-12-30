import ObservedBase

namespace Psc.SerializedRenewal
open Psc.RenewalFIFO Psc.IndexedRenewal Psc.RenewalProducerRefinement
open Psc.RenewalReflection

def quickVisit (s : Sigma) (w : Work) (p : Pair) (tail : List Pair) : Work :=
  ⟨insert p w.seen,p::w.revOrder,tail ++ (fastRow s p).map normalize⟩

theorem quickVisit_eq (s : Sigma) (w : Work) (p : Pair) (tail : List Pair) :
    quickVisit s w p tail = visit s w p tail := by
  simp only [quickVisit, fastRow_eq, visit, normRow]

def quickRun (s : Sigma) (S L : Nat) : Nat → Work → Option Work
  | 0,w => if w.queue.isEmpty then some w else none
  | f+1,w =>
    match w.queue with
    | [] => some w
    | p::tail =>
      if p ∈ w.seen then quickRun s S L f (skip w tail)
      else if w.seen.card < S ∧ p.1.length ≤ L then
        quickRun s S L f (quickVisit s w p tail)
      else none

theorem quickRun_eq (s : Sigma) (S L f : Nat) (w : Work) :
    quickRun s S L f w = run s S L f w := by
  induction f generalizing w with
  | zero => rfl
  | succ f ih =>
    rw [quickRun,run]
    cases w.queue <;> simp only [ih,quickVisit_eq]

def fastEnforce (a : AcceptedFull) : Except String Canonical := do
  match h : quickRun a.marks.graph.sigma a.caps.states a.caps.length (3+a.summary.edges) initial with
  | none => throw "normalized FIFO refused"
  | some w =>
    if ho : normals (observed a.marks a.extra) = w.revOrder.reverse then
      if hp : First a.marks.graph.roots a.marks.graph.table then
        return ⟨a,w,(quickRun_eq _ _ _ _ _).symm.trans h,ho,hp⟩
      else throw "noncanonical discovery ancestry"
    else throw "noncanonical normalized order"

end Psc.SerializedRenewal

#print axioms Psc.SerializedRenewal.quickVisit_eq
#print axioms Psc.SerializedRenewal.quickRun_eq
#print axioms Psc.SerializedRenewal.fastEnforce
