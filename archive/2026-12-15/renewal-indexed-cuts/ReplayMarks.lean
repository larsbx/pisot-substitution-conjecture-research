import IndexedCuts
import IndexedDecoder

namespace Psc.IndexedCuts
open Lean Psc.RenewalCutReflection Psc.Binomial

private def natPair (l : List Nat) : Except String (Nat × Nat) :=
  match l with
  | [a,b] => .ok (a,b)
  | _ => .error "expected two indices"

private def letter (n : Nat) : Except String (Fin 3) :=
  if h : n < 3 then .ok ⟨n,h⟩ else .error "invalid digit"

private def decodeCut (j : Json) : Except String Cut := do
  let k ← j.getObjValAs? Nat "position"
  let (ti,bi) ← natPair (← j.getObjValAs? (List Nat) "source_indices")
  let (a,td) ← natPair (← j.getObjValAs? (List Nat) "top_digits")
  let (b,bd) ← natPair (← j.getObjValAs? (List Nat) "bottom_digits")
  let ta ← letter a
  let ba ← letter b
  let delta ← j.getObjValAs? Int "source_index_delta"
  let z ← j.getObjValAs? (List Int) "source_defect"
  let mz ← j.getObjValAs? (List Int) "scaled_defect"
  let correction ← j.getObjValAs? (List Int) "correction"
  return ⟨k,⟨ti,ta,td⟩,⟨bi,ba,bd⟩,delta,z,mz,correction⟩

private def decodeRow (j : Json) : Except String MarkedRow := do
  let spans ← (← j.getObjValAs? (List (List Nat)) "spans").mapM natPair
  let cuts ← (← j.getObjValAs? (List Json) "cuts").mapM decodeCut
  return ⟨spans,cuts⟩

structure AcceptedMarks where
  graph : _root_.Accepted
  metadata : Fin graph.n → MarkedRow
  checked : ∀ i, rowCheck graph.sigma (graph.table i).value (metadata i)

def decodeMarks (input source literal : String) : Except String AcceptedMarks := do
  let a ← _root_.decode input source literal
  let j ← Json.parse input
  let raw ← j.getObjValAs? (Array Json) "marked"
  if raw.size != a.n then throw "marked row count mismatch"
  let rs ← raw.toList.mapM decodeRow
  let rows := rs.toArray
  let mt : Fin a.n → MarkedRow := fun i => rows[i.val]?.getD ⟨[],[]⟩
  if h : ∀ i, rowCheck a.sigma (a.table i).value (mt i) then
    return ⟨a,mt,h⟩
  else throw "marked native prefix/address refusal"

theorem AcceptedMarks.reachable_complete (a : AcceptedMarks) (p : Pair)
    (hp : p ∈ Psc.Descendants.bpaStatesNC a.graph.sigma) :
    ∃ i, (a.graph.table i).value = p ∧ ∀ k : Nat,
      (∃ c ∈ (a.metadata i).cuts, c.position = k ∧ c.Valid a.graph.sigma p) ↔
      p.1 ≠ p.2 ∧ 0 < k ∧ k < (subst a.graph.sigma p.1).length ∧
        Equiv1 ((subst a.graph.sigma p.1).take k) ((subst a.graph.sigma p.2).take k) := by
  rw [← a.graph.exact] at hp
  obtain ⟨e,he,hev⟩ := (Psc.RenewalReflection.member_carrier _ _).mp hp
  obtain ⟨i,rfl⟩ := (Psc.IndexedRenewal.mem_entries _ _).mp he
  change (a.graph.table i).value = p at hev
  refine ⟨i,hev,?_⟩
  intro k
  rw [← hev]
  exact row_complete _ _ _ (a.checked i) k

end Psc.IndexedCuts

#print axioms Psc.IndexedCuts.AcceptedMarks.reachable_complete

def main (args : List String) : IO UInt32 := do
  let [file,source,literal,mode] := args | throw (IO.userError "file source sigma accept/refuse")
  let data ← IO.FS.readFile file
  match Psc.IndexedCuts.decodeMarks data source literal with
  | .error e =>
    if mode != "refuse" then throw (IO.userError e)
    IO.println s!"REFUSE {file}: {e}"
  | .ok a =>
    if mode != "accept" then throw (IO.userError "corrupt marked projection accepted")
    let rows := (List.finRange a.graph.n).map a.metadata
    let count := (rows.map fun r => r.cuts.length).sum
    let spans := (rows.map fun r => r.spans.length).sum
    IO.println s!"ACCEPT MARKED {literal} states={a.graph.n} spans={spans} cuts={count}"
  return 0
