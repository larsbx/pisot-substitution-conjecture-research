import MarkedCutReflection
import Lean.Data.Json

/-! Direct native reflection of #718's marked cut metadata projection.
The ordered carrier/rank consumer is #721. The strict complete stream oracle
still validates normalized IDs, summary/cap/source-execution provenance and
JSON key uniqueness. This file deliberately makes no claims about those fields. -/
namespace Psc.RenewalCutReflection
open Lean

private def require (p : Bool) (msg : String) : Except String Unit :=
  if p then .ok () else .error msg

private def letter (n : Nat) : Except String (Fin 3) :=
  if h : n < 3 then .ok ⟨n,h⟩ else .error "invalid alphabet letter"

private def word (xs : List Nat) : Except String (List (Fin 3)) := xs.mapM letter

private def parseImage (x : String) : Except String (List (Fin 3)) := do
  let ds ← x.toList.mapM fun c =>
    match c with
    | '0' => .ok (0 : Fin 3)
    | '1' => .ok 1
    | '2' => .ok 2
    | _ => .error "bad literal substitution digit"
  require (!ds.isEmpty) "erasing substitution"
  return ds

private def parseSigma (x : String) : Except String (List (List (Fin 3))) := do
  let w ← (x.splitOn "/").mapM parseImage
  require (w.length == 3) "expected three images"
  return w

private def toSigma (ws : List (List (Fin 3))) : Sigma := fun a => ws[a.val]?.getD []

private def natPair (l : List Nat) : Except String (Nat × Nat) :=
  match l with
  | [a,b] => .ok (a,b)
  | _ => .error "expected pair of natural indices"

private def decodeCut (j : Json) : Except String Cut := do
  let k ← j.getObjValAs? Nat "position"
  let (ti,bi) ← natPair (← j.getObjValAs? (List Nat) "source_indices")
  let (a,td) ← natPair (← j.getObjValAs? (List Nat) "top_digits")
  let (b,bd) ← natPair (← j.getObjValAs? (List Nat) "bottom_digits")
  let ta ← letter a
  let ba ← letter b
  let delta ← j.getObjValAs? Int "source_index_delta"
  let sourceDefect ← j.getObjValAs? (List Int) "source_defect"
  let scaledDefect ← j.getObjValAs? (List Int) "scaled_defect"
  let correction ← j.getObjValAs? (List Int) "correction"
  return ⟨k, ⟨ti,ta,td⟩, ⟨bi,ba,bd⟩, delta, sourceDefect, scaledDefect, correction⟩

structure Row where
  pair : Pair
  metadata : Metadata
  deriving Repr

private def getRow (a : Array Row) (i : Nat) : Except String Row :=
  match a[i]? with
  | some r => .ok r
  | none => .error ("invalid parent index " ++ toString i)

/-- Decode state and edge metadata and each ordered marked cut from the
original stream. The owner state IDs must be sequential; cuts retain the
order they occur in each literal row. -/
def decodeMetadata (input expectedSource literal : String) : Except String (Sigma × List Row) := do
  require (expectedSource.length == 40 && expectedSource.toList.all (fun c =>
    ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f'))) "invalid expected source revision"
  let expected ← parseSigma literal
  let lines := input.splitOn "\n"
  let lines := if lines.getLast? == some "" then lines.dropLast else lines
  let js ← lines.mapM Json.parse
  let (header, rest) ← match js with
    | h :: t => pure (h, t)
    | [] => .error "missing header"
  require ((← header.getObjValAs? String "record") == "header") "missing header"
  require ((← header.getObjValAs? String "schema") == "psc-renewal-certificate-v1") "wrong schema"
  require ((← header.getObjValAs? String "scope") == "one_literal_substitution_terminal_bpa") "wrong scope"
  require ((← header.getObjValAs? String "source_revision") == expectedSource) "source mismatch"
  let actual ← (← header.getObjValAs? (List (List Nat)) "sigma").mapM word
  require (actual == expected) "literal substitution mismatch"
  let mut rows : Array Row := #[]
  let mut cutPhase := false
  let mut lastCutParent := 0
  let mut summary : Option Json := none
  for j in rest do
    require summary.isNone "extra records after summary"
    match ← j.getObjValAs? String "record" with
    | "state" =>
      require (!cutPhase) "state after cut records"
      require ((← j.getObjValAs? Nat "id") == rows.size) "nonsequential state id"
      let u ← word (← j.getObjValAs? (List Nat) "top")
      let v ← word (← j.getObjValAs? (List Nat) "bottom")
      let labels ← j.getObjValAs? (List Nat) "labels"
      let path ← j.getObjValAs? (List Int) "prefix_defect"
      rows := rows.push ⟨(u,v),⟨labels,path,[],[]⟩⟩
    | "edge" =>
      require (!cutPhase && rows.size > 0) "edge outside a state row"
      let p ← j.getObjValAs? Nat "parent"
      require (p+1 == rows.size) "noncanonical edge parent"
      let r ← getRow rows p
      require ((← j.getObjValAs? Nat "ordinal") == r.metadata.spans.length) "nonsequential edge ordinal"
      let span ← natPair (← j.getObjValAs? (List Nat) "span")
      rows := rows.set! p { r with metadata := {r.metadata with spans := r.metadata.spans ++ [span]} }
    | "cut" =>
      cutPhase := true
      let p ← j.getObjValAs? Nat "parent"
      require (lastCutParent ≤ p) "cut parents out of order"
      lastCutParent := p
      let r ← getRow rows p
      let c ← decodeCut j
      rows := rows.set! p { r with metadata := {r.metadata with cuts := r.metadata.cuts ++ [c]} }
    | "summary" => summary := some j
    | _ => throw "unknown transcript record"
  let m ← match summary with
    | some j => pure j
    | none => throw "missing summary"
  let rs := rows.toList
  require (!rs.isEmpty) "missing rows"
  require ((← m.getObjValAs? Nat "ordered_state_count") == rs.length) "state count mismatch"
  require ((← m.getObjValAs? Nat "edge_count") == (rs.map fun r => r.metadata.spans.length).sum) "edge count mismatch"
  require ((← m.getObjValAs? Nat "cut_count") == (rs.map fun r => r.metadata.cuts.length).sum) "cut count mismatch"
  return (toSigma actual, rs)

structure AcceptedMetadata where
  sigma : Sigma
  rows : List Row
  checked : (rows.all fun r => check sigma r.pair r.metadata) = true

def decodeChecked (input expectedSource literal : String) : Except String AcceptedMetadata := do
  let (s, rows) ← decodeMetadata input expectedSource literal
  if h : (rows.all fun r => check s r.pair r.metadata) = true then pure ⟨s,rows,h⟩
  else throw "native literal prefix/cut/affine reflection refused"

theorem AcceptedMetadata.row_exact (a : AcceptedMetadata) (r : Row) (hr : r ∈ a.rows) :
    Check a.sigma r.pair r.metadata :=
  (check_iff _ _ _).mp ((List.all_eq_true.mp a.checked) r hr)

theorem AcceptedMetadata.complete (a : AcceptedMetadata) (r : Row) (hr : r ∈ a.rows) (k : Nat) :
    (∃ c ∈ r.metadata.cuts, c.position = k ∧ c.Valid a.sigma r.pair) ↔
      r.pair.1 ≠ r.pair.2 ∧ 0 < k ∧ k < (Psc.Binomial.subst a.sigma r.pair.1).length ∧
      Psc.Binomial.Equiv1 ((Psc.Binomial.subst a.sigma r.pair.1).take k)
        ((Psc.Binomial.subst a.sigma r.pair.2).take k) :=
  complete_cuts _ _ _ ((List.all_eq_true.mp a.checked) r hr) k

end Psc.RenewalCutReflection

#print axioms Psc.RenewalCutReflection.AcceptedMetadata.row_exact
#print axioms Psc.RenewalCutReflection.AcceptedMetadata.complete
