import RenewalReflection
import Lean.Data.Json

/-! Direct consumer of the ordered-state/row/rank projection of the v1 JSONL
transcript in #718. The independent full transcript decoder must still check
all fields (including cut addresses, label paths, metadata and duplicate keys).
An accepted projection is native mathematical evidence for the finite carrier;
it is not a receipt for the complete serialized schema. -/
namespace Psc.RenewalReflection
open Lean

private def require (p : Bool) (msg : String) : Except String Unit :=
  if p then .ok () else .error msg

private def word (xs : List Nat) : Except String (List (Fin 3)) :=
  xs.mapM fun n => if h : n < 3 then .ok ⟨n,h⟩ else .error "invalid alphabet letter"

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

structure RawEntry where
  value : Pair
  row : Array Nat
  depth : Nat
  parent : Int
  ordinal : Int
  seed : Nat
  hit : Int
  deriving Repr

private def getState (a : Array RawEntry) (i : Nat) : Except String RawEntry :=
  match a[i]? with
  | some e => .ok e
  | none => .error ("invalid state index " ++ toString i)

private def intNat (x : Int) : Except String Nat :=
  if x < 0 then .error "invalid negative index/rank" else .ok x.toNat

private def translate (a : Array RawEntry) (e : RawEntry) : Except String Entry := do
  let row ← e.row.toList.mapM fun i => do return (← getState a i).value
  let seed := (← getState a e.seed).value
  let parent ← if e.parent == -1 then do
      require (e.ordinal == -1) "inconsistent parent/ordinal sentinel"
      pure none
    else do
      let p ← getState a (← intNat e.parent)
      let j ← intNat e.ordinal
      pure (some (p.value, j))
  let hit ← if e.hit == -1 then pure none else pure (some (← intNat e.hit))
  return ⟨e.value,row,e.depth,parent,seed,hit⟩

/-- Directly read v1 state/edge records; do not trust a graph index or rank
without reconstructing the ordered native words from the given transcript. -/
def decode (input expectedSource literal : String) : Except String (Sigma × List Entry) := do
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
  let rootIds ← header.getObjValAs? (List Nat) "roots"
  let mut a : Array RawEntry := #[]
  let mut cuts := false
  let mut summary : Option Json := none
  for j in rest do
    require summary.isNone "extra records after summary"
    match ← j.getObjValAs? String "record" with
    | "state" =>
      require (!cuts) "state after cut records"
      require ((← j.getObjValAs? Nat "id") == a.size) "nonsequential state id"
      let u ← word (← j.getObjValAs? (List Nat) "top")
      let v ← word (← j.getObjValAs? (List Nat) "bottom")
      let d ← j.getObjValAs? Nat "discovery_depth"
      let p ← j.getObjValAs? Int "discovery_parent"
      let o ← j.getObjValAs? Int "discovery_ordinal"
      let r ← j.getObjValAs? Nat "seed"
      let h ← j.getObjValAs? Int "coincidence_depth"
      a := a.push ⟨(u,v),#[],d,p,o,r,h⟩
    | "edge" =>
      require (!cuts && a.size > 0) "edge outside a state row"
      let p ← j.getObjValAs? Nat "parent"
      require (p+1 == a.size) "noncanonical edge parent"
      let e ← getState a p
      require ((← j.getObjValAs? Nat "ordinal") == e.row.size) "nonsequential edge ordinal"
      let q ← j.getObjValAs? Nat "child"
      a := a.set! p { e with row := e.row.push q }
    | "cut" => cuts := true
    | "summary" => summary := some j
    | _ => throw "unknown transcript record"
  let m ← match summary with
    | some j => pure j
    | none => throw "missing summary"
  let roots ← rootIds.mapM fun i => do return (← getState a i).value
  require (roots == seedList) "literal ordered seed identity mismatch"
  let entries ← a.toList.mapM (translate a)
  require ((← m.getObjValAs? Nat "ordered_state_count") == entries.length) "state count mismatch"
  require ((← m.getObjValAs? Nat "edge_count") == (entries.map fun e => e.row.length).sum) "edge count mismatch"
  require ((← m.getObjValAs? Nat "max_first_return_length") == (entries.map fun e => e.value.1.length).foldl max 0) "length summary mismatch"
  require ((← m.getObjValAs? Nat "max_discovery_depth") == (entries.map Entry.depth).foldl max 0) "discovery summary mismatch"
  require ((← m.getObjValAs? Int "max_coincidence_depth") == (a.toList.map RawEntry.hit).foldl max (-1)) "coincidence summary mismatch"
  require ((← m.getObjValAs? Nat "nonproductive_count") == (entries.filter fun e => e.hit.isNone).length) "nonproductivity summary mismatch"
  return (toSigma actual, entries)

/-- An accepting decoder returns an actual proof that the finite native
ordered carrier is exactly the serialized projection. -/
structure AcceptedProjection where
  sigma : Sigma
  entries : List Entry
  checked : check sigma entries = true

def decodeChecked (input expectedSource literal : String) : Except String AcceptedProjection := do
  let (s, entries) ← decode input expectedSource literal
  if h : check s entries = true then pure ⟨s, entries, h⟩
  else throw "native literal row/reachability/rank reflection refused"

theorem AcceptedProjection.exact (a : AcceptedProjection) :
    carrier a.entries = Psc.Descendants.bpaStatesNC a.sigma :=
  exact_carrier a.sigma a.entries ((check_iff a.sigma a.entries).mp a.checked)

theorem AcceptedProjection.finite (a : AcceptedProjection) :
    (Psc.Descendants.bpaStatesNC a.sigma).Finite := finite_carrier _ _ a.checked

end Psc.RenewalReflection

#print axioms Psc.RenewalReflection.AcceptedProjection.exact
#print axioms Psc.RenewalReflection.AcceptedProjection.finite
