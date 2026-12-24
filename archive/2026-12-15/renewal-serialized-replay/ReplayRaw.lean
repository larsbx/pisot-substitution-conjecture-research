import SerializedFields
import Lean.Data.Json

namespace Psc.SerializedRenewal
open Lean Psc.IndexedCuts

private def require (p : Bool) (msg : String) : Except String Unit :=
  if p then .ok () else .error msg

/-- Canonical v1 emitter key order. Exact reconstruction of each raw line
rejects extra/duplicate keys, whitespace variants and reordered keys.
The strict independent oracle remains mandatory for JSON parser semantics. -/
def keys : String → List String
  | "header" => ["record","schema","scope","source_revision","sigma","normalized_state_cap","state_length_cap","ordered_expansion_cap","roots"]
  | "state" => ["record","id","normalized_id","orientation","top","bottom","labels","prefix_defect","discovery_depth","discovery_parent","discovery_ordinal","seed","coincidence_depth"]
  | "edge" => ["record","parent","ordinal","child","span"]
  | "cut" => ["record","parent","position","source_indices","source_index_delta","source_defect","top_digits","bottom_digits","scaled_defect","correction"]
  | "summary" => ["record","ordered_state_count","edge_count","cut_count","max_first_return_length","longest_state","max_discovery_depth","max_coincidence_depth","nonproductive_count","ordered_expansion_units"]
  | _ => []

def canonicalRecord (line : String) : Except String (String × Json) := do
  let j ← Json.parse line
  let tag ← j.getObjValAs? String "record"
  let ks := keys tag
  require (!ks.isEmpty) "unknown record"
  let fields ← ks.mapM fun k => do
    let v ← j.getObjVal? k
    return (Json.str k).compress ++ ":" ++ v.compress
  require (line == "{" ++ String.intercalate "," fields ++ "}") "noncanonical raw record"
  return (tag,j)

private def digits (xs : List Nat) : Except String String := do
  require (xs.all fun x => x < 3) "invalid word digit"
  return String.join (xs.map toString)

structure RawState where
  fields : List (String × Json)
  extra : Extra
  children : Array Nat
  spans : Array Json
  cuts : Array Json

private def stateFields (j : Json) : Except String RawState := do
  let u ← digits (← j.getObjValAs? (List Nat) "top")
  let v ← digits (← j.getObjValAs? (List Nat) "bottom")
  let n ← j.getObjValAs? Nat "normalized_id"
  let o ← j.getObjValAs? Int "orientation"
  let labels ← j.getObjValAs? (List Nat) "labels"
  let path ← j.getObjValAs? (List Int) "prefix_defect"
  let fields ← [("depth","discovery_depth"),("parent","discovery_parent"),
    ("ordinal","discovery_ordinal"),("seed","seed"),("hit","coincidence_depth")].mapM
    fun (k,v) => do return (k,← j.getObjVal? v)
  return ⟨[("top",Json.str u),("bottom",Json.str v)]++fields,⟨n,o,labels,path⟩,#[],#[],#[]⟩

private def totalsFrom (j : Json) : Except String Totals := do
  return ⟨← j.getObjValAs? Nat "ordered_state_count", ← j.getObjValAs? Nat "edge_count",
    ← j.getObjValAs? Nat "cut_count", ← j.getObjValAs? Nat "max_first_return_length",
    ← j.getObjValAs? Nat "max_discovery_depth", ← j.getObjValAs? Int "max_coincidence_depth",
    ← j.getObjValAs? Nat "nonproductive_count", ← j.getObjValAs? Nat "ordered_expansion_units"⟩

/-- Read the actual raw JSONL, not a Python-built indexed projection.
Only layout conversion is performed before the existing proof-bearing decoder.
Every supplied state/edge/cut remains attached to the same sequential owner. -/
def decodeRaw (input source literal : String) : Except String AcceptedFull := do
  require (source.length == 40 && source.toList.all (fun c =>
    ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f'))) "invalid source SHA"
  let lines := input.splitOn "\n"
  require (lines.getLast? == some "") "missing final newline"
  let head :: rest := lines.dropLast | throw "missing header"
  let (tag,header) ← canonicalRecord head
  require (tag == "header") "header required"
  require ((← header.getObjValAs? String "schema") == "psc-renewal-certificate-v1") "wrong schema"
  require ((← header.getObjValAs? String "scope") == "one_literal_substitution_terminal_bpa") "wrong scope"
  require ((← header.getObjValAs? String "source_revision") == source) "wrong source"
  let imgs ← (← header.getObjValAs? (List (List Nat)) "sigma").mapM digits
  require (imgs.length == 3 && imgs.all (fun w => !w.isEmpty) &&
    String.intercalate "/" imgs == literal) "wrong substitution"
  let roots ← header.getObjValAs? (List Nat) "roots"
  let caps : Caps := ⟨← header.getObjValAs? Nat "normalized_state_cap",
    ← header.getObjValAs? Nat "state_length_cap", ← header.getObjValAs? Nat "ordered_expansion_cap"⟩
  let mut a : Array RawState := #[]
  let mut cuts := false
  let mut previousCutOwner := 0
  let mut summary : Option Json := none
  for line in rest do
    require summary.isNone "extra record after summary"
    let (tag,j) ← canonicalRecord line
    match tag with
    | "state" =>
      require (!cuts && (← j.getObjValAs? Nat "id") == a.size) "wrong state phase/id"
      a := a.push (← stateFields j)
    | "edge" =>
      let p ← j.getObjValAs? Nat "parent"
      require (!cuts && p+1 == a.size) "wrong edge owner/phase"
      let some old := a[p]? | throw "unknown edge owner"
      require ((← j.getObjValAs? Nat "ordinal") == old.children.size) "wrong edge ordinal"
      let child ← j.getObjValAs? Nat "child"
      let span ← j.getObjVal? "span"
      a := a.set! p {old with children := old.children.push child, spans := old.spans.push span}
    | "cut" =>
      cuts := true
      let p ← j.getObjValAs? Nat "parent"
      require (previousCutOwner ≤ p) "cut owner order"
      previousCutOwner := p
      let some old := a[p]? | throw "unknown cut owner"
      a := a.set! p {old with cuts := old.cuts.push j}
    | "summary" => summary := some j
    | _ => throw "unexpected header"
  let some sm := summary | throw "missing summary"
  let totals ← totalsFrom sm
  let longest ← sm.getObjValAs? Nat "longest_state"
  let graph := a.map fun x => Json.mkObj (x.fields ++ [("row",toJson x.children)])
  let marked := a.map fun x => Json.mkObj [("spans",Json.arr x.spans),("cuts",Json.arr x.cuts)]
  let projected := Json.mkObj [("schema",Json.str "psc-indexed-renewal-projection-v1"),
    ("source",Json.str source),("sigma",Json.str literal),("roots",toJson roots),
    ("states",Json.arr graph),("marked",Json.arr marked)]
  let g ← decodeMarks projected.compress source literal
  require (g.graph.n == a.size) "indexed projection size mismatch"
  let es : Fin g.graph.n → Extra := fun i =>
    (a[i.val]?.map RawState.extra).getD ⟨0,0,[],[]⟩
  if h : ExtrasOK g es caps totals longest then
    return ⟨g,es,caps,totals,longest,h⟩
  else throw "native serialized field refusal"

end Psc.SerializedRenewal

def main (args : List String) : IO UInt32 := do
  let [file,source,literal,mode] := args | throw (IO.userError "file source sigma accept/refuse")
  let data ← IO.FS.readFile file
  match Psc.SerializedRenewal.decodeRaw data source literal with
  | .error e =>
    if mode != "refuse" then throw (IO.userError e)
    IO.println s!"REFUSE {file}: {e}"
  | .ok a =>
    if mode != "accept" then throw (IO.userError "corrupt raw certificate accepted")
    let t := a.summary
    IO.println s!"ACCEPT RAW {literal} states={t.states} edges={t.edges} cuts={t.cuts} length={t.length} depth={t.depth} hit={t.hit} nonproductive={t.nonproductive} expansion={t.expansion} longest={a.longest}"
  return 0
