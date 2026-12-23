import JoinedReflection
open Psc.RenewalJoinedReflection

def source : String := "dfc13b113f60560320f0aa0245b216c072be72e2"

def main (args : List String) : IO UInt32 := do
  let [dir] := args | throw (IO.userError "pass fixture directory")
  for (name, sigma, stateCount, cutCount, productive) in
      ([ ("nonunit", "1/0112/001", 136, 844, true), ("trib", "01/02/0", 11, 14, true),
         ("identity", "0/1/2", 6, 0, false)] : List (String × String × Nat × Nat × Bool)) do
    let text ← IO.FS.readFile (dir ++ "/" ++ name ++ ".jsonl")
    match decodeBoth text source sigma with
    | .error msg => throw (IO.userError (name ++ ": " ++ msg))
    | .ok a =>
      if a.graph.entries.length != stateCount || (a.cuts.rows.map fun r => r.metadata.cuts.length).sum != cutCount ||
          (a.graph.entries.all fun e => e.hit.isSome) != productive then
        throw (IO.userError (name ++ ": unexpected joined carrier or cut count"))
      IO.println s!"JOINED_ACCEPT {name} states={stateCount} cuts={cutCount} productive={productive}"
  for name in ["label", "prefix", "span", "source_index", "index_delta", "source_defect", "scaled",
      "correction", "offset", "label_digit", "boundary", "wrong_owner", "source_revision",
      "missing_cut", "duplicate_cut", "reordered_cuts", "graph_child", "graph_rank"] do
    let text ← IO.FS.readFile (dir ++ "/" ++ name ++ ".jsonl")
    match decodeBoth text source "1/0112/001" with
    | .ok _ => throw (IO.userError ("forged payload accepted: " ++ name))
    | .error msg => IO.println ("JOINED_REFUSE " ++ name ++ ": " ++ msg)
  return 0
