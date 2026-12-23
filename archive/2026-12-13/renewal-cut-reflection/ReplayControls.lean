import DecodeCutMetadata
open Psc.RenewalCutReflection

def source : String := "dfc13b113f60560320f0aa0245b216c072be72e2"

def main (args : List String) : IO UInt32 := do
  let [dir] := args | throw (IO.userError "pass fixture directory")
  for (name, sigma, stateCount, cutCount) in
      ([ ("nonunit", "1/0112/001", 136, 844), ("trib", "01/02/0", 11, 14),
         ("identity", "0/1/2", 6, 0)] : List (String × String × Nat × Nat)) do
    let text ← IO.FS.readFile (dir ++ "/" ++ name ++ ".jsonl")
    match decodeChecked text source sigma with
    | .error msg => throw (IO.userError (name ++ ": " ++ msg))
    | .ok a =>
      if a.rows.length != stateCount || (a.rows.map fun r => r.metadata.cuts.length).sum != cutCount then
        throw (IO.userError (name ++ ": unexpected carrier or cut count"))
      IO.println s!"ACCEPT {name} states={stateCount} cuts={cutCount}"
  for name in ["label", "prefix", "span", "source_index", "index_delta", "source_defect", "scaled",
      "correction", "offset", "label_digit", "boundary", "wrong_owner", "source_revision",
      "missing_cut", "duplicate_cut", "reordered_cuts"] do
    let text ← IO.FS.readFile (dir ++ "/" ++ name ++ ".jsonl")
    match decodeChecked text source "1/0112/001" with
    | .ok _ => throw (IO.userError ("forged payload accepted: " ++ name))
    | .error msg => IO.println ("REFUSE " ++ name ++ ": " ++ msg)
  return 0
