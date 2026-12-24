import DecodeRenewal

open Psc.RenewalReflection

def source : String := "dfc13b113f60560320f0aa0245b216c072be72e2"

def main (args : List String) : IO UInt32 := do
  let [dir] := args | throw (IO.userError "pass fixture directory")
  for (name, sigma, expected, productive) in
      ([ ("nonunit", "1/0112/001", 136, true), ("identity", "0/1/2", 6, false),
         ("trib", "01/02/0", 11, true)] : List (String × String × Nat × Bool)) do
    let text ← IO.FS.readFile (dir ++ "/" ++ name ++ ".jsonl")
    match decodeChecked text source sigma with
    | .error msg => throw (IO.userError (name ++ ": " ++ msg))
    | .ok a =>
      if a.entries.length != expected || (a.entries.all fun e => e.hit.isSome) != productive then
        throw (IO.userError (name ++ ": unexpected carrier or productivity"))
      IO.println s!"ACCEPT {name} states={expected} productive={productive}"
  for name in ["missing_edge", "wrong_child", "wrong_rank", "wrong_hit", "wrong_ordinal",
      "wrong_source", "wrong_seed", "missing_summary", "duplicate_state", "bad_letter",
      "extra_record", "nonproductive_identity_lie", "omitted_occurrence_reindexed",
      "duplicated_occurrence_reindexed"] do
    let text ← IO.FS.readFile (dir ++ "/" ++ name ++ ".jsonl")
    let sigma := if name == "nonproductive_identity_lie" then "0/1/2" else "1/0112/001"
    match decodeChecked text source sigma with
    | .ok _ => throw (IO.userError ("forged payload accepted: " ++ name))
    | .error _ => IO.println ("REFUSE " ++ name)
  return 0
