import Canonical
open Psc.SerializedRenewal

def main (args : List String) : IO UInt32 := do
  let [dir,source] := args | throw (IO.userError "directory and pinned source required")
  for (name,literal,expected) in [
      ("trib","01/02/0",""), ("identity","0/1/2",""), ("dup","00/00/00",""),
      ("two","1/0112/001",""), ("ordinal","00/00/00","noncanonical discovery ancestry"),
      ("parent","1/0112/001","noncanonical discovery ancestry"),
      ("order","1/0112/001","noncanonical normalized order")] do
    let data ← IO.FS.readFile (dir ++ "/" ++ name ++ ".jsonl")
    let .ok a := decodeRaw data source literal
      | throw (IO.userError s!"{name} failed before provenance check")
    match enforce a with
    | .error e =>
      if expected != e then throw (IO.userError s!"unexpected {name}: {e}")
      IO.println s!"REFUSE {name} after local acceptance: {e}"
    | .ok c =>
      if expected != "" then throw (IO.userError s!"accepted {name}")
      IO.println s!"ACCEPT {name} states={c.raw.summary.states} edges={c.raw.summary.edges} normalized={c.out.revOrder.length}"
  return 0
