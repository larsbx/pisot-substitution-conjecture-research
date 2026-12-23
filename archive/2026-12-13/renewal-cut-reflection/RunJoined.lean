import JoinedReflection

open Psc.RenewalJoinedReflection

/-- Run both proof-bearing projections on a supplied literal transcript.
A successful exit certifies the parsed projections, not producer provenance
or unprojected fields. -/
def main (args : List String) : IO UInt32 := do
  let [path, source, literal] := args |
    throw (IO.userError "usage: RunJoined.lean TRANSCRIPT SOURCE_REVISION LITERAL_SIGMA")
  let data ← IO.FS.readFile path
  match decodeBoth data source literal with
  | .error msg =>
    IO.eprintln ("JOINED_REFUSE " ++ msg)
    return 1
  | .ok a =>
    let cuts := (a.cuts.rows.map fun r => r.metadata.cuts.length).sum
    let productive := a.graph.entries.all fun e => e.hit.isSome
    IO.println s!"JOINED_ACCEPT states={a.graph.entries.length} cuts={cuts} productive={productive}"
    return 0
