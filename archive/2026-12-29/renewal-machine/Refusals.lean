import FastCanonical
open Psc.SerializedRenewal

def main (args : List String) : IO Unit := do
  let [dir,source] := args | throw (IO.userError "directory and source required")
  let original ← IO.FS.readFile (dir ++ "/1_0112_001.jsonl")
  let cap := fun (s l e : Nat) =>
    ((original.replace "cap\":20000," s!"cap\":{s},").replace "cap\":100000," s!"cap\":{l},").replace
      "cap\":20000000," s!"cap\":{e},"
  let literal := "1/0112/001"
  let .ok a := (decodeRaw (cap 69 53 5764) source literal).bind fastEnforce
    | throw (IO.userError "exact cap failure")
  IO.println s!"ACCEPT exact cap {a.out.revOrder.length} {a.raw.summary.length} {a.raw.summary.expansion}"
  let replaced := String.intercalate "\n" ((original.splitOn "\n").map fun line =>
    if line.startsWith "{\"record\":\"state\",\"id\":6," then
      (line.replace "\"discovery_parent\":0," "\"discovery_parent\":1,").replace "\"seed\":0," "\"seed\":1,"
    else line)
  let .ok g := decodeRaw replaced source literal | throw (IO.userError "parent was not locally valid")
  match fastEnforce g with
  | .error "noncanonical discovery ancestry" => IO.println "REFUSE alternate locally valid parent"
  | _ => throw (IO.userError "wrong ancestry verdict")
  for (tag,data) in [("states",cap 68 53 5764),("length",cap 69 52 5764),("expansion",cap 69 53 5763),
       ("syntax-domain",cap 100000000 53 5764),("source",original.replace source (String.ofList (List.replicate 40 '0'))),
       ("orientation",original.replace "\"orientation\":-1" "\"orientation\":1"),
       ("partial",(original.dropEnd 1).toString)] do
    if data == original then throw (IO.userError "mutation missing")
    match decodeRaw data source literal with
    | .ok _ => throw (IO.userError ("accepted " ++ tag))
    | .error e => IO.println s!"REFUSE {tag}: {e}"
