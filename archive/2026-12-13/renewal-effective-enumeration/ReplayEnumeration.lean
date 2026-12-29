import NativeEnumeration
import DecodeRenewal

open Psc.RenewalReflection Psc.RenewalEnumeration

def source : String := "dfc13b113f60560320f0aa0245b216c072be72e2"

/-- Compare again with the independent literal oracle's entire ordered-state
set and every least discovery rank. Try one less fuel before accepting. -/
def main (args : List String) : IO UInt32 := do
  let [dir] := args | throw (IO.userError "pass fixture directory")
  for (name, literal, count, depth, productive) in
      ([( "nonunit", "1/0112/001", 136, 10, true),
        ("trib", "01/02/0", 11, 2, true),
        ("identity", "0/1/2", 6, 0, false)] : List (String × String × Nat × Nat × Bool)) do
    let input ← IO.FS.readFile (dir ++ "/" ++ name ++ ".jsonl")
    let a ← match decodeChecked input source literal with
      | .ok a => pure a
      | .error e => throw (IO.userError e)
    let expected := (a.entries.map Entry.value).toFinset
    if expected.card != count || a.entries.all (fun e => e.hit.isSome) != productive then
      throw (IO.userError ("fixture mismatch: " ++ name))
    let actual := (enumerateNative a.sigma a.finite).val
    if actual != expected then throw (IO.userError ("total enumeration mismatch: " ++ name))
    if scan a.sigma depth Psc.Descendants.seeds != some expected then
      throw (IO.userError ("bounded enumeration mismatch: " ++ name))
    if depth > 0 then
      if scan a.sigma (depth-1) Psc.Descendants.seeds != none then
        throw (IO.userError ("premature closure: " ++ name))
      IO.println s!"REFUSE short-fuel {name} depth={depth-1}"
    for e in a.entries do
      if e.value ∉ layer a.sigma Psc.Descendants.seeds e.depth then
        throw (IO.userError ("missing exact discovery depth: " ++ name))
      if e.depth > 0 then
        if e.value ∈ layer a.sigma Psc.Descendants.seeds (e.depth-1) then
          throw (IO.userError ("nonminimal discovery depth: " ++ name))
    IO.println s!"EXACT {name} states={count} round={depth} productive={productive}"
  for L in List.range 6 do
    if (wordBall L).card != wordCount L then
      throw (IO.userError ("word envelope count mismatch: " ++ toString L))
  IO.println "WORD-ENVELOPE 6 exact controls"
  return 0
