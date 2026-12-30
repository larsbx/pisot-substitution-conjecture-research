import DiscoveryBase
import Lean.Data.Json

open Lean Psc.SerializedRenewal

def index (n i : Nat) : Except String (Fin n) :=
  if h : i < n then pure ⟨i,h⟩ else throw "index out of bounds"

def verifyFirst (j : Json) : Except String (Nat × Nat) := do
  let rows ← j.getObjValAs? (Array (List Nat)) "edges"
  let n := rows.size
  let roots ← (← j.getObjValAs? (List Nat) "roots").mapM (index n)
  let tags ← j.getObjValAs? (Array (List Int)) "stamps"
  if tags.size != n then throw "missing stamp"
  let arr ← rows.mapM fun row => row.mapM (index n)
  let result := rebuild roots (fun i => arr[i.val]?.getD [])
  for i in [:n] do
    let some t := result[i]?.join | throw "unreachable"
    let expected : List Int := match t.parent with
      | some (p,k) => [p.val,k,t.seed.val,t.depth]
      | none => [-1,-1,t.seed.val,t.depth]
    if tags[i]? != some expected then throw s!"wrong first stamp at {i}"
  return (n,(rows.toList.map List.length).sum)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "directory required")
  for name in ["01_02_0","0_1_2","1_0112_001","01_22_100"] do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir ++ "/" ++ name ++ ".fifo")))
    let (n,k) ← IO.ofExcept (verifyFirst j)
    IO.println s!"PASS first-discovery stamps {name} states={n} edges={k}"
    let a ← IO.ofExcept (j.getObjValAs? (Array (List Int)) "stamps")
    for col in [:4] do
      let i := n-1
      let row := a[i]!.toArray
      let changed := row.set! col (row[col]!+1)
      let bad := j.setObjVal! "stamps" (toJson (a.set! i changed.toList))
      match verifyFirst bad with
      | .ok _ => throw (IO.userError "accepted altered stamp")
      | .error e => IO.println s!"REFUSE {name} column={col} {e}"
