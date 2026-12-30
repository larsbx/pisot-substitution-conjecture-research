import Machine
import Lean.Data.Json
open Lean Renewal64

def checkCut (sigma : Array (List Nat)) (line : String) : Except String Nat := do
  let j ← Json.parse line
  let [x,y,z] ← j.getObjValAs? (List Int) "source_defect" | throw "source shape"
  let [a,b] ← j.getObjValAs? (List Nat) "source_indices" | throw "index shape"
  let d ← j.getObjValAs? Int "source_index_delta"
  let vs ← j.getObjValAs? (Array Int) "scaled_defect"
  let cs ← j.getObjValAs? (Array Int) "correction"
  if sigma.size != 3 || vs.size != 3 || cs.size != 3 then throw "shape"
  if a > 100000 || b > 100000 || [x,y,z].any (fun w => w.natAbs > 100000) then throw "input range"
  if (Int64.ofInt a - Int64.ofInt b).toInt != d || x+y+z != d then throw "delta"
  for k in [:3] do
    let u : Int := sigma[0]!.count k
    let v : Int := sigma[1]!.count k
    let w : Int := sigma[2]!.count k
    let t := dot x y z u v w
    if cs[k]!.natAbs > 100000 || t.toInt != x*u+y*v+z*w || t.toInt != vs[k]! then
      throw "scale"
    if (t+Int64.ofInt cs[k]!).toInt != 0 then throw "correction"
  return max x.natAbs (max y.natAbs z.natAbs)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "directory required")
  for (name,total) in [("01_02_0",14),("0_1_2",0),("1_0112_001",844),("01_22_100",57762)] do
    let h ← IO.FS.Handle.mk (dir ++ "/" ++ name ++ ".jsonl") .read
    let header ← IO.ofExcept (Json.parse (← h.getLine))
    let s ← IO.ofExcept (header.getObjValAs? (Array (List Nat)) "sigma")
    let mut n := 0
    let mut high := 0
    repeat
      let line ← h.getLine
      if line.isEmpty then break
      if line.startsWith "{\"record\":\"cut\"" then
        let largest ← IO.ofExcept (checkCut s line)
        if n == 0 then
          let j ← IO.ofExcept (Json.parse line)
          for field in ["source_index_delta","scaled_defect","correction","source_defect"] do
            let bogus := if field == "source_index_delta" then toJson 99999999
              else toJson [9223372036854775808,0,0]
            match checkCut s (j.setObjVal! field bogus).compress with
            | .ok _ => throw (IO.userError ("accepted mutation of " ++ field))
            | .error e => IO.println s!"REFUSE {name} {field} ({e})"
        high := max high largest
        n := n+1
    if n != total then throw (IO.userError "cut count mismatch")
    IO.println s!"PASS {name} cuts={n} Int64 coordinates={3*n} max_abs_source={high}"
    (← IO.getStdout).flush
