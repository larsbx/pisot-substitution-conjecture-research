import HeapScan
import Packed
import AppendPair
open Renewal64.Memory Renewal64.Elf

def require (b : Bool) (msg : String) : IO Unit :=
  unless b do throw (IO.userError msg)

def parseTrack (s : String) : Word :=
  s.toList.map (fun c => ⟨(c.toNat - 48) % 3, Nat.mod_lt _ (by decide)⟩)

/-- Independently place every descriptor by offset, then append its letters. -/
def packByOffset (name : String) (states : Array String) : IO (Array Nat) := do
  let first := 10+6*states.size
  let mut cells := Array.replicate first 0
  let mut j := 1
  for line in #[name] ++ states do
    for w in line.splitOn "/" do
      let n := w.utf8ByteSize
      cells := cells.set! j (8*cells.size)
      cells := cells.set! (j+1) n
      cells := cells.set! (j+2) n
      j := j+3
      for b in w.toUTF8.data do
        unless b ≥ 48 && b < 51 do throw (IO.userError "letter")
        cells := cells.push (b.toNat-48)
  require (first == j) "descriptor count"
  return cells

def probe (folder name : String) (count slots value stop : Nat) : IO Unit := do
  let path := folder ++ "/" ++ name.replace "/" "_"
  let states ← IO.FS.lines (path ++ ".words")
  let lines ← IO.FS.lines (path ++ ".adj")
  require (states.size == count && lines.size == count) "state count"
  let images := ((name.splitOn "/").map parseTrack).toArray
  require (images.size == 3) "alphabet"
  let s : Renewal64.Memory.Sigma := fun a => images[a.val]!
  let mut ps : Array State := #[]
  for line in states do
    let [u,v] := line.splitOn "/" | throw (IO.userError "pair")
    for w in [u,v] do
      require (!w.isEmpty && w.toList.all (fun c => '0' ≤ c && c ≤ '2')) "letter"
    ps := ps.push (parseTrack u,parseTrack v)
  -- Materialize once before the closure is applied at each load.
  let cells := (storage (fields s ps.toList)).toArray
  require (cells == (← packByOffset name states)) "layout mismatch"
  IO.println s!"PASS layout {name} qwords={cells.size}"
  let μ := asHeap cells
  let g := graphHeader count
  let t := tableHeader
  let mut edges := 0
  for i in [:count] do
    let some (u,v) := readPair μ g i | throw (IO.userError "missing state")
    let some batch := Renewal64.Stream.row μ t u v 100000 20000000
      | throw (IO.userError "missing image")
    let line := lines[i]!
    let ids := if line == "-" then [] else (line.splitOn " ").map String.toNat!
    require (ids.all (· < ps.size)) "child index"
    require (!batch.over && batch.children == ids.map (fun j => ps[j]!)) "child slots"
    edges := edges + ids.length
  require (edges == slots) "edge count"
  for i in [Build.first,Build.second] do
    require (execute μ g t i 20000000 == Verdict.accepted value) "expansion"
    require (execute μ g t i (Int64.ofInt value) == Verdict.accepted value) "exact cap"
    require (execute μ g t i (Int64.ofInt (value-1)) == Verdict.stopped stop value) "first excess"
    for a in [g.ptr,g.ptr+8,g.ptr+24,g.ptr+40,t.ptr+8,(μ g.ptr).getD 0] do
      let hole : Heap := fun p => if p = a then none else μ p
      require (execute hole g t i 20000000 == Verdict.fault) "missing read"
    let bad : Heap := fun a => if μ g.ptr == some a then some 3 else μ a
    require (execute bad g t i 20000000 == Verdict.fault) "invalid letter"
    require (execute μ {g with ptr := 2^64-8} t i 20000000 == Verdict.fault) "wrapped address"
    require (execute μ {g with ptr := g.ptr+1} t i 20000000 == Verdict.fault) "misalignment"
  IO.println s!"PASS packed {name} states={count} child-slots={edges} units={value} stop={stop}"

def checkWrites : IO Unit := do
  let empty : Heap := fun _ => none
  let some (μ,u,v,c) := Renewal64.Stream.appendPair empty ⟨8,0,1⟩ ⟨16,0,1⟩
      Renewal64.Stream.zero 0 1 | throw (IO.userError "first append")
  require (c.unequal == 2 && μ 8 == some 0 && μ 16 == some 1) "first differences"
  require (Renewal64.Stream.appendPair μ u v c 1 0).isNone "full"
  require (reserve μ u 8 2).isNone "alias"
  let some (η,left) := reserve μ u 32 2 | throw (IO.userError "left copy")
  let some (ξ,right) := reserve η v 48 2 | throw (IO.userError "right copy")
  require (Renewal64.Stream.appendPair ξ left left c 1 0).isNone "pair overlap"
  let some (ν,l,r,d) := Renewal64.Stream.appendPair ξ left right c 1 0
    | throw (IO.userError "second append")
  require (d.unequal == 0 && l.size == 2 && r.size == 2 && ν 8 == some 0 && ν 16 == some 1 &&
    ν 32 == some 0 && ν 40 == some 1 && ν 48 == some 1 && ν 56 == some 0) "copy or second append"
  IO.println "PASS two appends, disjoint copies, alias and full controls"

def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected input directory")
  checkWrites
  probe folder "01/02/0" 6 12 44 4
  probe folder "0/1/2" 3 3 12 2
  probe folder "1/0112/001" 69 489 5764 66
  probe folder "01/22/100" 1502 30381 16424208 1499
