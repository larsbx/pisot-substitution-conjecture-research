import FastCanonical
open Psc.SerializedRenewal

/-- Scan the normalized rows in their claimed order. A row must already
be discovered before any of its children may introduce the next fresh ID.
LayoutOK from decodeRaw pins the representative and its mate. -/
def indexedOrder (a : AcceptedFull) : Except String Nat := do
  let mut next := 0
  for r in a.marks.graph.roots do
    let j := (a.extra r).normalizedId
    if j > next then throw "skipped normalized seed"
    if j == next then next := next + 1
  let mut row := 0
  for i in List.finRange a.marks.graph.n do
    if (a.extra i).orientation == 1 then
      if (a.extra i).normalizedId != row || row >= next then throw "unreached normalized row"
      for w in (a.marks.graph.table i).children do
        let j := (a.extra w).normalizedId
        if j > next then throw "out of order discovery"
        if j == next then next := next + 1
      row := row + 1
  if next != row then throw "incomplete normalized order"
  return row

def main (args : List String) : IO Unit := do
  let [dir,source] := args | throw (IO.userError "directory and source required")
  for literal in ["01/02/0","0/1/2","1/0112/001","01/22/100"] do
    let input ← IO.FS.readFile (dir ++ "/" ++ literal.replace "/" "_" ++ ".jsonl")
    match decodeRaw input source literal with
    | .error e => throw (IO.userError e)
    | .ok a =>
      let .ok n := indexedOrder a | throw (IO.userError "normalized FIFO")
      if !(decide (First a.marks.graph.roots a.marks.graph.table)) then
        throw (IO.userError "first discovery mismatch")
      if literal != "01/22/100" then
        match enforce a with
        | .error e => throw (IO.userError e)
        | .ok c => if c.out.revOrder.length != n then throw (IO.userError "different count")
      match fastEnforce a with
      | .error e => throw (IO.userError e)
      | .ok c => if c.out.revOrder.length != n then throw (IO.userError "fast count")
      IO.println s!"ACCEPT raw+First+indexed+fastEnforce {literal} normalized={n} ordered={a.summary.states} edges={a.summary.edges} cuts={a.summary.cuts} slow_enforce={literal != "01/22/100"}"
      (← IO.getStdout).flush
