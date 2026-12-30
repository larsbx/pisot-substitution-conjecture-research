import FastCanonical
open Psc.SerializedRenewal Psc.RenewalFIFO

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "directory required")
  for (literal,edges) in [("01/02/0",24),("0/1/2",6),("1/0112/001",978),("01/22/100",60762)] do
    let [a,b,c] ← IO.ofExcept ((literal.splitOn "/").mapM word) | throw (IO.userError "sigma")
    let sigma : Fin 3 → List (Fin 3) := ![a,b,c]
    let some w := quickRun sigma 20000 100000 (3+edges) initial | throw (IO.userError literal)
    let expected ← IO.FS.readFile (dir ++ "/" ++ literal.replace "/" "_" ++ ".words")
    let actual := String.join (w.revOrder.reverse.map fun p => key p ++ "\n")
    if actual != expected then throw (IO.userError ("wrong normalized order " ++ literal))
    IO.println s!"PASS literal normalized FIFO {literal} rows={w.revOrder.length} bytes={actual.utf8ByteSize}"
    (← IO.getStdout).flush
