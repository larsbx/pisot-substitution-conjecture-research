import FastRenewal
import Lean.Data.Json

open Lean Psc.FastRenewal Psc.Descendants

def require (p : Bool) (msg : String) : Except String Unit :=
  if p then .ok () else .error msg

def word (xs : List Nat) : Except String Word :=
  xs.mapM fun n => if h : n < 3 then .ok ⟨n,h⟩ else .error "invalid digit"

def render (w : Word) : String :=
  String.ofList (w.map fun a => if a = 0 then '0' else if a = 1 then '1' else '2')

structure CheckedWitness where
  sigma : Sigma
  value : Pair
  reached : value ∈ bpaStatesNC sigma

def checkWitness (input : String) : Except String CheckedWitness := do
  let j ← Json.parse input
  require ((← j.getObjValAs? String "schema") == "psc-renewal-long-witness-v1") "wrong schema"
  require ((← j.getObjValAs? String "source_revision") == "ce761cb9b32f8fd6905454a1efb5386447e1e75e") "wrong source"
  let imgs ← (← j.getObjValAs? (List (List Nat)) "sigma").mapM word
  require (imgs == [[0,1],[2,2],[1,0,0]]) "wrong substitution"
  require ((← j.getObjValAs? Nat "corpus_index") == 540) "wrong specimen"
  let s : Sigma := fun a => imgs[a.val]?.getD []
  let [u,v] ← (← j.getObjValAs? (List (List Nat)) "seed").mapM word
    | throw "invalid seed"
  require ((u,v) == (([2,1],[1,2]) : Pair)) "wrong retained seed"
  let cs ← (← j.getObjValAs? (List (List Nat)) "cuts").mapM fun row =>
    match row with
    | [a,b,c] => .ok (Cut.mk a b c)
    | _ => .error "bad cut triple"
  require (cs.length == 47) "wrong ancestry length"
  if hseed : (u,v) ∈ (seeds : Finset Pair) then
    match h : replay s (u,v) cs with
    | none => throw "literal ancestry refused"
    | some q =>
      let words ← j.getObjValAs? (List String) "words"
      require (words == [render q.1, render q.2]) "retained words mismatch"
      require (q.1.length == 48020 && q.2.length == 48020 &&
        (← j.getObjValAs? Nat "length") == 48020) "length mismatch"
      require (maxDefect q == 12 && (← j.getObjValAs? Nat "max_linf_defect") == 12) "defect mismatch"
      return ⟨s,q,replay_from_seed s cs (u,v) q hseed h⟩
  else throw "not a native swap seed"

theorem CheckedWitness.exactReach (a : CheckedWitness) : a.value ∈ bpaStatesNC a.sigma := a.reached
#print axioms CheckedWitness.exactReach

def wordsAt : Nat → List Word
  | 0 => [[]]
  | n+1 => (wordsAt n).flatMap fun w => ([0,1,2] : List (Fin 3)).map fun a => a :: w

def main (args : List String) : IO UInt32 := do
  let [dir] := args | throw (IO.userError "fixture directory required")
  let ws := (List.range 5).flatMap wordsAt
  let mut checked := 0
  for u in ws do
    for v in ws do
      if fastRed u v != Psc.Reduction.red u v then
        throw (IO.userError "ordered reduction mismatch")
      checked := checked + 1
  if checked != 14641 then throw (IO.userError "small universe mismatch")
  IO.println s!"EXACT SMALL {checked}"
  let input ← IO.FS.readFile (dir ++ "/valid.json")
  match checkWitness input with
  | .error e => throw (IO.userError e)
  | .ok a => IO.println s!"ACCEPT LONG {a.value.1.length} {a.value.2.length} defect={maxDefect a.value}"
  for name in ["ordinal","span","seed","word","defect","source","truncated","length","sigma"] do
    let input ← IO.FS.readFile (dir ++ "/" ++ name ++ ".json")
    match checkWitness input with
    | .ok _ => throw (IO.userError ("accepted corrupt witness: " ++ name))
    | .error e => IO.println s!"REFUSE {name}: {e}"
  return 0
