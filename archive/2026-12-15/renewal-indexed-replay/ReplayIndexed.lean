import IndexedRenewal
import Lean.Data.Json
import Std.Data.HashMap

open Lean Psc.RenewalReflection Psc.IndexedRenewal

def require (p : Bool) (msg : String) : Except String Unit :=
  if p then .ok () else .error msg

def word (s : String) : Except String (List (Fin 3)) :=
  s.toList.mapM fun c =>
    match c with
    | '0' => .ok 0
    | '1' => .ok 1
    | '2' => .ok 2
    | _ => .error "bad literal digit"

def render (w : List (Fin 3)) : String :=
  String.ofList (w.map fun a => if a = 0 then '0' else if a = 1 then '1' else '2')

def key (p : Pair) : String := render p.1 ++ "/" ++ render p.2

def indexOf (n i : Nat) : Except String (Fin n) :=
  if h : i < n then .ok ⟨i,h⟩ else .error "out-of-range index"

def signedNat (i : Int) : Except String Nat :=
  if i < 0 then .error "negative index or rank" else .ok i.toNat

def decodeRow (n : Nat) (j : Json) : Except String (Row n) := do
  let u ← word (← j.getObjValAs? String "top")
  let v ← word (← j.getObjValAs? String "bottom")
  let row ← (← j.getObjValAs? (List Nat) "row").mapM (indexOf n)
  let depth ← j.getObjValAs? Nat "depth"
  let p ← j.getObjValAs? Int "parent"
  let o ← j.getObjValAs? Int "ordinal"
  let parent ← if p == -1 then do
      require (o == -1) "bad parent sentinel"
      pure none
    else do
      let i ← indexOf n (← signedNat p)
      let k ← signedNat o
      pure (some (i,k))
  let seed ← indexOf n (← j.getObjValAs? Nat "seed")
  let h ← j.getObjValAs? Int "hit"
  let hit ← if h == -1 then pure none else pure (some (← signedNat h))
  return ⟨(u,v),row,depth,parent,seed,hit⟩

structure Accepted where
  n : Nat
  sigma : Sigma
  table : Fin n → Row n
  roots : List (Fin n)
  idx : Pair → Option (Fin n)
  checked : checkIndexed sigma table roots idx = true

def decode (input expectedSource literal : String) : Except String Accepted := do
  let j ← Json.parse input
  require ((← j.getObjValAs? String "schema") == "psc-indexed-renewal-projection-v1") "wrong projection schema"
  require ((← j.getObjValAs? String "source") == expectedSource) "wrong producing source"
  require ((← j.getObjValAs? String "sigma") == literal) "wrong literal sigma"
  let imgs ← (literal.splitOn "/").mapM word
  require (imgs.length == 3 && imgs.all (fun x => !x.isEmpty)) "bad sigma"
  let s : Sigma := fun a => imgs[a.val]?.getD []
  let raw ← j.getObjValAs? (Array Json) "states"
  let n := raw.size
  let rs ← raw.toList.mapM (decodeRow n)
  let a := rs.toArray
  require (a.size == n) "row count mismatch"
  let t : Fin n → Row n := fun i => a[i.val]?.getD ⟨([],[]),[],0,none,i,none⟩
  let roots ← (← j.getObjValAs? (List Nat) "roots").mapM (indexOf n)
  let mut inv : Std.HashMap String (Fin n) := {}
  for i in List.finRange n do
    inv := inv.insert (key (t i).value) i
  let idx : Pair → Option (Fin n) := fun p => inv[key p]?
  if h : checkIndexed s t roots idx = true then return ⟨n,s,t,roots,idx,h⟩
  else throw "indexed native row, ancestry or rank refusal"

theorem Accepted.exact (a : Accepted) :
    carrier (entries a.table) = Psc.Descendants.bpaStatesNC a.sigma :=
  checked_exact a.sigma a.table a.roots a.idx a.checked
#print axioms Accepted.exact

def main (args : List String) : IO UInt32 := do
  let [file,source,literal,mode] := args | throw (IO.userError "file source sigma accept/refuse")
  let input ← IO.FS.readFile file
  match decode input source literal with
  | .error e =>
    if mode != "refuse" then throw (IO.userError e)
    IO.println s!"REFUSE {file}: {e}"
  | .ok a =>
    if mode != "accept" then throw (IO.userError "corrupt projection accepted")
    let rows := (List.finRange a.n).map a.table
    let edges := (rows.map fun r => r.children.length).sum
    let cuts := (rows.map fun r => r.children.length - 1).sum
    let depth := (rows.map Row.depth).foldl max 0
    let hit := (rows.map fun r => r.hit.getD 0).foldl max 0
    let nonproductive := (rows.filter fun r => r.hit.isNone).length
    let longest := (rows.map fun r => r.value.1.length).foldl max 0
    IO.println s!"ACCEPT {literal} states={a.n} edges={edges} cuts={cuts} depth={depth} hit={hit} length={longest} nonproductive={nonproductive}"
  return 0
