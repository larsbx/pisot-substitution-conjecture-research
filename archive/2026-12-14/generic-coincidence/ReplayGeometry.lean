import GeometryChecks
import Lean.Data.Json.Parser

open Lean Psc.GenericReflection

def need {α : Type} (o : Option α) (err : String) : Except String α :=
  match o with | some a => .ok a | none => .error err

def arity (j : Json) (n : Nat) : Except String (Array Json) := do
  let xs ← j.getArr?
  if xs.size == n then return xs else throw "wrong record arity"

def rat (j : Json) : Except String Rat := do
  let s ← j.getStr?
  match s.splitOn "/" with
  | [n] => return (← need n.toInt? "bad numerator" : Int)
  | [n,d] =>
    let a ← need n.toInt? "bad numerator"
    let b ← need d.toNat? "bad denominator"
    if b == 0 then throw "zero denominator"
    return (a : Rat) / (b : Rat)
  | _ => throw "bad rational"

def poly (j : Json) : Except String Poly := do
  return (← (← j.getArr?).mapM rat).toList

def packet (j : Json) : Except String Packet := do
  let xs ← arity j 3
  return ⟨← xs[0]!.getNat?,← xs[1]!.getNat?,(← (← xs[2]!.getArr?).mapM Json.getInt?).toList⟩

def edge (j : Json) : Except String Edge := do
  let xs ← arity j 3
  return ⟨← xs[0]!.getNat?,← xs[1]!.getNat?,← xs[2]!.getNat?⟩

def loss (j : Json) : Except String (Option (Nat × Nat)) := do
  let xs ← arity j 2
  if (← xs[0]!.getInt?) == -1 && (← xs[1]!.getInt?) == -1 then return none
  return some (← xs[0]!.getNat?,← xs[1]!.getNat?)

def row (j : Json) (index : Nat) : Except String Row := do
  let xs ← arity j 9
  if (← xs[0]!.getNat?) != index then throw "row index/order"
  let p := Json.arr #[xs[1]!,xs[2]!,xs[3]!]
  let r ← xs[8]!.getInt?
  let sel ← if r == -1 then pure none else do
    let k ← xs[8]!.getNat?
    pure (some k)
  return ⟨← packet p, ← poly xs[4]!, (← (← xs[5]!.getArr?).mapM edge).toList,
    ← loss xs[6]!, ← xs[7]!.getNat?, sel⟩

def decode (field summary : Json) (records : Array Json) : Except String Input := do
  let f ← arity field 6
  let s ← arity summary 5
  let ctx : Context := ⟨⟨← poly f[0]!, ← rat f[1]!, ← rat f[2]!⟩,
    ← (← f[3]!.getArr?).mapM (fun w => do return (← (← w.getArr?).mapM Json.getNat?).toList),
    ← (← f[4]!.getArr?).mapM poly⟩
  let seeds ← (← f[5]!.getArr?).mapM packet
  if (← s[0]!.getNat?) != seeds.size || (← s[1]!.getNat?) != records.size then throw "record count"
  let rows ← (Array.range records.size).mapM (fun i => row records[i]! i)
  let num ← s[3]!.getNat?
  let den ← s[4]!.getNat?
  return ⟨ctx,seeds.toList,rows,← s[2]!.getNat?, (num : Rat), (den : Rat)⟩

structure Record where
  tag : String
  name : String
  payload : Json

def records (log : String) : Except String (List Record) := do
  let mut out := []
  for line in log.splitOn "\n" do
    if line.startsWith "FIELD|" || line.startsWith "CASE|" || line.startsWith "ROW|" then
      match line.splitOn "|" with
      | [tag,name,body] => out := ⟨tag,name,← Json.parse body⟩ :: out
      | _ => throw "malformed envelope"
  return out.reverse

def caseData (rs : List Record) (name : String) : Except String Input := do
  let fs := rs.filter (fun r => r.name == name && r.tag == "FIELD")
  let cs := rs.filter (fun r => r.name == name && r.tag == "CASE")
  let rows := rs.filter (fun r => r.name == name && r.tag == "ROW")
  match fs,cs with
  | [f],[s] => decode f.payload s.payload (rows.map Record.payload).toArray
  | _,_ => throw "missing/duplicate field or summary"

def check (log : String) : IO Unit := do
  let rs ← IO.ofExcept (records log)
  let names := ["2","3","4","5","10","nonunit"]
  unless rs.all (fun r => names.contains r.name) do throw (IO.userError "unknown case")
  for name in names do
    let a ← IO.ofExcept (caseData rs name)
    unless inputOK a do throw (IO.userError ("geometry refusal " ++ name))
    IO.println s!"LEAN GEOMETRY {name} {a.rows.size}"
  let a ← IO.ofExcept (caseData rs "2")
  let r := a.rows[0]!
  let badRoot := {a with ctx := {a.ctx with field := {a.ctx.field with lo := 3, hi := 4}}}
  let badMod := {a with ctx := {a.ctx with field := {a.ctx.field with modulus := [1,1]}}}
  let badLength := {a with ctx := {a.ctx with lengths := a.ctx.lengths.set! 0 [7]}}
  let badDelta := {a with rows := a.rows.set! 0 {r with packet := {r.packet with delta := [100,0]}}}
  let badMass := {a with rows := a.rows.set! 0 {r with mass := [99]}}
  let badLoss := {a with rows := a.rows.set! 0 {r with loss := some (99,99)}}
  let badEdge := {a with rows := a.rows.set! 0 {r with edges := [⟨0,0,0⟩]}}
  let badSeed := {a with seeds := ⟨0,0,[100,100]⟩ :: a.seeds}
  let badBlock := {a with num := 1, den := 1000000}
  for bad in [badRoot,badMod,badLength,badDelta,badMass,badLoss,badEdge,badSeed,badBlock] do
    if inputOK bad then throw (IO.userError "forged geometry accepted")
  IO.println "LEAN GEOMETRY REFUSALS 9"

def main (args : List String) : IO Unit := do
  match args with
  | [path] => check (← IO.FS.readFile path)
  | _ => throw (IO.userError "one Mojo log path required")
