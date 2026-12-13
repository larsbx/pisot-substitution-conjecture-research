import PacketLengthBound
import DecodeRenewal

/-! Executable reflection of the integer primitive-power/rank-maximum/budget
projection of the independent control. It does not check the field signs
or prove the serialized packet-cover premise. -/
open Lean Psc.Incidence Psc.OccurrenceTransport Psc.RenewalPacketBound

private instance : DecidableEq Packet := fun p q =>
  decidable_of_iff (p.top = q.top ∧ p.bottom = q.bottom ∧ ∀ i, p.delta i = q.delta i) (by
    constructor
    · rintro ⟨ht,hb,hd⟩
      cases p with
      | mk a b d =>
        cases q with
        | mk a' b' d' =>
          change a = a' at ht
          change b = b' at hb
          change ∀ i, d i = d' i at hd
          subst a'; subst b'
          have he : d = d' := funext hd
          subst d'
          rfl
    · intro h
      subst q
      simp)

private def require (ok : Bool) (message : String) : Except String Unit :=
  if ok then pure () else throw message

private def letter (n : Nat) : Except String (Fin 3) :=
  if h : n < 3 then pure ⟨n,h⟩ else throw "invalid letter"

private def packet (j : Json) : Except String Packet := do
  let [a,b,d] := (← j.getArr?).toList | throw "invalid packet record"
  let u ← letter (← fromJson? (α := Nat) a)
  let v ← letter (← fromJson? (α := Nat) b)
  let [x,y,z] ← fromJson? (α := List Int) d | throw "invalid integral vector"
  return ⟨u,v,fun i => if i.val = 0 then x else if i.val = 1 then y else z⟩

def checkBudget (j : Json) : Except String (Nat × Nat × Nat × Nat) := do
  let ws ← (← j.getObjValAs? (List (List Nat)) "sigma").mapM (fun w => w.mapM letter)
  require (ws.length == 3 && ws.all (fun w => !w.isEmpty)) "invalid substitution"
  let s : Sigma := fun a => ws[a.val]?.getD []
  let ps ← (← j.getObjValAs? (List Json) "states").mapM packet
  let ranks ← j.getObjValAs? (List Nat) "ranks"
  require (ps.length == ranks.length) "rank count mismatch"
  let C := ps.toFinset
  require (C.card == ps.length) "duplicate packet"
  let pairs := ps.zip ranks
  let rk : Packet → Nat := fun p => ((pairs.find? fun r => decide (r.1 = p)).map Prod.snd).getD 0
  let K ← j.getObjValAs? Nat "K"
  require (primitiveCheck s K) "invalid primitive power"
  let D := packetDepth C rk
  let m := imageBound s
  let L := lengthBudget s K C rk
  require ((← j.getObjValAs? Nat "D") == D) "rank maximum mismatch"
  require ((← j.getObjValAs? Nat "m") == m) "image maximum mismatch"
  require ((← j.getObjValAs? Nat "L") == L) "length budget mismatch"
  return (C.card,D,K,L)

def main (args : List String) : IO UInt32 := do
  let [dir] := args | throw (IO.userError "pass fixture directory")
  for (name,expected) in
      ([("nonunit",(147,6,2,131072)),("trib",(31,4,3,256))] : List (String × Nat × Nat × Nat × Nat)) do
    let data ← IO.FS.readFile (dir ++ "/" ++ name ++ ".json")
    match Json.parse data >>= checkBudget with
    | .error e => throw (IO.userError (name ++ ": " ++ e))
    | .ok actual =>
      if actual != expected then throw (IO.userError (name ++ ": unexpected integer budget"))
      IO.println s!"LEAN-BUDGET {name} {actual}"
  for name in ["false-primitive-power","forged-length-bound"] do
    let data ← IO.FS.readFile (dir ++ "/" ++ name ++ ".json")
    match Json.parse data >>= checkBudget with
    | .error e => IO.println s!"LEAN-REFUSE {name}: {e}"
    | .ok _ => throw (IO.userError ("accepted forged numeric projection " ++ name))
  return 0
