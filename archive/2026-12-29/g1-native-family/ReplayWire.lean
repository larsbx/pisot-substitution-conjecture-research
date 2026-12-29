import PacketWire
open Psc.PacketWire Psc.RenewalPacketBound

def main (args : List String) : IO UInt32 := do
  let [dir] := args | throw (IO.userError "packet fixture directory required")
  for (name,n,L) in [("trib",31,256),("nonunit",147,131072)] do
    let input ← IO.FS.readFile (dir ++ "/" ++ name ++ ".json")
    match Psc.PacketWire.decode input with
    | .error e => throw (IO.userError s!"{name}: {e}")
    | .ok b =>
      let a := b.a
      if a.ps.length != n || lengthBudget a.s a.K a.ps.toFinset a.rank != L then
        throw (IO.userError "packet result mismatch")
      IO.println s!"ACCEPT PACKET {name} packets={n} L={L} seeds={(rootsFor a.ps).length}"
  for key in ["edge","position","seed","rank","root","field","budget","power","unknown","duplicate"] do
    let input ← IO.FS.readFile (dir ++ "/bad-" ++ key ++ ".json")
    if ["edge","position","seed","unknown"].contains key then
      let .ok _ := (Lean.Json.parse input).bind Psc.PacketProjection.replay
        | throw (IO.userError s!"{key} failed before the full packet check")
    match Psc.PacketWire.decode input with
    | .ok _ => throw (IO.userError s!"accepted corrupt packet: {key}")
    | .error e => IO.println s!"REFUSE PACKET {key}: {e}"
  return 0
