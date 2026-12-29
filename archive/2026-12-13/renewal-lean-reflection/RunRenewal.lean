import DecodeRenewal

open Psc.RenewalReflection in
def main (args : List String) : IO UInt32 := do
  match args with
  | [path, source, literal] =>
    let data ← IO.FS.readFile path
    match decodeChecked data source literal with
    | .error msg => IO.eprintln msg; return 1
    | .ok a =>
      IO.println s!"PSC_RENEWAL_NATIVE_PROJECTION_ACCEPTED states={a.entries.length} productive={a.entries.all fun e => e.hit.isSome}"
      return 0
  | _ => IO.eprintln "usage: DecodeRenewal FILE SOURCE_SHA SIGMA"; return 2
