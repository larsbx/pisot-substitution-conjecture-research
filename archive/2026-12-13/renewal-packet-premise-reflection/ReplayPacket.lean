import RootCertificate
import DecodeRenewal
open Lean Psc.Incidence Psc.OccurrenceTransport Psc.RenewalPacketBound
open Psc.RenewalPacketReflection

private def require (x : Bool) (msg : String) : Except String Unit :=
  if x then pure () else throw msg

private def letter (n : Nat) : Except String (Fin 3) :=
  if h : n < 3 then pure ⟨n,h⟩ else throw "invalid letter"

private def triple (j : Json) : Except String (Fin 3 → Int) := do
  let [a,b,c] ← fromJson? (α := List Int) j | throw "invalid triple"
  return ![a,b,c]

private def packet (j : Json) : Except String Packet := do
  let [a,b,d] := (← j.getArr?).toList | throw "invalid packet"
  return ⟨← letter (← fromJson? a), ← letter (← fromJson? b), ← triple d⟩

private def poly (c : Fin 3 → Int) (x : Rat) : Rat :=
  x^3 + c 2*x^2 + c 1*x + c 0

private def bracket (c : Fin 3 → Int) : Nat → Rat → Rat → Rat × Rat
  | 0, lo, hi => (lo,hi)
  | n+1, lo, hi =>
    let mid := (lo+hi)/2
    if poly c mid < 0 then bracket c n mid hi else bracket c n lo mid

structure AcceptedProjection where
  s : Sigma
  ell : Fin 3 → Fin 3 → Int
  c : Fin 3 → Int
  lo : Rat
  hi : Rat
  ps : List Packet
  rank : Packet → Nat
  K : Nat
  bracketCheck : 1 ≤ lo ∧ lo ≤ hi ∧ poly c lo ≤ 0 ∧ 0 ≤ poly c hi
  positiveCheck : ∀ a, sign (ell a 0) (ell a 1) (ell a 2) lo hi = some 1
  scalingCheck : ∀ a i, ((s a).map fun b => ell b i).sum = mulBetaCoeffs c (ell a) i
  coverCheck : check s (classify ell lo hi) ps rank = true
  primitive : primitiveCheck s K = true

def replay (j : Json) : Except String AcceptedProjection := do
  let ws ← (← j.getObjValAs? (List (List Nat)) "sigma").mapM (fun w => w.mapM letter)
  require (ws.length == 3 && ws.all (fun w => !w.isEmpty)) "invalid substitution"
  let s : Sigma := fun a => ws[a.val]?.getD []
  let c ← triple (← j.getObjVal? "chi")
  let [u,v,w] ← (← j.getObjValAs? (List Json) "lengths").mapM triple | throw "invalid lengths"
  let ell : Fin 3 → Fin 3 → Int := ![u,v,w]
  let m := imageBound s
  let (lo,hi) := bracket c 80 1 (m+1)
  require (decide (1 ≤ lo ∧ lo < hi ∧ poly c lo < 0 ∧ 0 ≤ poly c hi)) "invalid bracket"
  for a in List.finRange 3 do
    require (sign (ell a 0) (ell a 1) (ell a 2) lo hi == some 1) "nonpositive length"
    let f := ell a
    let target : Fin 3 → Int := ![-c 0*f 2, f 0-c 1*f 2, f 1-c 2*f 2]
    for k in List.finRange 3 do
      require (((s a).map (fun b => ell b k)).sum == target k) "invalid scaling"
  let ps ← (← j.getObjValAs? (List Json) "states").mapM packet
  let rs ← j.getObjValAs? (List Nat) "ranks"
  require (ps.length == rs.length && ps.toFinset.card == ps.length) "duplicate or misaligned packets"
  let pairs := ps.zip rs
  let rank := fun p => ((pairs.find? fun r => decide (r.1 = p)).map Prod.snd).getD 0
  let K ← j.getObjValAs? Nat "K"
  require (primitiveCheck s K) "invalid primitive exponent"
  let L := lengthBudget s K ps.toFinset rank
  require ((← j.getObjValAs? Nat "D") == packetDepth ps.toFinset rank &&
    (← j.getObjValAs? Nat "m") == m && (← j.getObjValAs? Nat "L") == L) "invalid budget"
  if hb : 1 ≤ lo ∧ lo ≤ hi ∧ poly c lo ≤ 0 ∧ 0 ≤ poly c hi then
    if hp : ∀ a, sign (ell a 0) (ell a 1) (ell a 2) lo hi = some 1 then
      if hs : ∀ a i, ((s a).map fun b => ell b i).sum = mulBetaCoeffs c (ell a) i then
        if hc : check s (classify ell lo hi) ps rank = true then
          if hk : primitiveCheck s K = true then
            return ⟨s,ell,c,lo,hi,ps,rank,K,hb,hp,hs,hc,hk⟩
          else throw "invalid primitive exponent"
        else throw "invalid complete cover"
      else throw "invalid scaling"
    else throw "invalid positive length"
  else throw "invalid root bracket"

open Psc.Descendants Psc.OccurrenceNewborn Psc.RenewalEnumeration

theorem AcceptedProjection.length_sound (a : AcceptedProjection)
    (U : WordPair) (hu : U ∈ bpaStatesNC a.s) :
    U.1.length ≤ lengthBudget a.s a.K a.ps.toFinset a.rank ∧
    U.2.length ≤ lengthBudget a.s a.K a.ps.toFinset a.rank := by
  have hl : cubic a.c a.lo ≤ 0 := by
    unfold cubic
    have h := a.bracketCheck.2.2.1
    unfold poly at h
    exact_mod_cast h
  have hh : 0 ≤ cubic a.c a.hi := by
    unfold cubic
    have h := a.bracketCheck.2.2.2
    unfold poly at h
    exact_mod_cast h
  exact finite_certificate_length a.s a.ps a.rank a.ell a.c a.lo a.hi a.K
    a.bracketCheck.1 a.bracketCheck.2.1 hl hh a.positiveCheck a.scalingCheck
    a.coverCheck a.primitive U hu

theorem AcceptedProjection.enumeration_sound (a : AcceptedProjection)
    :
    let L := lengthBudget a.s a.K a.ps.toFinset a.rank
    ∃ A, scan a.s (wordCount L * wordCount L - 6) seeds = some A ∧
      (↑A : Set WordPair) = bpaStatesNC a.s := by
  have hl : cubic a.c a.lo ≤ 0 := by
    unfold cubic
    have h := a.bracketCheck.2.2.1
    unfold poly at h
    exact_mod_cast h
  have hh : 0 ≤ cubic a.c a.hi := by
    unfold cubic
    have h := a.bracketCheck.2.2.2
    unfold poly at h
    exact_mod_cast h
  exact finite_certificate_enumeration a.s a.ps a.rank a.ell a.c a.lo a.hi a.K
    a.bracketCheck.1 a.bracketCheck.2.1 hl hh a.positiveCheck a.scalingCheck
    a.coverCheck a.primitive

theorem AcceptedProjection.selected_hit_sound (a : AcceptedProjection)
    (U : WordPair) (hu : U ∈ bpaStatesNC a.s) :
    let L := lengthBudget a.s a.K a.ps.toFinset a.rank
    ∃ q : WordPair, q.1 = q.2 ∧ ∃ k ≤ wordCount L * wordCount L - 1,
      Psc.RenewalReflection.PathN a.s k U q := by
  have hl : cubic a.c a.lo ≤ 0 := by
    unfold cubic
    have h := a.bracketCheck.2.2.1
    unfold poly at h
    exact_mod_cast h
  have hh : 0 ≤ cubic a.c a.hi := by
    unfold cubic
    have h := a.bracketCheck.2.2.2
    unfold poly at h
    exact_mod_cast h
  exact finite_certificate_selected_hit a.s a.ps a.rank a.ell a.c a.lo a.hi a.K
    a.bracketCheck.1 a.bracketCheck.2.1 hl hh a.positiveCheck a.scalingCheck
    a.coverCheck a.primitive U hu

#print axioms AcceptedProjection.length_sound
#print axioms AcceptedProjection.enumeration_sound
#print axioms AcceptedProjection.selected_hit_sound

def main (args : List String) : IO UInt32 := do
  for path in args do
    let j ← IO.FS.readFile path
    match Json.parse j >>= replay with
    | .ok a => IO.println s!"ACCEPT {path} {lengthBudget a.s a.K a.ps.toFinset a.rank}"
    | .error e => IO.println s!"REFUSE {path}: {e}"
  return 0
