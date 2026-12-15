import GenericExact
import CoreRank

namespace Psc.GenericReflection
open Psc.GenericCoincidence

/-- Executable finite certificate consumer shared by the direct reader and
the mathematical proof module. All polynomial coefficients and signed
coordinates are unbounded Lean integers/rationals. -/
abbrev Poly := List Rat


def addP : Poly → Poly → Poly
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q => (a+b)::addP p q


def scaleP (a : Rat) (p : Poly) : Poly := p.map (a * ·)

def subP (p q : Poly) : Poly := addP p (scaleP (-1) q)


def mulP : Poly → Poly → Poly
  | [], _ => []
  | a::p, q => addP (scaleP a q) (0::mulP p q)


def zeroP (p : Poly) : Bool := p.all (· == 0)


/-- A division candidate is not trusted. checkedRem verifies the complete
unreduced identity before using the candidate as a remainder. -/
def divideCandidate (f : Poly) (fuel : Nat) (p q : Poly) : Poly × Poly :=
  match fuel with
  | 0 => (q,p)
  | k+1 =>
    if p.length < f.length || f.isEmpty then (q,p)
    else
      let c := p.getLastD 0
      let shift := p.length - f.length
      let term := List.replicate shift 0 ++ [c]
      let r := (subP p (mulP term f)).take (p.length-1)
      divideCandidate f k r (addP q term)


def checkedRem (f p : Poly) : Option Poly :=
  if p.length < f.length then some p
  else
    let qr := divideCandidate f p.length p []
    if zeroP (subP p (addP (mulP qr.1 f) qr.2)) then some qr.2 else none


structure FieldInput where
  modulus : Poly
  lo : Rat
  hi : Rat
  deriving Inhabited


def evalQ (x : Rat) : Poly → Rat
  | [] => 0
  | a::p => a+x*evalQ x p


def fieldOK (f : FieldInput) : Bool :=
  decide (1 < f.lo ∧ f.lo ≤ f.hi ∧ 2 ≤ f.modulus.length ∧ f.modulus.getLastD 0 = 1 ∧
    ((evalQ f.lo f.modulus ≤ 0 ∧ 0 ≤ evalQ f.hi f.modulus) ∨
     (evalQ f.hi f.modulus ≤ 0 ∧ 0 ≤ evalQ f.lo f.modulus)))


def signAt (f : FieldInput) (p : Poly) : Option Int :=
  match checkedRem f.modulus p with
  | none => none
  | some r => if zeroP r then some 0 else sign f.lo f.hi r


def eqAt (f : FieldInput) (p q : Poly) : Bool := signAt f (subP p q) == some 0


def sumP (ps : List Poly) : Poly := ps.foldr addP []

def minP (f : FieldInput) (p q : Poly) : Option Poly :=
  match signAt f (subP p q) with
  | none => none
  | some s => some (if s = 1 then q else p)


def maxP (f : FieldInput) (p q : Poly) : Option Poly :=
  match signAt f (subP p q) with
  | none => none
  | some s => some (if s = 1 then p else q)


structure Packet where
  top : Nat
  bottom : Nat
  delta : List Int
  deriving BEq, DecidableEq, Inhabited


structure Context where
  field : FieldInput
  words : Array (List Nat)
  lengths : Array Poly
  deriving Inhabited


def lenP (c : Context) (a : Nat) : Poly := c.lengths[a]?.getD []

def wordP (c : Context) (w : List Nat) : Poly := sumP (w.map (lenP c))

def shiftP (c : Context) (p : Packet) : Poly :=
  sumP ((List.range c.lengths.size).map (fun k => scaleP ((p.delta[k]?.getD 0 : Int) : Rat) (lenP c k)))


def valid (c : Context) (p : Packet) : Bool :=
  decide (p.top < c.words.size ∧ p.bottom < c.words.size ∧ p.delta.length = c.words.size)


def diagonal (p : Packet) : Bool := p.top == p.bottom && p.delta.all (· == 0)


def contextOK (c : Context) : Bool :=
  fieldOK c.field && decide (0 < c.words.size ∧ c.words.size = c.lengths.size) &&
  (List.range c.words.size).all (fun a =>
    let w := c.words[a]?.getD []
    !w.isEmpty && w.all (· < c.words.size) &&
    signAt c.field (lenP c a) == some 1 &&
    eqAt c.field (wordP c w) (0::lenP c a))


def massP (c : Context) (p : Packet) : Option Poly :=
  let w := shiftP c p
  match minP c.field (lenP c p.top) (addP w (lenP c p.bottom)), maxP c.field [] w with
  | some r, some l => maxP c.field [] (subP r l)
  | _, _ => none


def positiveMass (c : Context) (p : Packet) : Option (Option Poly) :=
  match massP c p with
  | none => none
  | some h =>
    match signAt c.field h with
    | none => none
    | some v => if v == 1 then some (some h)
                else if v == 0 then some none else none


/-- Literal child: do not identify different positions even when their
labels or shifts agree. Recount signed Parikh coordinates from the words. -/
def child (c : Context) (p : Packet) (i j : Nat) : Packet :=
  let u := c.words[p.top]?.getD []
  let v := c.words[p.bottom]?.getD []
  ⟨u[i]?.getD 0, v[j]?.getD 0,
    (List.range c.words.size).map (fun z =>
      ((List.range c.words.size).map (fun k =>
        p.delta[k]?.getD 0 * ((c.words[k]?.getD []).count z : Int))).sum +
      ((v.take j).count z : Int) - ((u.take i).count z : Int))⟩


def offsetOK (c : Context) (p : Packet) (i j : Nat) : Bool :=
  let u := (c.words[p.top]?.getD []).take i
  let v := (c.words[p.bottom]?.getD []).take j
  eqAt c.field (shiftP c (child c p i j)) (subP (addP (0::shiftP c p) (wordP c v)) (wordP c u))


structure Edge where
  target : Nat
  i : Nat
  j : Nat
  deriving BEq, DecidableEq, Inhabited


structure Row where
  packet : Packet
  mass : Poly
  edges : List Edge
  loss : Option (Nat × Nat)
  rank : Nat
  selected : Option Nat
  deriving Inhabited


def pairs (c : Context) (p : Packet) : List (Nat × Nat) :=
  Psc.GenericRank.occurrenceRows (c.words[p.top]?.getD []) (c.words[p.bottom]?.getD [])


def atPair (r : Row) (ij : Nat × Nat) : List Edge :=
  r.edges.filter (fun e => e.i == ij.1 && e.j == ij.2)


/-- A boundary or diagonal pair cannot manufacture a retained edge. A
strict positive pair must have exactly one indexed occurrence, with the
regenerated packet at its target. -/
def pairOK (c : Context) (rows : Array Row) (r : Row) (ij : Nat × Nat) : Bool :=
  let p := child c r.packet ij.1 ij.2
  offsetOK c r.packet ij.1 ij.2 &&
  match positiveMass c p with
  | none => false
  | some none => (atPair r ij).isEmpty && r.loss != some ij
  | some (some _) =>
    if diagonal p then (atPair r ij).isEmpty && r.loss.isSome
    else
      match atPair r ij with
      | [e] => decide (rows[e.target]?.map Row.packet = some p) && r.loss != some ij
      | _ => false


def subdivisionOK (c : Context) (r : Row) : Bool :=
  match (pairs c r.packet).mapM (fun ij => massP c (child c r.packet ij.1 ij.2)) with
  | none => false
  | some ms => eqAt c.field (sumP ms) (0::r.mass)


def rowOK (c : Context) (rows : Array Row) (r : Row) : Bool :=
  valid c r.packet && !diagonal r.packet &&
  (match positiveMass c r.packet with
   | some (some m) => eqAt c.field r.mass m
   | _ => false) &&
  (pairs c r.packet).all (pairOK c rows r) &&
  r.edges.all (fun e => (pairs c r.packet).contains (e.i,e.j)) &&
  (match r.loss with | none => true | some ij => (pairs c r.packet).contains ij) &&
  subdivisionOK c r


def pget (v : Array Poly) (i : Nat) : Poly := v[i]?.getD []


/-- The weighted row action counts every original occurrence, including
multiple edges to the same target. -/
def retained (rows : Array Row) : Nat → Array Poly
  | 0 => rows.map Row.mass
  | n+1 =>
    let v := retained rows n
    rows.map (fun r => sumP (r.edges.map (fun e => pget v e.target)))


def shiftN (p : Poly) : Nat → Poly
  | 0 => p
  | n+1 => 0::shiftN p n


def nonnegAt (f : FieldInput) (p : Poly) : Bool :=
  let s := signAt f p
  s == some 0 || s == some 1


def blockOK (c : Context) (rows : Array Row) (D : Nat) (num den : Rat) : Bool :=
  decide (0 < D ∧ 0 < num ∧ num < den) &&
  let v := retained rows D
  (List.range rows.size).all (fun i =>
    nonnegAt c.field (subP (scaleP num (shiftN rows[i]!.mass D)) (scaleP den (pget v i))))


structure Input where
  ctx : Context
  seeds : List Packet
  rows : Array Row
  depth : Nat
  num : Rat
  den : Rat
  deriving Inhabited


def rankData (rows : Array Row) : Array Psc.GenericRank.InputRow :=
  rows.map (fun r => ⟨r.edges.toArray.map Edge.target,r.loss.isSome,r.rank,r.selected⟩)


def inputOK (a : Input) : Bool :=
  contextOK a.ctx &&
  a.seeds.all (fun p => a.rows.any (fun r => decide (r.packet = p))) &&
  a.rows.all (fun r => rowOK a.ctx a.rows r && r.rank < a.depth) &&
  Psc.GenericRank.checkInput (rankData a.rows) &&
  blockOK a.ctx a.rows a.depth a.num a.den


end Psc.GenericReflection
