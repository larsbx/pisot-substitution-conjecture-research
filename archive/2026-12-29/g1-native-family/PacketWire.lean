import PacketDecoder
import ProducerBudget

namespace Psc.PacketWire
open Lean Psc.PacketProjection Psc.RenewalPacketReflection Psc.OccurrenceTransport
open Psc.OccurrenceFinite Psc.Descendants Psc.RenewalPacketBound Psc.RenewalFIFO

def candidates : List Packet :=
  Psc.RenewalReflection.seedList.flatMap fun t =>
    (List.finRange t.1.length).flatMap fun i =>
    (List.finRange t.2.length).map fun j => seedPacket t i j

def rootsFor (ps : List Packet) : List Nat :=
  (List.range ps.length).filter fun i => decide (∃ p ∈ candidates, ps[i]? = some p)

def orderedRow (s : Sigma) (ps : List Packet) (p : Packet) : List (List Nat) :=
  (List.finRange (s p.top).length).flatMap fun i =>
  (List.finRange (s p.bottom).length).flatMap fun j =>
    let q := child s p i j
    if q ∈ ps then [[ps.idxOf q,i.val,j.val]] else []

theorem candidates_iff (q : Packet) :
    q ∈ candidates ↔ ∃ t ∈ (seeds : Finset WordPair), ∃ i j, seedPacket t i j = q := by
  simp [candidates,Psc.RenewalReflection.seedList_iff]

theorem root_index (ps : List Packet) (i : Nat) :
    i ∈ rootsFor ps ↔ i < ps.length ∧ ∃ q ∈ candidates, ps[i]? = some q := by
  simp only [rootsFor,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem row_index (s : Sigma) (ps : List Packet) (p : Packet) (e : List Nat) :
    e ∈ orderedRow s ps p ↔ ∃ i j, child s p i j ∈ ps ∧
      e = [ps.idxOf (child s p i j),i.val,j.val] := by
  simp only [orderedRow,List.mem_flatMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨i,j,h⟩
    split at h
    · exact ⟨i,j,by assumption,List.mem_singleton.mp h⟩
    · contradiction
  · rintro ⟨i,j,h,rfl⟩
    exact ⟨i,j,by simp [h]⟩

theorem located {ps : List Packet} {q : Packet} (h : q ∈ ps) : ps[ps.idxOf q]? = some q :=
  List.getElem?_idxOf h

/-- The ordered row generator uses membership only after full sign and
closure checking. Thus it never silently discards a strict unknown target. -/
theorem geometry (a : AcceptedProjection) :
    ∃ l : Fin 3 → ℝ, RankedCover a.s l a.ps.toFinset a.rank ∧
      (∀ q ∈ candidates, q ∈ a.ps ↔ q.Interior l) ∧
      ∀ p ∈ a.ps, ∀ i j, child a.s p i j ∈ a.ps ↔ (child a.s p i j).Interior l := by
  have hl : cubic a.c a.lo ≤ 0 := by
    have h := a.bracketCheck.2.2.1
    unfold cubic
    exact_mod_cast h
  have hh : 0 ≤ cubic a.c a.hi := by
    have h := a.bracketCheck.2.2.2
    unfold cubic
    exact_mod_cast h
  obtain ⟨x,hxl,hxh,_⟩ := root_exists a.c a.lo a.hi a.bracketCheck.2.1 hl hh
  have h0 : 0 ≤ a.lo := le_trans (by norm_num) a.bracketCheck.1
  let l := fun i => evalCoeffs x (a.ell i)
  have hp : ∀ i, 0 < l i :=
    fun i => (sign_pos_iff _ _ _ x h0 hxl hxh 1 (a.positiveCheck i)).mp rfl
  have hs := classify_sound a.ell a.lo a.hi x h0 hxl hxh hp
  have hc := check_sound _ _ _ _ _ hs a.coverCheck
  have inside : ∀ p ∈ a.ps, p.Interior l := by
    intro p h
    have hrow := List.all_eq_true.mp (Bool.and_eq_true_iff.mp a.coverCheck).2 p h
    simp only [rowCheck,Bool.and_eq_true_iff,beq_iff_eq] at hrow
    exact (hs p true hrow.1.1).mp rfl
  refine ⟨l,hc,?_,?_⟩
  · intro q hq
    refine ⟨inside q,?_⟩
    obtain ⟨t,ht,i,j,rfl⟩ := (candidates_iff q).mp hq
    intro hi
    exact List.mem_toFinset.mp (hc.seedsCovered t ht (markAt _ i) (markAt _ j)
      ((MarkedPair.overlaps_iff l _).mpr hi))
  · intro p h i j
    exact ⟨inside _,fun hi => List.mem_toFinset.mp
      (hc.closed _ (List.mem_toFinset.mpr h) _ ⟨child_step _ _ _ _,hi⟩)⟩

def vec (d : Fin 3 → Int) := [d 0,d 1,d 2]
def encode (a : AcceptedProjection) : String :=
  let states := a.ps.map fun p => Json.arr #[toJson p.top.val,toJson p.bottom.val,toJson (vec p.delta)]
  (Json.mkObj [
    ("D",toJson (packetDepth a.ps.toFinset a.rank)), ("K",toJson a.K),
    ("L",toJson (lengthBudget a.s a.K a.ps.toFinset a.rank)), ("chi",toJson (vec a.c)),
    ("lengths",toJson ((List.finRange 3).map (fun i => vec (a.ell i)))),
    ("m",toJson (imageBound a.s)), ("ranks",toJson (a.ps.map a.rank)),
    ("rows",toJson (a.ps.map (orderedRow a.s a.ps))), ("seed_ids",toJson (rootsFor a.ps)),
    ("sigma",toJson ((List.finRange 3).map fun i => (a.s i).map Fin.val)),
    ("states",toJson states)]).compress ++ "\n"

structure Bound (input : String) where
  a : AcceptedProjection
  exactBytes : input = encode a
  unique : a.ps.Nodup
  power : 0 < a.K ∧ a.K ≤ 100

def decode (input : String) : Except String (Bound input) := do
  let j ← Json.parse input
  let k ← j.getObjValAs? Nat "K"
  if k == 0 || k > 100 then throw "power outside packet format"
  let a ← replay j
  if hu : a.ps.Nodup then
    if hk : 0 < a.K ∧ a.K ≤ 100 then
      if he : input = encode a then return ⟨a,he,hu,hk⟩
      else throw "packet bytes disagree with literal reconstruction"
    else throw "power outside packet format"
  else throw "duplicate packet"

theorem Bound.producer {input : String} (b : Bound input) :
    let L := lengthBudget b.a.s b.a.K b.a.ps.toFinset b.a.rank
    ∃ out, run b.a.s (ProducerBudget.stateCap L) L (ProducerBudget.fuel b.a.s L) initial =
      some out ∧ ∀ p, p ∈ bpaStatesNC b.a.s ↔ p ∈ out.seen ∨ p.swap ∈ out.seen := by
  obtain ⟨out,h,_,_,he,_⟩ := ProducerBudget.complete _ _ b.a.length_sound
  exact ⟨out,h,he⟩
end Psc.PacketWire
