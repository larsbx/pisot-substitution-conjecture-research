import Proof

namespace Renewal64.Elf
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/- Basic block semantics for the two callers. Error-object copies are framed
   out. The two displacement bytes differ between builds for two exits. The
   ELF checker also resolves direct CALLs and branch destinations. -/

def capBlock (bs : Bytes) (x : Exit) (cap : Int64) : Option Bool :=
  match bs with
  | 0x0f::0xb6::0x8c::0x24::0x30::5::0::0:: 0x48::0x8b::0x94::0x24::0x28::5::0::0::
     0x48::0x8b::0xb4::0x24::0x20::5::0::0:: 0x48::0x8b::0xbc::0x24::0x18::5::0::0::
     0x4c::0x8b::0x84::0x24::0x10::5::0::0:: 0x48::0x8b::0x84::0x24::8::5::0::0::
     0x44::0x0f::0xb6::0x8c::0x24::0::5::0::0:: 0x4d::0x89::6:: 0x49::0x89::0x7e::8::
     0x49::0x89::0x76::0x10:: 0x49::0x89::0x56::0x18:: 0x41::0x88::0x4e::0x20::
     0x45::0x84::0xc9:: 0x0f::0x85::0xb1::0xfe::0xff::0xff:: 0x4c::0x39::0xe0::0x7e::0x76::[] =>
    x.observe.map fun out =>
      match out with
      | none => false
      | some v => decide (v.toInt ≤ cap.toInt)
  | _ => none

def sumBlock (bs : Bytes) (prev rbp r15 : Int64) : Option Bool :=
  match bs with
  | 0x48::0x8b::0x94::0x24::0xa0::2::0::0:: 0x4c::0x89::0xf8:: 0x48::0x29::0xe8::
     0x48::0x39::0xc2:: 0x0f::0x9f::0xc1:: 0x48::0xff::0xc0:: 0x48::0x39::0xc2:: 0x0f::0x9c::0xc0::
     0x48::0x85::0xed:: 0x0f::0x98::0xc2:: 0x41::0x0f::0x9f::0xc5::
     0x20::0xc2:: 0x41::0x20::0xcd:: 0x41::8::0xd5:: 0x41::0x80::0xfd::1:: 0x75::0x36::[] =>
    let rdx := prev
    let rax := r15 - rbp
    let cl := decide (rdx.toInt > rax.toInt)
    let al := decide (rdx.toInt < (rax+1).toInt)
    let dl := decide (rbp.toInt < 0)
    let r13b := decide (rbp.toInt > 0)
    some ((r13b && cl) || (dl && al))
  | _ => none

def commitBlock (bs : Bytes) (r13b : Bool) (prev rbp cap : Int64) :
    Option (Option (Int × Bool)) :=
  match bs with
  | 0x45::0x84::0xed:: 0x0f::0x85::_::_::0::0:: 0x48::0x8b::0x8c::0x24::0xa0::2::0::0::
     0x48::1::0xe9:: 0x48::0x89::0x8c::0x24::0xa0::2::0::0:: 0x4c::0x39::0xe1:: 0x0f::0x8e::0xff::0xfc::0xff::0xff::[] =>
    some ((if r13b then none else some (prev+rbp)).map fun rcx =>
      (rcx.toInt, decide (rcx.toInt ≤ cap.toInt)))
  | _ => none

def rowBlock (tag arithmetic commit : Bytes) (x : Exit) (prev cap : Int64) :
    Option (Option (Int × Bool)) :=
  match tag with
  | 0x0f::0xb6::0x84::0x24::0xf8::4::0::0:: 0x48::0x8b::0x8c::0x24::0xf0::4::0::0::
     0x48::0x8b::0x94::0x24::0xe8::4::0::0:: 0x48::0x8b::0xb4::0x24::0xe0::4::0::0::
     0x48::0x8b::0xbc::0x24::0xd8::4::0::0:: 0x48::0x8b::0xac::0x24::0xd0::4::0::0::
     0x44::0x0f::0xb6::0x84::0x24::0xc8::4::0::0:: 0x4c::0x8b::0x8c::0x24::0x50::11::0::0::
     0x49::0x89::0x39:: 0x49::0x89::0x71::8:: 0x49::0x89::0x51::0x10:: 0x49::0x89::0x49::0x18::
     0x41::0x88::0x41::0x20:: 0x41::0x80::0xf8::1:: 0x0f::0x84::_::_::0::0::[] =>
    match x.observe with
    | none => none
    | some none => some none
    | some (some bits) =>
      let term := Int64.ofBitVec bits
      (sumBlock arithmetic prev term (Int64.ofInt 9223372036854775807)).bind fun flag =>
        commitBlock commit flag prev term cap
  | _ => none

def compiledCap (i : Build) (l m e : Int64) :=
  capBlock (match i with | .first => first1 | .second => first2)
    (interpret (image i) l.toBitVec m.toBitVec) e

def compiledRow (i : Build) (prev row cap : Int64) :=
  let x := interpret (image i) (2:Int64).toBitVec row.toBitVec
  match i with
  | .first => rowBlock second1 check1 finish1 x prev cap
  | .second => rowBlock second2 check2 finish2 x prev cap

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem cap_bytes (i : Build) (l m e : Int64) (hl : 0 ≤ l.toInt) (hm : 0 ≤ m.toInt) :
    compiledCap i l m e = some true ↔ l.toInt * m.toInt ≤ e.toInt := by
  rw [← firstGate_iff i l m e hl hm]
  cases i <;> rfl

theorem row_bytes (i : Build) (prev row cap : Int64) :
    compiledRow i prev row cap = secondGate i prev row cap := by
  unfold compiledRow secondGate
  generalize interpret _ _ _ = x
  cases i <;> cases x with
  | unsupported => rfl
  | ret flag bits => cases flag <;> rfl

theorem compiled_prefix (i : Build) {s l e m prev row : Nat} (h : Budget s l e m)
    (hp : prev ≤ e) (hr : row ≤ l*m) :
    compiledRow i (Int64.ofInt prev) (Int64.ofInt row) (Int64.ofInt e) =
    some (some ((prev:Int)+2*row, decide (prev+2*row ≤ e))) := by
  rw [row_bytes, prefix_exact i h hp hr]

end Renewal64.Elf
#print axioms Renewal64.Elf.cap_bytes
#print axioms Renewal64.Elf.row_bytes
#print axioms Renewal64.Elf.compiled_prefix
