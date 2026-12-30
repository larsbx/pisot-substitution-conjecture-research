import Guard

namespace Renewal64.Elf

/- Restricted x86-64 interpreter. The input is a suffix of the literal function bytes.
   Only live registers, conditions and output slots are retained. Stack, result
   pointer and other stores are framed out. CALL requires normal return preserving
   R14. Unsupported paths have a separate observation from a checked refusal. -/
structure Reg where
  si : W
  dx : W
  r14 : W := 0
  di : W := 0
  ax : W := 0
  cx : W := 0
  sf : Bool := false
  tag : Nat := 0
  slot : W := 0

abbrev Bytes := List UInt8

def step (fuel : Nat) (code : Bytes) (s : Reg) : Exit :=
  match fuel with
  | 0 => .unsupported
  | n+1 =>
    match code with
    | 0x41::0x56::0x53::0x50::t => step n t s -- saves
    | 0xb9::0::0::0::0::t => step n t {s with cx := 0}
    | 0x48::0x89::0xfb::t => step n t s -- save result pointer
    | 0x31::0xff::t => step n t {s with di := 0}
    | 0x48::0x85::0xf6::0x74::d::t =>
      if s.si = 0 then step n (t.drop d.toNat) s else step n t s
    | 0x49::0x89::0xd6::t => step n t {s with r14 := s.dx}
    | 0x4d::0x85::0xf6::0x74::d::t =>
      if s.r14 = 0 then step n (t.drop d.toNat) s else step n t s
    | 0x48::0xb9::255::255::255::255::255::255::255::127::t =>
      step n t {s with cx := 0x7fffffffffffffff}
    | 0x4c::0x89::0xf2::t => step n t {s with dx := s.r14}
    | 0x48::0x31::0xf2::t => step n t {s with dx := s.dx ^^^ s.si, sf := (s.dx ^^^ s.si).msb}
    | 0x4c::0x89::0xf7::t => step n t {s with di := s.r14}
    | 0x48::0x8d::0x41::1::t => step n t {s with ax := s.cx + 1}
    | 0x48::0x0f::0x49::0xc1::t => step n t {s with ax := if s.sf then s.ax else s.cx}
    | 0x48::0x89::0xf1::t => step n t {s with cx := s.si}
    | 0x48::0xf7::0xd9::t => step n t {s with cx := -s.cx, sf := (-s.cx).msb}
    | 0x48::0x0f::0x48::0xce::t => step n t {s with cx := if s.sf then s.si else s.cx}
    | 0x48::0xf7::0xdf::t => step n t {s with di := -s.di, sf := (-s.di).msb}
    | 0x48::0x89::0xc2::t => step n t {s with dx := s.ax}
    | 0x49::0x0f::0x48::0xfe::t => step n t {s with di := if s.sf then s.r14 else s.di}
    | 0x48::0x09::0xfa::t => step n t {s with dx := s.dx ||| s.di}
    | 0x48::0xc1::0xea::32::0x74::d::t =>
      let r := {s with dx := s.dx >>> 32}
      if r.dx = 0 then step n (t.drop d.toNat) r else step n t r
    | 0x31::0xd2::0x48::0xf7::0xf7::t => -- clear high half before DIV
      if s.di = 0 then .unsupported
      else step n t {s with ax := s.ax / s.di, dx := s.ax % s.di}
    | 0x4c::0x0f::0xaf::0xf6::t => step n t {s with r14 := s.r14 * s.si}
    | 0x48::0x39::0xc1::0x76::d::t =>
      if s.cx ≤ s.ax then step n (t.drop d.toNat) s else step n t s
    | 0xe8::_::_::_::_::t => step n t s -- error helper, only R14 and RBX live
    | 0xb1::1::t => step n t {s with cx := 1} -- CL only
    | 0xeb::d::t => step n (t.drop d.toNat) s
    | 0x31::0xc9::t => step n t {s with cx := 0}
    | 0x88::0x53::0x30::t => step n t s
    | 0x48::0x8d::0x35::_::_::_::_::t => step n t s
    | 0x48::0xba::0::0::0::0::0::0::0::32::t => step n t s
    | 0x48::0x89::0x43::0x28::t => step n t s
    | 0x48::0x89::0xd8::t => step n t s
    | 0x48::0x89::0x53::0x20::t => step n t s
    | 0x48::0x89::0x73::0x10::t => step n t s
    | 0x48::0x89::0x7b::8::t => step n t {s with slot := s.di}
    | 0x88::0x0b::t => step n t {s with tag := s.cx.toNat % 256}
    | 0x48::0xc7::0x43::24::39::0::0::0::t => step n t s
    | [0x48,0x83,0xc4,8,0x5b,0x41,0x5e,0xc3] =>
      if s.tag = 0 then .ret false s.slot else if s.tag = 1 then .ret true s.slot else .unsupported
    | _ => .unsupported

def interpret (code : Bytes) (a b : W) := step 48 code {si := a, dx := b}
end Renewal64.Elf
