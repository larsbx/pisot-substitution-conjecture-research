import Machine

namespace Renewal64.Elf

abbrev W := BitVec 64

/-- NEG sets SF from the new word. CMOVS restores the input if SF is set. -/
def absReg (x : W) : W := if (-x).msb then x else -x

theorem absReg_spec (x : W) : (absReg x).toNat = x.toInt.natAbs := by
  by_cases h : x = 0
  · subst x; decide +kernel
  have p : 0#64 < x := by
    have : x.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq h')
    exact BitVec.lt_def.mpr (by simpa using Nat.pos_of_ne_zero this)
  have hn := BitVec.toNat_neg_of_pos p
  have u := x.isLt
  unfold absReg
  simp only [BitVec.msb_eq_decide, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond]
  split <;> split <;> omega

/-- XOR sets SF, MOV and LEA preserve it, CMOVNS selects the positive bound. -/
def bound (a b : W) : W :=
  if (b ^^^ a).msb then 0x7fffffffffffffff#64 + 1 else 0x7fffffffffffffff#64

theorem sign (a : Int64) : a.toBitVec.msb = decide (a.toInt < 0) := by
  rw [BitVec.msb_eq_decide, ← Int64.toInt_toBitVec a]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, BitVec.toInt_neg_iff]
  omega

theorem bound_spec (a b : Int64) :
    (bound a.toBitVec b.toBitVec).toNat = (limit a b).toNat := by
  unfold bound limit
  rw [BitVec.msb_xor, sign, sign]
  by_cases h : a.toInt < 0 <;> by_cases k : b.toInt < 0 <;> simp [h,k] <;> decide +kernel

theorem wide (a b : W) : ((bound a b ||| absReg b) >>> 32) ≠ 0 := by
  have h : 9223372036854775807 ≤ (bound a b).toNat := by
    unfold bound; split <;> decide +kernel
  have h' := Nat.le_trans h (Nat.left_le_or (m := (absReg b).toNat))
  intro e
  have t := congrArg BitVec.toNat e
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, Nat.shiftRight_eq_div_pow] at t
  change _ = 0 at t
  omega

theorem safe_div (a b : W) (hb : b ≠ 0) :
    0 < (absReg b).toNat ∧ (bound a b).toNat / (absReg b).toNat < 2^64 := by
  have h : b.toInt ≠ 0 := fun e => hb (BitVec.toInt_inj.mp (show b.toInt = (0#64).toInt from e))
  exact ⟨by rw [absReg_spec]; omega, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (bound a b).isLt⟩

/-- Reject the unmodelled 32-bit leg or a zero divisor explicitly.
    Failure carries the scratch product but only tag 0 publishes a result. -/
inductive Exit where
  | unsupported
  | ret (error : Bool) (bits : W)
  deriving DecidableEq, Repr

def Exit.observe : Exit → Option (Option W)
  | .unsupported => none
  | .ret true _ => some none
  | .ret false v => some (some v)

def productPath (a b : W) : Exit :=
  if ((bound a b ||| absReg b) >>> 32) = 0 then .unsupported
  else if absReg b = 0 then .unsupported
  else
    let q := bound a b / absReg b
    let low := b * a
    if absReg a ≤ q then .ret false low else .ret true low

def run (a b : W) : Exit :=
  if a = 0 then .ret false 0
  else if b = 0 then .ret false 0
  else productPath a b

theorem is_zero (a : Int64) : a.toBitVec = 0 ↔ a.toInt = 0 := by
  rw [← BitVec.toInt_inj, Int64.toInt_toBitVec]
  rfl

theorem guard_spec (a b : Int64) :
    (run a.toBitVec b.toBitVec).observe = some ((mul a b).map Int64.toBitVec) := by
  unfold run mul
  by_cases h : a.toInt = 0
  · simp only [(is_zero a).mpr h, h, ite_true, true_or]; rfl
  by_cases k : b.toInt = 0
  · simp only [ite_eq_right (mt (is_zero a).mp h), (is_zero b).mpr k, k, or_true, ite_true]; rfl
  have hn := mt (is_zero b).mp k
  have hd : absReg b.toBitVec ≠ 0 := by
    intro z
    have p := (safe_div a.toBitVec b.toBitVec hn).1
    rw [z] at p
    exact Nat.lt_irrefl 0 p
  rw [ite_eq_right (mt (is_zero a).mp h), ite_eq_right hn, ite_eq_right (not_or_intro h k)]
  unfold productPath
  rw [ite_eq_right (wide _ _), ite_eq_right hd]
  have test : absReg a.toBitVec ≤ bound a.toBitVec b.toBitVec / absReg b.toBitVec ↔
      (mag a).toNat ≤ (limit a b / mag b).toNat := by
    rw [BitVec.le_def, BitVec.toNat_udiv, UInt64.toNat_div, bound_spec,
      absReg_spec, absReg_spec, mag_exact, mag_exact, Int64.toInt_toBitVec, Int64.toInt_toBitVec]
  by_cases ok : (mag a).toNat ≤ (limit a b / mag b).toNat
  · rw [ite_eq_right (Nat.not_lt_of_ge ok)]
    simp [test.mpr ok, Exit.observe, Int64.toBitVec_mul, BitVec.mul_comm]
  · rw [ite_eq_left (Nat.lt_of_not_ge ok)]
    simp [mt test.mp ok, Exit.observe]

theorem exact_or_refused (a b : Int64) :
    ((run a.toBitVec b.toBitVec).observe.map (Option.map BitVec.toInt)) =
    some (if Fits (a.toInt * b.toInt) then some (a.toInt * b.toInt) else none) := by
  rw [guard_spec]
  by_cases h : Fits (a.toInt * b.toInt)
  · rw [ite_eq_left h, ← mul_exact a b h]
    cases mul a b <;> simp
  · rw [ite_eq_right h, mul_spec, dite_eq_right h]
    rfl

theorem boundary :
    run 0x8000000000000000 0xffffffffffffffff = .ret true 0x8000000000000000 ∧
    run 0x8000000000000000 1 = .ret false 0x8000000000000000 ∧
    run 0x8000000000000000 0 = .ret false 0 := by decide +kernel
end Renewal64.Elf
#print axioms Renewal64.Elf.absReg_spec
#print axioms Renewal64.Elf.sign
#print axioms Renewal64.Elf.bound_spec
#print axioms Renewal64.Elf.wide
#print axioms Renewal64.Elf.safe_div
#print axioms Renewal64.Elf.is_zero
#print axioms Renewal64.Elf.guard_spec
#print axioms Renewal64.Elf.exact_or_refused
#print axioms Renewal64.Elf.boundary
