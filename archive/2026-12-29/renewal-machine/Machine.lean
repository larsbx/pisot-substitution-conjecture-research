import Std

namespace Renewal64

local notation "lo" => (-9223372036854775808 : Int)
local notation "hi" => (9223372036854775807 : Int)
def Fits (a : Int) := lo ≤ a ∧ a ≤ hi

instance (a : Int) : Decidable (Fits a) := by unfold Fits; infer_instance
theorem repr64 {a : Int} (ha : Fits a) : (Int64.ofInt a).toInt = a :=
  Int64.toInt_ofInt_of_le ha.1 (Int.lt_of_le_of_lt ha.2 (by decide))

theorem range64 (a : Int64) : Fits a.toInt :=
  ⟨Int64.le_toInt a, by have := Int64.toInt_lt a; omega⟩

def add (a b : Int64) : Option Int64 :=
  if b.toInt > 0 ∧ a.toInt > (Int64.ofInt hi - b).toInt then none
  else if b.toInt < 0 ∧ a.toInt < (Int64.ofInt lo - b).toInt then none
  else some (a+b)

theorem add_exact (a b : Int64) :
    (add a b).map Int64.toInt = some (a.toInt + b.toInt) ↔ Fits (a.toInt + b.toInt) := by
  have ha := range64 a
  have hb := range64 b
  have upper (h : b.toInt > 0) : (Int64.ofInt hi - b).toInt = hi - b.toInt := by
    rw [← repr64 (a := hi - b.toInt) (by unfold Fits at *; omega), Int64.ofInt_sub, Int64.ofInt_toInt]
  have lower (h : b.toInt < 0) : (Int64.ofInt lo - b).toInt = lo - b.toInt := by
    rw [← repr64 (a := lo - b.toInt) (by unfold Fits at *; omega), Int64.ofInt_sub, Int64.ofInt_toInt]
  unfold Fits at *
  unfold add
  split
  · rename_i h; have := upper h.1; simp; omega
  split
  · rename_i h; have := lower h.1; simp; omega
  have h : Fits (a.toInt+b.toInt) := by
    unfold Fits
    by_cases p : b.toInt > 0
    · have := upper p; omega
    by_cases q : b.toInt < 0
    · have := lower q; omega
    omega
  have e := repr64 h
  rw [Int64.ofInt_add, Int64.ofInt_toInt, Int64.ofInt_toInt] at e
  exact iff_of_true (congrArg some e) h

def mag (a : Int64) : UInt64 :=
  if a.toInt < 0 then UInt64.ofNat (-(a+1)).toInt.toNat + 1
  else UInt64.ofNat a.toInt.toNat

theorem mag_exact (a : Int64) : (mag a).toNat = a.toInt.natAbs := by
  have ha := range64 a
  unfold Fits at ha
  unfold mag
  split
  · have h := repr64 (a := a.toInt + 1) (by unfold Fits; omega)
    have e := repr64 (a := -(a.toInt + 1)) (by unfold Fits; omega)
    rw [Int64.ofInt_neg,Int64.ofInt_add,Int64.ofInt_toInt] at e
    change (-(a+1)).toInt = _ at e
    rw [e,UInt64.toNat_add,UInt64.toNat_ofNat']
    change (_ % 18446744073709551616 + 1) % 18446744073709551616 = _
    omega
  · rw [UInt64.toNat_ofNat']; change _ % 18446744073709551616 = _; omega

def limit (a b : Int64) : UInt64 :=
  if (a.toInt < 0) ↔ (b.toInt < 0) then 9223372036854775807 else 9223372036854775808

def mul (a b : Int64) : Option Int64 :=
  if a.toInt = 0 ∨ b.toInt = 0 then some 0
  else if (mag a).toNat > (limit a b / mag b).toNat then none
  else some (a*b)

theorem limit_exact (a b : Int64) :
    a.toInt.natAbs * b.toInt.natAbs ≤ (limit a b).toNat ↔ Fits (a.toInt*b.toInt) := by
  rw [← Int.natAbs_mul]
  unfold Fits limit
  split
  · change _ ≤ 9223372036854775807 ↔ _
    have h : 0 ≤ a.toInt*b.toInt := by
      by_cases p : a.toInt < 0
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      exact Int.mul_nonneg (by omega) (by omega)
    omega
  · change _ ≤ 9223372036854775808 ↔ _
    have h : a.toInt*b.toInt ≤ 0 := by
      by_cases p : a.toInt < 0
      · exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega

theorem mul_spec (a b : Int64) :
    mul a b = if _ : Fits (a.toInt*b.toInt) then some (a*b) else none := by
  unfold mul
  split
  · rename_i h
    rcases h with h|h
    · have e : a = 0 := by rw [← Int64.ofInt_toInt a, h]; rfl
      simp [e,Fits]
    · have e : b = 0 := by rw [← Int64.ofInt_toInt b, h]; rfl
      simp [e,Fits]
  · have pos : 0 < b.toInt.natAbs := by omega
    rw [UInt64.toNat_div,mag_exact,mag_exact]
    have e := (Nat.le_div_iff_mul_le pos).trans (limit_exact a b)
    by_cases h : Fits (a.toInt*b.toInt)
    · rw [dite_eq_left h, ite_eq_right (Nat.not_lt_of_ge (e.mpr h))]
    · rw [dite_eq_right h, ite_eq_left (Nat.lt_of_not_ge (mt e.mp h))]

theorem mul_exact (a b : Int64) (h : Fits (a.toInt*b.toInt)) :
    (mul a b).map Int64.toInt = some (a.toInt*b.toInt) := by
  rw [mul_spec,dite_eq_left h]
  have e := repr64 h
  rw [Int64.ofInt_mul,Int64.ofInt_toInt,Int64.ofInt_toInt] at e
  exact congrArg some e

theorem add_refuses (a b : Int64) :
    add a b = none ↔ ¬ Fits (a.toInt+b.toInt) := by
  have ha := range64 a
  have hb := range64 b
  unfold Fits at *
  have upper (h : b.toInt > 0) : (Int64.ofInt hi - b).toInt = hi - b.toInt := by
    rw [← repr64 (a := hi - b.toInt) (by unfold Fits; omega), Int64.ofInt_sub, Int64.ofInt_toInt]
  have lower (h : b.toInt < 0) : (Int64.ofInt lo - b).toInt = lo - b.toInt := by
    rw [← repr64 (a := lo - b.toInt) (by unfold Fits; omega), Int64.ofInt_sub, Int64.ofInt_toInt]
  unfold add
  split
  · rename_i h; have := upper h.1; simp; omega
  split
  · rename_i h; have := lower h.1; simp; omega
  simp
  by_cases p : b.toInt > 0
  · have := upper p; omega
  by_cases q : b.toInt < 0
  · have := lower q; omega
  omega

structure Budget (s l e m : Nat) : Prop where
  states : 0 < s ∧ s ≤ 99999999
  length : 0 < l ∧ l ≤ 99999999
  expansion : 0 < e ∧ e ≤ 99999999
  single : l*m ≤ e

variable {s l e m : Nat}

theorem Budget.image (b : Budget s l e m) : m ≤ e :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ b.length.1) b.single

theorem Budget.headroom (b : Budget s l e m) :
    3+s*(l*m+1) ≤ 9999999900000003 ∧ 2*s ≤ 199999998 ∧
    3*(l+1) ≤ 300000000 ∧ 4*e ≤ 399999996 := by
  have hs := b.states
  have hl := b.length
  have he := b.expansion
  have h : s*(l*m+1) ≤ 9999999900000000 := Nat.mul_le_mul hs.2 (Nat.succ_le_succ (Nat.le_trans b.single he.2))
  omega

/-- Exact preflight accumulator even at the first failing prefix. -/
theorem Budget.preflight (b : Budget s l e m) {prev row : Nat}
    (hp : prev ≤ e) (hr : row ≤ l*m) :
    mul 2 (Int64.ofInt row) = some (Int64.ofInt (2*(row:Int))) ∧
    (add (Int64.ofInt prev) (Int64.ofInt (2*(row:Int)))).map Int64.toInt =
      some ((prev:Int)+2*row) := by
  have := b.single
  have := b.expansion
  have hr' := repr64 (a := row) (by unfold Fits; omega)
  have hp' := repr64 (a := prev) (by unfold Fits; omega)
  have hd := repr64 (a := 2*(row:Int)) (by unfold Fits; omega)
  constructor
  · rw [mul_spec,hr',show (2:Int64).toInt = 2 by rfl,dite_eq_left (by unfold Fits; omega),
        Int64.ofInt_mul]
    rfl
  · have h := add_exact (Int64.ofInt prev) (Int64.ofInt (2*(row:Int)))
    rw [hp',hd] at h
    exact h.mpr (by unfold Fits; omega)

theorem Budget.term (b : Budget s l e m) {x a : Int}
    (hx : x.natAbs ≤ l) (ha : a.natAbs ≤ m) : (x*a).natAbs ≤ e := by
  rw [Int.natAbs_mul]
  exact Nat.le_trans (Nat.mul_le_mul hx ha) b.single

def dot (x y z a b c : Int) : Int64 :=
  Int64.ofInt x * Int64.ofInt a + Int64.ofInt y * Int64.ofInt b +
    Int64.ofInt z * Int64.ofInt c

/-- Depth-one addresses: exact machine operand conversions, products,
left-associated sums and the final correction. -/
theorem Budget.cut (B : Budget s l e m) {x y z a b c d : Int}
    (hx : x.natAbs ≤ l) (hy : y.natAbs ≤ l) (hz : z.natAbs ≤ l)
    (ha : a.natAbs ≤ m) (hb : b.natAbs ≤ m) (hc : c.natAbs ≤ m) (hd : d.natAbs ≤ m) :
    (Fits x ∧ Fits y ∧ Fits z ∧ Fits a ∧ Fits b ∧ Fits c ∧ Fits d) ∧
    (Fits (x*a) ∧ Fits (y*b) ∧ Fits (z*c) ∧ Fits (x*a+y*b)) ∧
    (dot x y z a b c).toInt = x*a+y*b+z*c ∧
    (dot x y z a b c + Int64.ofInt d).toInt = x*a+y*b+z*c+d := by
  have := B.length
  have := B.expansion
  have := B.image
  have := B.term hx ha
  have := B.term hy hb
  have := B.term hz hc
  refine ⟨?_,?_,?_,?_⟩
  · unfold Fits; omega
  · unfold Fits; omega
  · unfold dot
    simp only [← Int64.ofInt_mul,← Int64.ofInt_add]
    exact repr64 (by unfold Fits; omega)
  · unfold dot
    simp only [← Int64.ofInt_mul,← Int64.ofInt_add]
    exact repr64 (by unfold Fits; omega)

theorem limits :
    mul (Int64.ofInt lo) (-1) = none ∧ mul (Int64.ofInt lo) 1 = some (Int64.ofInt lo) ∧
    mul (Int64.ofInt lo) 0 = some 0 ∧ mul (Int64.ofInt hi) 2 = none ∧
    add (Int64.ofInt hi) 1 = none ∧ add (Int64.ofInt lo) (-1) = none ∧
    add (Int64.ofInt lo) (Int64.ofInt hi) = some (-1) := by decide +kernel
end Renewal64
#print axioms Renewal64.repr64
#print axioms Renewal64.range64
#print axioms Renewal64.add_exact
#print axioms Renewal64.add_refuses
#print axioms Renewal64.mag_exact
#print axioms Renewal64.limit_exact
#print axioms Renewal64.mul_spec
#print axioms Renewal64.mul_exact
#print axioms Renewal64.Budget.image
#print axioms Renewal64.Budget.headroom
#print axioms Renewal64.Budget.preflight
#print axioms Renewal64.Budget.term
#print axioms Renewal64.Budget.cut
#print axioms Renewal64.limits
