import Machine

namespace Renewal64

/-- An overflow and an ordinary over-budget value both stop production. -/
def passes (l m e : Int64) : Bool :=
  match mul l m with
  | none => false
  | some n => decide (n.toInt ≤ e.toInt)

theorem passes_iff (l m e : Int64) (hl : 0 ≤ l.toInt) (hm : 0 ≤ m.toInt) :
    passes l m e = true ↔ l.toInt * m.toInt ≤ e.toInt := by
  have he := range64 e
  have hpos := Int.mul_nonneg hl hm
  unfold passes
  rw [mul_spec]
  by_cases h : Fits (l.toInt*m.toInt)
  · have hx := repr64 h
    rw [Int64.ofInt_mul, Int64.ofInt_toInt, Int64.ofInt_toInt] at hx
    simp [h,hx]
  · rw [dite_eq_right h]
    unfold Fits at *
    simp
    omega

/-- A bound for the positional numeral before its positivity check.
The Mojo grammar allows at most eight decimal bytes, including leading zeroes. -/
def readDigits (seed : Nat) : List (Fin 10) → Nat
  | [] => seed
  | d::ds => readDigits (10*seed+d.val) ds

theorem read_bound (ds : List (Fin 10)) (seed : Nat) :
    readDigits seed ds < (seed+1)*10^ds.length := by
  induction ds generalizing seed with
  | nil => simp [readDigits]
  | cons d ds ih =>
    rw [readDigits,List.length_cons,Nat.pow_succ,Nat.mul_comm (10^ds.length),← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le (ih _) (Nat.mul_le_mul_right _ (by omega))

theorem digits_fit (ds : List (Fin 10)) (h : ds.length ≤ 8) :
    readDigits 0 ds ≤ 99999999 ∧ (Int64.ofInt (readDigits 0 ds)).toInt = readDigits 0 ds := by
  have hh : readDigits 0 ds < 100000000 := by
    have h1 := read_bound ds 0
    rw [Nat.one_mul] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide : 0 < 10) h)
  exact ⟨by omega,repr64 (by unfold Fits; omega)⟩

theorem preflight_tests :
    passes 33333333 3 99999999 = true ∧ passes 33333334 3 99999999 = false ∧
    passes 99999999 9223372036854775807 99999999 = false ∧
    readDigits 0 [9,9,9,9,9,9,9,9] = 99999999 := by decide +kernel

end Renewal64
#print axioms Renewal64.passes_iff
#print axioms Renewal64.read_bound
#print axioms Renewal64.digits_fit
#print axioms Renewal64.preflight_tests
