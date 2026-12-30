import Images
import Preflight64

namespace Renewal64.Elf
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem image1_run (a b : W) : interpret image1 a b = run a b := by rfl
theorem image2_run (a b : W) : interpret image2 a b = run a b := by rfl

inductive Build where | first | second
def image : Build → Bytes
  | .first => image1
  | .second => image2

theorem from_bytes (i : Build) (a b : W) : interpret (image i) a b = run a b := by
  cases i
  · exact image1_run _ _
  · exact image2_run _ _

/-- The interpretation of either image is total on all pairs of 64-bit patterns. -/
theorem returned (i : Build) (a b : W) :
    (interpret (image i) a b).observe.map (Option.map BitVec.toInt) =
    some (if Fits (a.toInt*b.toInt) then some (a.toInt*b.toInt) else none) := by
  rw [from_bytes]
  simpa only [Int64.toBitVec_ofBitVec, Int64.toInt_ofBitVec] using
    exact_or_refused (Int64.ofBitVec a) (Int64.ofBitVec b)

theorem observed (i : Build) (a b : Int64) :
    (interpret (image i) a.toBitVec b.toBitVec).observe =
    some ((mul a b).map Int64.toBitVec) := by
  rw [from_bytes, guard_spec]

/-- First call. TEST/JNE on the tag, then CMP/JLE on signed payload and cap. -/
def firstGate (i : Build) (l m e : Int64) : Option Bool :=
  (interpret (image i) l.toBitVec m.toBitVec).observe.map fun out =>
    match out with
    | none => false
    | some v => decide (v.toInt ≤ e.toInt)

theorem firstGate_iff (i : Build) (l m e : Int64) (hl : 0 ≤ l.toInt) (hm : 0 ≤ m.toInt) :
    firstGate i l m e = some true ↔ l.toInt * m.toInt ≤ e.toInt := by
  unfold firstGate
  rw [observed, ← passes_iff l m e hl hm]
  unfold passes
  cases mul l m <;> simp

/-- Shared inlined addition. R15 is INT_MAX, RDX is the previous sum and
    RBP is the second product. INC wraps even when the corresponding sign
    test will discard its comparison. SETcc operates on signed order. -/
def alarm (prev term : Int64) : Bool :=
  let ax := Int64.ofInt 9223372036854775807 - term
  let cl := decide (prev.toInt > ax.toInt)
  let al := decide (prev.toInt < (ax + 1).toInt)
  let dl := decide (term.toInt < 0)
  let r13b := decide (term.toInt > 0)
  (r13b && cl) || (dl && al)

theorem lower_reg (b : Int64) :
    Int64.ofInt 9223372036854775807 - b + 1 = Int64.ofInt (-9223372036854775808) - b := by
  rw [Int64.sub_eq_add_neg, Int64.add_assoc, Int64.add_comm (-b), ← Int64.add_assoc]
  rw [show Int64.ofInt 9223372036854775807 + 1 = Int64.ofInt (-9223372036854775808) by decide +kernel,
      Int64.sub_eq_add_neg]

def inlineAdd (prev term : Int64) : Option Int64 :=
  if alarm prev term then none else some (prev + term)

theorem inlineAdd_spec (prev term : Int64) : inlineAdd prev term = add prev term := by
  unfold inlineAdd alarm add
  simp only [lower_reg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  grind

/-- Second call. CMP/JE on the tag, then the inlined check and ADD.
    Return the new sum and the JLE branch, even for the first failing prefix. -/
def secondGate (i : Build) (prev row cap : Int64) : Option (Option (Int × Bool)) :=
  (interpret (image i) (2:Int64).toBitVec row.toBitVec).observe.map fun out =>
    out.bind fun bits => (inlineAdd prev (Int64.ofBitVec bits)).map fun acc =>
      (acc.toInt, decide (acc.toInt ≤ cap.toInt))

theorem secondGate_spec (i : Build) (prev row cap : Int64) :
    secondGate i prev row cap = some (((mul 2 row).bind (add prev)).map fun acc =>
      (acc.toInt, decide (acc.toInt ≤ cap.toInt))) := by
  unfold secondGate
  rw [observed]
  cases mul 2 row <;> simp [inlineAdd_spec]

theorem prefix_exact (i : Build) {s l e m prev row : Nat} (h : Budget s l e m)
    (hp : prev ≤ e) (hr : row ≤ l*m) :
    secondGate i (Int64.ofInt prev) (Int64.ofInt row) (Int64.ofInt e) =
    some (some ((prev:Int)+2*row, decide (prev+2*row ≤ e))) := by
  have he := h.expansion
  obtain ⟨hm,ha⟩ := h.preflight hp hr
  rw [secondGate_spec,hm,Option.bind_some]
  cases eq : add (Int64.ofInt prev) (Int64.ofInt (2*(row:Int))) with
  | none => rw [eq] at ha; contradiction
  | some n =>
    simp only [eq, Option.map_some, Option.some.injEq] at ha
    have re := repr64 (a := e) (by unfold Fits; omega)
    simp only [Option.map_some, ha, re, Option.some.injEq, Prod.mk.injEq]
    exact ⟨trivial, decide_eq_decide.mpr (by omega)⟩

end Renewal64.Elf
#print axioms Renewal64.Elf.image1_run
#print axioms Renewal64.Elf.image2_run
#print axioms Renewal64.Elf.from_bytes
#print axioms Renewal64.Elf.returned
#print axioms Renewal64.Elf.observed
#print axioms Renewal64.Elf.firstGate_iff
#print axioms Renewal64.Elf.lower_reg
#print axioms Renewal64.Elf.inlineAdd_spec
#print axioms Renewal64.Elf.secondGate_spec
#print axioms Renewal64.Elf.prefix_exact
