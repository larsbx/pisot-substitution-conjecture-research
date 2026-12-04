/- Candidate only, outside the governed proof bank. Actual signed lists, not
   arbitrary supplied run lists. Compile after SignedRunDetectorDraft. -/
import SignedRunDetectorDraft

namespace Psc.LiteralRunBindingDraft
open Psc.CutBandDraft Psc.SignedRunDetectorDraft

abbrev Letter (α : Type*) := α × Bool
-- The natural component is the run length minus one. No zero-length runs.
abbrev Run (α : Type*) := Letter α × Nat

variable {α : Type*} [DecidableEq α]

def compatible (a b : Letter α) : Prop := a.1 ≠ b.1 ∨ a = b

def Reduced : List (Letter α) → Prop
  | [] => True
  | a :: w => (∀ b, w.head? = some b → compatible a b) ∧ Reduced w

def push (a : Letter α) : List (Run α) → List (Run α)
  | [] => [(a, 0)]
  | r :: rs => if a = r.1 then (a, r.2.succ) :: rs else (a, 0) :: r :: rs

def compress : List (Letter α) → List (Run α)
  | [] => []
  | a :: w => push a (compress w)

def expand : List (Run α) → List (Letter α)
  | [] => []
  | r :: rs => List.replicate r.2.succ r.1 ++ expand rs

theorem expand_push (a : Letter α) (rs : List (Run α)) :
    expand (push a rs) = a :: expand rs := by
  cases rs with
  | nil => simp [push, expand]
  | cons r rs =>
    by_cases h : a = r.1
    · simp [push, h, expand, List.replicate_succ]
    · simp [push, h, expand]

theorem expand_compress (w : List (Letter α)) : expand (compress w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [compress, expand_push, ih]

theorem head_push (a : Letter α) (rs : List (Run α)) :
    (push a rs).head?.map Prod.fst = some a := by
  cases rs with
  | nil => rfl
  | cons r rs => by_cases h : a = r.1 <;> simp [push, h]

theorem head_compress (w : List (Letter α)) :
    (compress w).head?.map Prod.fst = w.head? := by
  cases w with
  | nil => rfl
  | cons a w => exact head_push a (compress w)

-- The head of each successive run must have a different unsigned label.
def Good : List (Run α) → Prop
  | [] => True
  | r :: rs => (∀ t, rs.head? = some t → r.1.1 ≠ t.1.1) ∧ Good rs

theorem good_push (a : Letter α) (rs : List (Run α)) (hg : Good rs)
    (hc : ∀ r, rs.head? = some r → compatible a r.1) : Good (push a rs) := by
  cases rs with
  | nil => simp [push, Good]
  | cons r rs =>
    by_cases he : a = r.1
    · simpa [push, he, Good] using hg
    · have hd : a.1 ≠ r.1.1 := (hc r rfl).resolve_right he
      simp only [push, he, if_false, Good, List.head?_cons, Option.some.injEq]
      exact ⟨fun t ht => by subst t; exact hd, hg⟩

theorem compress_good (w : List (Letter α)) (hr : Reduced w) : Good (compress w) := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    change (∀ b, w.head? = some b → compatible a b) ∧ Reduced w at hr
    change Good (push a (compress w))
    apply good_push a (compress w) (ih hr.2)
    intro r h
    have hh := head_compress w
    rw [h] at hh
    exact hr.1 r.1 hh.symm

-- Actual units, with inverse equations checked for both multiplication orders.
def signedUnit {R : Type*} [Ring R] (X : R) (hx : X * X = 0) : Rˣ where
  val := 1 + X
  inv := 1 - X
  val_inv := (sqzero_inverse X hx).1
  inv_val := (sqzero_inverse X hx).2

def eval {M : Type*} [Monoid M] (F : Letter α → M) (w : List (Letter α)) : M :=
  (w.map F).prod

theorem eval_append {M : Type*} [Monoid M] (F : Letter α → M)
    (u v : List (Letter α)) : eval F (u ++ v) = eval F u * eval F v := by
  simp [eval, List.map_append, List.prod_append]

theorem eval_replicate {M : Type*} [Monoid M] (F : Letter α → M)
    (a : Letter α) (n : Nat) : eval F (List.replicate n a) = F a ^ n := by
  induction n with
  | zero => simp [eval]
  | succ n ih =>
    rw [List.replicate_succ]
    change F a * eval F (List.replicate n a) = F a ^ n.succ
    rw [ih, pow_succ']

theorem eval_expand {M : Type*} [Monoid M] (F : Letter α → M)
    (rs : List (Run α)) : eval F (expand rs) =
      (rs.map (fun r => F r.1 ^ r.2.succ)).prod := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [expand, eval_append, eval_replicate, ih]
    rfl

theorem eval_compress {M : Type*} [Monoid M] (F : Letter α → M)
    (w : List (Letter α)) : eval F w =
      ((compress w).map (fun r => F r.1 ^ r.2.succ)).prod := by
  simpa only [expand_compress] using eval_expand F (compress w)

-- Specialization to the existing cut-matrix detector.
def weight (r : Run α) : ℚ := if r.1.2 then (r.2.succ : ℚ) else -(r.2.succ : ℚ)

def weighted (r : Run α) : α × ℚ := (r.1.1, weight r)

def labels (rs : List (Run α)) : List α := rs.map (fun r => r.1.1)

theorem weight_ne_zero (r : Run α) : weight r ≠ 0 := by
  unfold weight
  have h0 : (0 : ℚ) ≤ r.2 := Nat.cast_nonneg _
  split <;> · push_cast; intro h; linarith

theorem good_noRepeat (rs : List (Run α)) (hg : Good rs) : NoRepeat (labels rs) := by
  induction rs with
  | nil => intro i a; simp [labels]
  | cons r rs ih =>
    change (∀ t, rs.head? = some t → r.1.1 ≠ t.1.1) ∧ Good rs at hg
    intro i a h
    cases i with
    | zero =>
      cases rs with
      | nil => simp [labels] at h
      | cons t ts =>
        have h' : r.1.1 = a ∧ t.1.1 = a := by simpa [labels] using h
        exact hg.1 t rfl (h'.1.trans h'.2.symm)
    | succ i =>
      exact ih hg.2 i a (by simpa [labels, Nat.succ_eq_add_one, Nat.add_assoc] using h)

theorem matches_cons_shift (v : List α) (a : α) (i : Nat) (u : List α) :
    Matches (a :: v) (i+1) u ↔ Matches v i u := by
  induction u generalizing i with
  | nil => rfl
  | cons b u ih =>
    change ((a :: v)[i+1]? = some b ∧ Matches (a :: v) (i+1+1) u) ↔
      (v[i]? = some b ∧ Matches v (i+1) u)
    rw [ih (i+1)]
    simp

theorem matches_self (v : List α) : Matches v 0 v := by
  induction v with
  | nil => trivial
  | cons a v ih => exact ⟨by simp, (matches_cons_shift v a 0 v).2 ih⟩

def letterValue (v : List α) (a : Letter α) : Mat ℚ v.length :=
  if a.2 then 1 + shift v a.1 else 1 - shift v a.1

-- Positive and negative letters use the two orientations of the same unit.
def letterUnit (v : List α) (h : NoRepeat v) (a : Letter α) : (Mat ℚ v.length)ˣ :=
  if a.2 then signedUnit (shift v a.1) (shift_sqzero v h a.1)
  else (signedUnit (shift v a.1) (shift_sqzero v h a.1))⁻¹

theorem letterUnit_val (v : List α) (h : NoRepeat v) (a : Letter α) :
    (letterUnit v h a : Mat ℚ v.length) = letterValue v a := by
  cases hs : a.2 <;> simp [letterUnit, letterValue, signedUnit, hs]

theorem eval_unit_val (v : List α) (h : NoRepeat v) (w : List (Letter α)) :
    ((eval (letterUnit v h) w : (Mat ℚ v.length)ˣ) : Mat ℚ v.length) =
      eval (letterValue v) w := by
  induction w with
  | nil => simp [eval]
  | cons a w ih =>
    change ((letterUnit v h a * eval (letterUnit v h) w : (Mat ℚ v.length)ˣ) : Mat ℚ v.length) =
      letterValue v a * eval (letterValue v) w
    rw [Units.val_mul, letterUnit_val, ih]

theorem nat_matrix_mul_eq_smul {n : Nat} (X : Mat ℚ n) (k : Nat) :
    (k : Mat ℚ n) * X = (k : ℚ) • X := by
  induction k with
  | zero => simp
  | succ k ih => simp only [Nat.cast_succ, add_mul, add_smul, one_mul, one_smul, ih]

theorem eval_run (v : List α) (h : NoRepeat v) (r : Run α) :
    letterValue v r.1 ^ r.2.succ = factor v (weighted r) := by
  have hx := shift_sqzero v h r.1.1
  cases hs : r.1.2 with
  | false =>
    simp only [letterValue, hs, Bool.false_eq_true, if_false, factor, weighted, weight]
    rw [pow_one_sub_sqzero _ hx, nat_matrix_mul_eq_smul, sub_eq_add_neg, neg_smul]
  | true =>
    simp only [letterValue, hs, if_true, factor, weighted, weight]
    rw [pow_one_add_sqzero _ hx, nat_matrix_mul_eq_smul]

theorem literal_binding (w : List (Letter α)) (hr : Reduced w) :
    eval (letterValue (labels (compress w))) w =
      (((compress w).map weighted).map (factor (labels (compress w)))).prod := by
  have hn := good_noRepeat (compress w) (compress_good w hr)
  rw [eval_compress, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  exact eval_run (labels (compress w)) hn r

-- End-to-end literal-list separation, no supplied compression hypothesis.
theorem literal_detects (w : List (Letter α)) (hr : Reduced w) (hw : w ≠ []) :
    eval (letterValue (labels (compress w))) w ≠ 1 := by
  rw [literal_binding w hr]
  have he : compress w ≠ [] := by
    intro h
    apply hw
    rw [← expand_compress w, h]
    rfl
  have hp : 0 < (labels (compress w)).length := by
    cases h : compress w with
    | nil => exact False.elim (he h)
    | cons r rs => simp [labels, h]
  apply run_detects (labels (compress w)) ((compress w).map weighted)
  · simp [labels]
  · exact hp
  · simpa [labels, weighted, List.map_map, Function.comp_def] using
      matches_self (labels (compress w))
  · intro r hm
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm
    exact weight_ne_zero s

end Psc.LiteralRunBindingDraft
