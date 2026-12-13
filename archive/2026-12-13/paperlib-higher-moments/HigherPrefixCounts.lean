/-
Exact finite-degree symmetric-prefix counts from the existing PSC word
counters. This module uses no PaperLib or spectrum. Falling weights count
ordered assignments to distinct positions, including repeated labels.
-/
import PscVerif.Defect5
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Psc.HigherPrefixCounts

open Psc.Binomial Psc.Incidence Psc.Defect4 Psc.Defect5 Psc.Intertwiner3

local notation "W" => List (Fin 3)

noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
-- The finite case branches share one algebra tactic script; a given branch
-- may finish before its fallback normalization. Only the style linters for
-- redundant/unreachable tactics are disabled here. Kernel errors, proof
-- holes, recursive axiom receipts and all other warnings remain fatal.
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def indicator (a b : Fin 3) : ℝ := if a = b then 1 else 0

def countVec (w : W) : Fin 3 → ℝ := fun a => (w.count a : ℝ)

theorem countVec_cons (x : Fin 3) (w : W) :
    countVec (x :: w) = fun a => countVec w a + indicator x a := by
  funext a
  unfold countVec indicator
  simp only [List.count_cons]
  by_cases h : x = a <;> simp [h] <;> ring

def fall1 (z : Fin 3 → ℝ) (a : Fin 3) : ℝ := z a
def sym1 (w : W) (a : Fin 3) : ℝ := (w.count a : ℝ)
theorem sym1_count (w : W) (a : Fin 3) : sym1 w a = fall1 (countVec w) a := rfl

def fall2 (z : Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  z a * (z b - indicator a b)

def sym2 (w : W) (a b : Fin 3) : ℝ :=
  ((n2 w a b) : ℝ) +
      ((n2 w b a) : ℝ)

def symLast2 (w : W) (a b e : Fin 3) : ℝ :=
  ((n3 w a b e) : ℝ) +
      ((n3 w b a e) : ℝ)

def fall3 (z : Fin 3 → ℝ) (a b c : Fin 3) : ℝ :=
  z a * (z b - indicator a b) * (z c - indicator a c - indicator b c)

def sym3 (w : W) (a b c : Fin 3) : ℝ :=
  ((n3 w a b c) : ℝ) +
      ((n3 w a c b) : ℝ) +
      ((n3 w b a c) : ℝ) +
      ((n3 w b c a) : ℝ) +
      ((n3 w c a b) : ℝ) +
      ((n3 w c b a) : ℝ)

def symLast3 (w : W) (a b c e : Fin 3) : ℝ :=
  ((n4 w a b c e) : ℝ) +
      ((n4 w a c b e) : ℝ) +
      ((n4 w b a c e) : ℝ) +
      ((n4 w b c a e) : ℝ) +
      ((n4 w c a b e) : ℝ) +
      ((n4 w c b a e) : ℝ)

def fall4 (z : Fin 3 → ℝ) (a b c d : Fin 3) : ℝ :=
  z a * (z b - indicator a b) * (z c - indicator a c - indicator b c) * (z d - indicator a d - indicator b d - indicator c d)

def sym4 (w : W) (a b c d : Fin 3) : ℝ :=
  ((n4 w a b c d) : ℝ) +
      ((n4 w a b d c) : ℝ) +
      ((n4 w a c b d) : ℝ) +
      ((n4 w a c d b) : ℝ) +
      ((n4 w a d b c) : ℝ) +
      ((n4 w a d c b) : ℝ) +
      ((n4 w b a c d) : ℝ) +
      ((n4 w b a d c) : ℝ) +
      ((n4 w b c a d) : ℝ) +
      ((n4 w b c d a) : ℝ) +
      ((n4 w b d a c) : ℝ) +
      ((n4 w b d c a) : ℝ) +
      ((n4 w c a b d) : ℝ) +
      ((n4 w c a d b) : ℝ) +
      ((n4 w c b a d) : ℝ) +
      ((n4 w c b d a) : ℝ) +
      ((n4 w c d a b) : ℝ) +
      ((n4 w c d b a) : ℝ) +
      ((n4 w d a b c) : ℝ) +
      ((n4 w d a c b) : ℝ) +
      ((n4 w d b a c) : ℝ) +
      ((n4 w d b c a) : ℝ) +
      ((n4 w d c a b) : ℝ) +
      ((n4 w d c b a) : ℝ)

def symLast4 (w : W) (a b c d e : Fin 3) : ℝ :=
  ((n5 w a b c d e) : ℝ) +
      ((n5 w a b d c e) : ℝ) +
      ((n5 w a c b d e) : ℝ) +
      ((n5 w a c d b e) : ℝ) +
      ((n5 w a d b c e) : ℝ) +
      ((n5 w a d c b e) : ℝ) +
      ((n5 w b a c d e) : ℝ) +
      ((n5 w b a d c e) : ℝ) +
      ((n5 w b c a d e) : ℝ) +
      ((n5 w b c d a e) : ℝ) +
      ((n5 w b d a c e) : ℝ) +
      ((n5 w b d c a e) : ℝ) +
      ((n5 w c a b d e) : ℝ) +
      ((n5 w c a d b e) : ℝ) +
      ((n5 w c b a d e) : ℝ) +
      ((n5 w c b d a e) : ℝ) +
      ((n5 w c d a b e) : ℝ) +
      ((n5 w c d b a e) : ℝ) +
      ((n5 w d a b c e) : ℝ) +
      ((n5 w d a c b e) : ℝ) +
      ((n5 w d b a c e) : ℝ) +
      ((n5 w d b c a e) : ℝ) +
      ((n5 w d c a b e) : ℝ) +
      ((n5 w d c b a e) : ℝ)

theorem fall2_step (z : Fin 3 → ℝ) (x : Fin 3) (a b : Fin 3) :
    fall2 (fun j => z j + indicator x j) a b =
      fall2 z a b +
      indicator x a * fall1 z b +
      indicator x b * fall1 z a := by
  unfold fall2 fall1 indicator
  by_cases h_a : a = x
  · subst a
    by_cases h_b : b = x
    · subst b
      simp [*] <;> ring
    · have h_rev_b : x ≠ b := Ne.symm h_b
      simp [*] <;> ring
  · have h_rev_a : x ≠ a := Ne.symm h_a
    by_cases h_b : b = x
    · subst b
      simp [*] <;> ring
    · have h_rev_b : x ≠ b := Ne.symm h_b
      simp [*] <;> ring

theorem sym2_cons (w : W) (x : Fin 3) (a b : Fin 3) :
    sym2 (x :: w) a b = sym2 w a b +
      indicator x a * sym1 w b +
      indicator x b * sym1 w a := by
  simp only [sym2, sym1, n2, indicator]
  by_cases h_a : a = x
  · subst a
    by_cases h_b : b = x
    · subst b
      simp [*] <;> push_cast <;> ring
    · have h_rev_b : x ≠ b := Ne.symm h_b
      simp [*] <;> push_cast <;> ring
  · have h_rev_a : x ≠ a := Ne.symm h_a
    by_cases h_b : b = x
    · subst b
      simp [*] <;> push_cast <;> ring
    · have h_rev_b : x ≠ b := Ne.symm h_b
      simp [*] <;> push_cast <;> ring

theorem sym2_count (w : W) (a b : Fin 3) :
    sym2 w a b = fall2 (countVec w) a b := by
  induction w with
  | nil => simp [sym2, fall2, countVec, n2]
  | cons x w ih =>
    rw [sym2_cons, ih, countVec_cons, fall2_step] <;>
    simp only [sym1_count]

theorem symLast2_snoc (w : W) (x : Fin 3) (a b e : Fin 3) :
    symLast2 (w ++ [x]) a b e =
      symLast2 w a b e + indicator x e * sym2 w a b := by
  unfold symLast2 sym2 indicator
  simp only [n3_append]
  by_cases h : x = e <;> simp [n2, n3, h] <;> push_cast <;> ring

theorem fall3_step (z : Fin 3 → ℝ) (x : Fin 3) (a b c : Fin 3) :
    fall3 (fun j => z j + indicator x j) a b c =
      fall3 z a b c +
      indicator x a * fall2 z b c +
      indicator x b * fall2 z a c +
      indicator x c * fall2 z a b := by
  unfold fall3 fall2 indicator
  by_cases h_a : a = x
  · subst a
    by_cases h_b : b = x
    · subst b
      by_cases h_c : c = x
      · subst c
        simp [*] <;> ring
      · have h_rev_c : x ≠ c := Ne.symm h_c
        simp [*] <;> ring
    · have h_rev_b : x ≠ b := Ne.symm h_b
      by_cases h_c : c = x
      · subst c
        simp [*] <;> ring
      · have h_rev_c : x ≠ c := Ne.symm h_c
        simp [*] <;> ring
  · have h_rev_a : x ≠ a := Ne.symm h_a
    by_cases h_b : b = x
    · subst b
      by_cases h_c : c = x
      · subst c
        simp [*] <;> ring
      · have h_rev_c : x ≠ c := Ne.symm h_c
        simp [*] <;> ring
    · have h_rev_b : x ≠ b := Ne.symm h_b
      by_cases h_c : c = x
      · subst c
        simp [*] <;> ring
      · have h_rev_c : x ≠ c := Ne.symm h_c
        simp [*] <;> ring

theorem sym3_cons (w : W) (x : Fin 3) (a b c : Fin 3) :
    sym3 (x :: w) a b c = sym3 w a b c +
      indicator x a * sym2 w b c +
      indicator x b * sym2 w a c +
      indicator x c * sym2 w a b := by
  simp only [sym3, sym2, n3, indicator]
  by_cases h_a : a = x
  · subst a
    by_cases h_b : b = x
    · subst b
      by_cases h_c : c = x
      · subst c
        simp [*] <;> push_cast <;> ring
      · have h_rev_c : x ≠ c := Ne.symm h_c
        simp [*] <;> push_cast <;> ring
    · have h_rev_b : x ≠ b := Ne.symm h_b
      by_cases h_c : c = x
      · subst c
        simp [*] <;> push_cast <;> ring
      · have h_rev_c : x ≠ c := Ne.symm h_c
        simp [*] <;> push_cast <;> ring
  · have h_rev_a : x ≠ a := Ne.symm h_a
    by_cases h_b : b = x
    · subst b
      by_cases h_c : c = x
      · subst c
        simp [*] <;> push_cast <;> ring
      · have h_rev_c : x ≠ c := Ne.symm h_c
        simp [*] <;> push_cast <;> ring
    · have h_rev_b : x ≠ b := Ne.symm h_b
      by_cases h_c : c = x
      · subst c
        simp [*] <;> push_cast <;> ring
      · have h_rev_c : x ≠ c := Ne.symm h_c
        simp [*] <;> push_cast <;> ring

theorem sym3_count (w : W) (a b c : Fin 3) :
    sym3 w a b c = fall3 (countVec w) a b c := by
  induction w with
  | nil => simp [sym3, fall3, countVec]
  | cons x w ih =>
    rw [sym3_cons, ih, countVec_cons, fall3_step] <;>
    simp only [sym2_count]

theorem symLast3_snoc (w : W) (x : Fin 3) (a b c e : Fin 3) :
    symLast3 (w ++ [x]) a b c e =
      symLast3 w a b c e + indicator x e * sym3 w a b c := by
  unfold symLast3 sym3 indicator
  simp only [n4_append]
  by_cases h : x = e <;> simp [n2, n3, n4, h] <;> push_cast <;> ring

theorem fall4_step (z : Fin 3 → ℝ) (x : Fin 3) (a b c d : Fin 3) :
    fall4 (fun j => z j + indicator x j) a b c d =
      fall4 z a b c d +
      indicator x a * fall3 z b c d +
      indicator x b * fall3 z a c d +
      indicator x c * fall3 z a b d +
      indicator x d * fall3 z a b c := by
  unfold fall4 fall3 indicator
  by_cases h_a : a = x
  · subst a
    by_cases h_b : b = x
    · subst b
      by_cases h_c : c = x
      · subst c
        by_cases h_d : d = x
        · subst d
          simp [*] <;> ring
        · have h_rev_d : x ≠ d := Ne.symm h_d
          simp [*] <;> ring
      · have h_rev_c : x ≠ c := Ne.symm h_c
        by_cases h_d : d = x
        · subst d
          simp [*] <;> ring
        · have h_rev_d : x ≠ d := Ne.symm h_d
          simp [*] <;> ring
    · have h_rev_b : x ≠ b := Ne.symm h_b
      by_cases h_c : c = x
      · subst c
        by_cases h_d : d = x
        · subst d
          simp [*] <;> ring
        · have h_rev_d : x ≠ d := Ne.symm h_d
          simp [*] <;> ring
      · have h_rev_c : x ≠ c := Ne.symm h_c
        by_cases h_d : d = x
        · subst d
          simp [*] <;> ring
        · have h_rev_d : x ≠ d := Ne.symm h_d
          simp [*] <;> ring
  · have h_rev_a : x ≠ a := Ne.symm h_a
    by_cases h_b : b = x
    · subst b
      by_cases h_c : c = x
      · subst c
        by_cases h_d : d = x
        · subst d
          simp [*] <;> ring
        · have h_rev_d : x ≠ d := Ne.symm h_d
          simp [*] <;> ring
      · have h_rev_c : x ≠ c := Ne.symm h_c
        by_cases h_d : d = x
        · subst d
          simp [*] <;> ring
        · have h_rev_d : x ≠ d := Ne.symm h_d
          simp [*] <;> ring
    · have h_rev_b : x ≠ b := Ne.symm h_b
      by_cases h_c : c = x
      · subst c
        by_cases h_d : d = x
        · subst d
          simp [*] <;> ring
        · have h_rev_d : x ≠ d := Ne.symm h_d
          simp [*] <;> ring
      · have h_rev_c : x ≠ c := Ne.symm h_c
        by_cases h_d : d = x
        · subst d
          simp [*] <;> ring
        · have h_rev_d : x ≠ d := Ne.symm h_d
          simp [*] <;> ring

theorem sym4_cons (w : W) (x : Fin 3) (a b c d : Fin 3) :
    sym4 (x :: w) a b c d = sym4 w a b c d +
      indicator x a * sym3 w b c d +
      indicator x b * sym3 w a c d +
      indicator x c * sym3 w a b d +
      indicator x d * sym3 w a b c := by
  simp only [sym4, sym3, n4, indicator]
  by_cases h_a : a = x
  · subst a
    by_cases h_b : b = x
    · subst b
      by_cases h_c : c = x
      · subst c
        by_cases h_d : d = x
        · subst d
          simp [*] <;> push_cast <;> ring
        · have h_rev_d : x ≠ d := Ne.symm h_d
          simp [*] <;> push_cast <;> ring
      · have h_rev_c : x ≠ c := Ne.symm h_c
        by_cases h_d : d = x
        · subst d
          simp [*] <;> push_cast <;> ring
        · have h_rev_d : x ≠ d := Ne.symm h_d
          simp [*] <;> push_cast <;> ring
    · have h_rev_b : x ≠ b := Ne.symm h_b
      by_cases h_c : c = x
      · subst c
        by_cases h_d : d = x
        · subst d
          simp [*] <;> push_cast <;> ring
        · have h_rev_d : x ≠ d := Ne.symm h_d
          simp [*] <;> push_cast <;> ring
      · have h_rev_c : x ≠ c := Ne.symm h_c
        by_cases h_d : d = x
        · subst d
          simp [*] <;> push_cast <;> ring
        · have h_rev_d : x ≠ d := Ne.symm h_d
          simp [*] <;> push_cast <;> ring
  · have h_rev_a : x ≠ a := Ne.symm h_a
    by_cases h_b : b = x
    · subst b
      by_cases h_c : c = x
      · subst c
        by_cases h_d : d = x
        · subst d
          simp [*] <;> push_cast <;> ring
        · have h_rev_d : x ≠ d := Ne.symm h_d
          simp [*] <;> push_cast <;> ring
      · have h_rev_c : x ≠ c := Ne.symm h_c
        by_cases h_d : d = x
        · subst d
          simp [*] <;> push_cast <;> ring
        · have h_rev_d : x ≠ d := Ne.symm h_d
          simp [*] <;> push_cast <;> ring
    · have h_rev_b : x ≠ b := Ne.symm h_b
      by_cases h_c : c = x
      · subst c
        by_cases h_d : d = x
        · subst d
          simp [*] <;> push_cast <;> ring
        · have h_rev_d : x ≠ d := Ne.symm h_d
          simp [*] <;> push_cast <;> ring
      · have h_rev_c : x ≠ c := Ne.symm h_c
        by_cases h_d : d = x
        · subst d
          simp [*] <;> push_cast <;> ring
        · have h_rev_d : x ≠ d := Ne.symm h_d
          simp [*] <;> push_cast <;> ring

theorem sym4_count (w : W) (a b c d : Fin 3) :
    sym4 w a b c d = fall4 (countVec w) a b c d := by
  induction w with
  | nil => simp [sym4, fall4, countVec]
  | cons x w ih =>
    rw [sym4_cons, ih, countVec_cons, fall4_step] <;>
    simp only [sym3_count]

theorem symLast4_snoc (w : W) (x : Fin 3) (a b c d e : Fin 3) :
    symLast4 (w ++ [x]) a b c d e =
      symLast4 w a b c d e + indicator x e * sym4 w a b c d := by
  unfold symLast4 sym4 indicator
  simp only [n5_append]
  by_cases h : x = e <;> simp [n2, n3, n4, n5, h] <;> push_cast <;> ring

theorem symLast2_difference (u v : W) (a b e : Fin 3) :
    symLast2 u a b e - symLast2 v a b e =
      (K3 u v a b e : ℝ) +
      (K3 u v b a e : ℝ) := by
  unfold symLast2 K3
  push_cast
  ring

theorem symLast3_difference (u v : W) (a b c e : Fin 3) :
    symLast3 u a b c e - symLast3 v a b c e =
      (K4 u v a b c e : ℝ) +
      (K4 u v a c b e : ℝ) +
      (K4 u v b a c e : ℝ) +
      (K4 u v b c a e : ℝ) +
      (K4 u v c a b e : ℝ) +
      (K4 u v c b a e : ℝ) := by
  unfold symLast3 K4
  push_cast
  ring

theorem symLast4_difference (u v : W) (a b c d e : Fin 3) :
    symLast4 u a b c d e - symLast4 v a b c d e =
      (K5 u v a b c d e : ℝ) +
      (K5 u v a b d c e : ℝ) +
      (K5 u v a c b d e : ℝ) +
      (K5 u v a c d b e : ℝ) +
      (K5 u v a d b c e : ℝ) +
      (K5 u v a d c b e : ℝ) +
      (K5 u v b a c d e : ℝ) +
      (K5 u v b a d c e : ℝ) +
      (K5 u v b c a d e : ℝ) +
      (K5 u v b c d a e : ℝ) +
      (K5 u v b d a c e : ℝ) +
      (K5 u v b d c a e : ℝ) +
      (K5 u v c a b d e : ℝ) +
      (K5 u v c a d b e : ℝ) +
      (K5 u v c b a d e : ℝ) +
      (K5 u v c b d a e : ℝ) +
      (K5 u v c d a b e : ℝ) +
      (K5 u v c d b a e : ℝ) +
      (K5 u v d a b c e : ℝ) +
      (K5 u v d a c b e : ℝ) +
      (K5 u v d b a c e : ℝ) +
      (K5 u v d b c a e : ℝ) +
      (K5 u v d c a b e : ℝ) +
      (K5 u v d c b a e : ℝ) := by
  unfold symLast4 K5
  push_cast
  ring

def project3 (D : Fin 3 → Fin 3 → Fin 3 → ℤ) (a b e : Fin 3) : ℝ :=
  (D a b e : ℝ) +
      (D b a e : ℝ)

theorem symLast2_project (u v : W) (a b e : Fin 3) :
    symLast2 u a b e - symLast2 v a b e = project3 (K3 u v) a b e :=
  symLast2_difference u v a b e

theorem project3_subst (s : Fin 3 → W) (u v : W)
    (h : Equiv2 u v) (a b e : Fin 3) :
    project3 (K3 (subst s u) (subst s v)) a b e =
      project3 (fun a b e => ∑ i, ∑ j, ∑ k,
        (Psc.Incidence.inc s a i : ℤ) * (Psc.Incidence.inc s b j : ℤ) * (Psc.Incidence.inc s e k : ℤ) * K3 u v i j k) a b e := by
  unfold project3
  simp only [k3_subst s h]

def project4 (D : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℤ) (a b c e : Fin 3) : ℝ :=
  (D a b c e : ℝ) +
      (D a c b e : ℝ) +
      (D b a c e : ℝ) +
      (D b c a e : ℝ) +
      (D c a b e : ℝ) +
      (D c b a e : ℝ)

theorem symLast3_project (u v : W) (a b c e : Fin 3) :
    symLast3 u a b c e - symLast3 v a b c e = project4 (K4 u v) a b c e :=
  symLast3_difference u v a b c e

theorem project4_subst (s : Fin 3 → W) (u v : W)
    (h : Equiv3 u v) (a b c e : Fin 3) :
    project4 (K4 (subst s u) (subst s v)) a b c e =
      project4 (fun a b c e => ∑ i, ∑ j, ∑ k, ∑ l,
        (Psc.Incidence.inc s a i : ℤ) * (Psc.Incidence.inc s b j : ℤ) * (Psc.Incidence.inc s c k : ℤ) * (Psc.Incidence.inc s e l : ℤ) * K4 u v i j k l) a b c e := by
  unfold project4
  simp only [k4_subst s h]

def project5 (D : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℤ) (a b c d e : Fin 3) : ℝ :=
  (D a b c d e : ℝ) +
      (D a b d c e : ℝ) +
      (D a c b d e : ℝ) +
      (D a c d b e : ℝ) +
      (D a d b c e : ℝ) +
      (D a d c b e : ℝ) +
      (D b a c d e : ℝ) +
      (D b a d c e : ℝ) +
      (D b c a d e : ℝ) +
      (D b c d a e : ℝ) +
      (D b d a c e : ℝ) +
      (D b d c a e : ℝ) +
      (D c a b d e : ℝ) +
      (D c a d b e : ℝ) +
      (D c b a d e : ℝ) +
      (D c b d a e : ℝ) +
      (D c d a b e : ℝ) +
      (D c d b a e : ℝ) +
      (D d a b c e : ℝ) +
      (D d a c b e : ℝ) +
      (D d b a c e : ℝ) +
      (D d b c a e : ℝ) +
      (D d c a b e : ℝ) +
      (D d c b a e : ℝ)

theorem symLast4_project (u v : W) (a b c d e : Fin 3) :
    symLast4 u a b c d e - symLast4 v a b c d e = project5 (K5 u v) a b c d e :=
  symLast4_difference u v a b c d e

theorem project5_subst (s : Fin 3 → W) (u v : W)
    (h : Equiv4 u v) (a b c d e : Fin 3) :
    project5 (K5 (subst s u) (subst s v)) a b c d e =
      project5 (fun a b c d e => ∑ i, ∑ j, ∑ k, ∑ l, ∑ m,
        (Psc.Incidence.inc s a i : ℤ) * (Psc.Incidence.inc s b j : ℤ) * (Psc.Incidence.inc s c k : ℤ) * (Psc.Incidence.inc s d l : ℤ) * (Psc.Incidence.inc s e m : ℤ) * K5 u v i j k l m) a b c d e := by
  unfold project5
  simp only [k5_subst s h]


/-- Projection may lose antisymmetric prefix information. This is a statement
about arbitrary ordered tensors, not a literal leading-defect example. -/
theorem project3_antisymmetric_prefix_zero (D : Fin 3 → Fin 3 → Fin 3 → ℤ)
    (h : ∀ a b e, D a b e = -D b a e) (a b e : Fin 3) :
    project3 D a b e = 0 := by
  unfold project3
  rw [h a b e]
  push_cast
  ring

def alternatingControl (a b e : Fin 3) : ℤ :=
  if a = 0 ∧ b = 1 ∧ e = 2 then 1
  else if a = 1 ∧ b = 0 ∧ e = 2 then -1 else 0

theorem project3_noninjective_control :
    alternatingControl 0 1 2 ≠ 0 ∧ ∀ a b e, project3 alternatingControl a b e = 0 := by
  refine ⟨by decide, project3_antisymmetric_prefix_zero alternatingControl ?_⟩
  intro a b e
  fin_cases a <;> fin_cases b <;> fin_cases e <;> decide

theorem project3_literal_control :
    project3 (K3 ([0, 1, 1, 0] : W) [1, 0, 0, 1]) 0 0 1 = -2 := by
  have hk : K3 ([0, 1, 1, 0] : W) [1, 0, 0, 1] 0 0 1 = -1 := by decide
  simp only [project3, hk] <;> norm_num

theorem project4_literal_control :
    project4 (K4 ([0, 1, 1, 0, 1, 0, 0, 1] : W) [1, 0, 0, 1, 0, 1, 1, 0]) 0 0 0 1 = 12 := by
  have hk : K4 ([0, 1, 1, 0, 1, 0, 0, 1] : W) [1, 0, 0, 1, 0, 1, 1, 0] 0 0 0 1 = 2 := by decide
  simp only [project4, hk] <;> norm_num

theorem project5_literal_control :
    project5 (K5 ([0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] : W) [1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1]) 0 0 0 0 1 = -192 := by
  have hk : K5 ([0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] : W) [1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1] 0 0 0 0 1 = -8 := by decide
  simp only [project5, hk] <;> norm_num

end
end Psc.HigherPrefixCounts

#print axioms Psc.HigherPrefixCounts.countVec_cons
#print axioms Psc.HigherPrefixCounts.sym1_count
#print axioms Psc.HigherPrefixCounts.fall2_step
#print axioms Psc.HigherPrefixCounts.sym2_cons
#print axioms Psc.HigherPrefixCounts.sym2_count
#print axioms Psc.HigherPrefixCounts.symLast2_snoc
#print axioms Psc.HigherPrefixCounts.symLast2_difference
#print axioms Psc.HigherPrefixCounts.fall3_step
#print axioms Psc.HigherPrefixCounts.sym3_cons
#print axioms Psc.HigherPrefixCounts.sym3_count
#print axioms Psc.HigherPrefixCounts.symLast3_snoc
#print axioms Psc.HigherPrefixCounts.symLast3_difference
#print axioms Psc.HigherPrefixCounts.fall4_step
#print axioms Psc.HigherPrefixCounts.sym4_cons
#print axioms Psc.HigherPrefixCounts.sym4_count
#print axioms Psc.HigherPrefixCounts.symLast4_snoc
#print axioms Psc.HigherPrefixCounts.symLast4_difference

#print axioms Psc.HigherPrefixCounts.symLast2_project
#print axioms Psc.HigherPrefixCounts.project3_subst
#print axioms Psc.HigherPrefixCounts.symLast3_project
#print axioms Psc.HigherPrefixCounts.project4_subst
#print axioms Psc.HigherPrefixCounts.symLast4_project
#print axioms Psc.HigherPrefixCounts.project5_subst

#print axioms Psc.HigherPrefixCounts.project3_antisymmetric_prefix_zero
#print axioms Psc.HigherPrefixCounts.project3_noninjective_control
#print axioms Psc.HigherPrefixCounts.project3_literal_control
#print axioms Psc.HigherPrefixCounts.project4_literal_control
#print axioms Psc.HigherPrefixCounts.project5_literal_control
