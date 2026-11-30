import PscVerif.ZeroFibreOverlap
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ordered exits from two companion origin phases

Here `d` is the number of B-free ranks and `n` is the number of alternating
BC pairs after the second A. The trace is `d + n + 3`. The two exits use
a decreasing counter on the alternating run. The proof retains the actual
prefix of each selected child.
-/

namespace Psc.BHCompanionPeriodicExit

open Matrix Psc.Incidence Psc.GeometricF

private abbrev Letter := Fin 3
private abbrev Packet := OverlapCoordinates Letter

private def vec (x y z : ℤ) : Letter → ℤ := ![x, y, z]

private def alternating (n : ℕ) : List Letter := (List.replicate n [1, 2]).flatten

private def beforeRun (d : ℕ) : List Letter :=
  [1, 2] ++ List.replicate (d + 3) 1 ++ [0, 2, 1, 0, 2]

/-- Images of A, B and C in the family with the surplus B letters in one rank. -/
def substitution (d n : ℕ) (a : Fin 3) : List (Fin 3) :=
  if a = 0 then [1] else if a = 1 then [2] else
    beforeRun d ++ alternating n ++ List.replicate d 2

private lemma alternating_add (j k : ℕ) :
    alternating (j + k) = alternating j ++ alternating k := by
  simp [alternating, List.replicate_add, -List.replicate_append_replicate]

private lemma alternating_succ (j : ℕ) :
    alternating (j + 1) = [1, 2] ++ alternating j := by
  simp [alternating, List.replicate_succ]

private lemma parikh_alternating (j : ℕ) : pvec (alternating j) = vec 0 j j := by
  induction j with
  | zero =>
    funext a
    fin_cases a <;> simp [alternating, pvec, vec]
  | succ j ih =>
    rw [alternating_succ, pvec_append, ih]
    funext a
    fin_cases a <;> simp [pvec, vec, Nat.cast_succ] <;> omega

private lemma parikh_beforeRun (d : ℕ) : pvec (beforeRun d) = vec 2 (d + 5) 3 := by
  funext a
  fin_cases a <;> simp [beforeRun, pvec, vec, List.count_append, List.count_replicate, Nat.cast_add]
  all_goals omega

private lemma parikh_longImage (d n : ℕ) :
    pvec (substitution d n 2) = vec 2 (d + n + 5) (d + n + 3) := by
  simp only [substitution, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, ite_false, pvec_append,
    parikh_beforeRun, parikh_alternating]
  funext a
  fin_cases a <;> simp [pvec, vec, List.count_replicate] <;> omega

private lemma incidence_vec (d n : ℕ) (x y z : ℤ) :
    incZ (substitution d n) *ᵥ vec x y z =
      vec (2 * z) (x + (d + n + 5 : ℤ) * z) (y + (d + n + 3 : ℤ) * z) := by
  have h := parikh_longImage d n
  funext a
  fin_cases a <;>
    simp [incZ, inc, Matrix.mulVec, dotProduct, Fin.sum_univ_three, vec,
      show substitution d n 0 = [1] by simp [substitution],
      show substitution d n 1 = [2] by simp [substitution],
      show ((substitution d n 2).count 0 : ℤ) = 2 from congrFun h 0,
      show ((substitution d n 2).count 1 : ℤ) = d + n + 5 from congrFun h 1,
      show ((substitution d n 2).count 2 : ℤ) = d + n + 3 from congrFun h 2]

private def Mark (d n : ℕ) (parent child : Letter) (counts : Letter → ℤ) : Prop :=
  ∃ P Q, substitution d n parent = P ++ child :: Q ∧ pvec P = counts

private lemma mark_short (d n : ℕ) : Mark d n 1 2 (vec 0 0 0) := by
  refine ⟨[], [], by simp [substitution], ?_⟩
  funext a
  fin_cases a <;> simp [vec]

private lemma mark_firstB (d n : ℕ) : Mark d n 2 1 (vec 0 0 0) := by
  refine ⟨[], 2 :: (List.replicate (d + 3) 1 ++ [0, 2, 1, 0, 2] ++
    alternating n ++ List.replicate d 2), ?_, ?_⟩
  · simp [substitution, beforeRun, List.append_assoc]
  · funext a
    fin_cases a <;> simp [vec]

private lemma mark_firstC (d n : ℕ) : Mark d n 2 2 (vec 0 1 0) := by
  refine ⟨[1], List.replicate (d + 3) 1 ++ [0, 2, 1, 0, 2] ++
    alternating n ++ List.replicate d 2, ?_, ?_⟩
  · simp [substitution, beforeRun, List.append_assoc]
  · funext a
    fin_cases a <;> decide

private lemma mark_initialB (d n : ℕ) {j : ℕ} (hj : j < d + 3) :
    Mark d n 2 1 (vec 0 (j + 1) 1) := by
  refine ⟨[1, 2] ++ List.replicate j 1,
    List.replicate (d + 3 - (j + 1)) 1 ++ [0, 2, 1, 0, 2] ++
      alternating n ++ List.replicate d 2, ?_, ?_⟩
  · have hd : d + 3 = j + (d + 3 - (j + 1) + 1) := by omega
    simp only [substitution, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ite_false, beforeRun]
    conv_lhs => rw [hd, List.replicate_add, List.replicate_succ]
    simp [List.append_assoc]
  · funext a
    fin_cases a <;> simp [pvec, vec, List.count_replicate, Nat.cast_add]

private lemma mark_afterFirstA (d n : ℕ) : Mark d n 2 2 (vec 1 (d + 4) 1) := by
  refine ⟨[1, 2] ++ List.replicate (d + 3) 1 ++ [0],
    [1, 0, 2] ++ alternating n ++ List.replicate d 2, ?_, ?_⟩
  · simp [substitution, beforeRun, List.append_assoc]
  · funext a
    fin_cases a <;> simp [pvec, vec, List.count_append, List.count_replicate, Nat.cast_add]
    all_goals omega

private lemma mark_afterSecondA (d n : ℕ) : Mark d n 2 2 (vec 2 (d + 5) 2) := by
  refine ⟨[1, 2] ++ List.replicate (d + 3) 1 ++ [0, 2, 1, 0],
    alternating n ++ List.replicate d 2, ?_, ?_⟩
  · simp [substitution, beforeRun, List.append_assoc]
  · funext a
    fin_cases a <;> simp [pvec, vec, List.count_append, List.count_replicate, Nat.cast_add]
    all_goals omega

private lemma mark_runB (d n : ℕ) {j : ℕ} (hj : j < n) :
    Mark d n 2 1 (vec 2 (d + 5 + j) (3 + j)) := by
  refine ⟨beforeRun d ++ alternating j,
    2 :: (alternating (n - (j + 1)) ++ List.replicate d 2), ?_, ?_⟩
  · have hn : n = j + (n - (j + 1) + 1) := by omega
    simp only [substitution, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ite_false]
    conv_lhs => rw [hn, alternating_add, alternating_succ]
    simp [List.append_assoc]
  · rw [pvec_append, parikh_beforeRun, parikh_alternating]
    funext a
    fin_cases a <;> simp [vec]

private lemma mark_runC (d n : ℕ) {j : ℕ} (hj : j < n) :
    Mark d n 2 2 (vec 2 (d + 6 + j) (3 + j)) := by
  refine ⟨beforeRun d ++ alternating j ++ [1],
    alternating (n - (j + 1)) ++ List.replicate d 2, ?_, ?_⟩
  · have hn : n = j + (n - (j + 1) + 1) := by omega
    simp only [substitution, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ite_false]
    conv_lhs => rw [hn, alternating_add, alternating_succ]
    simp [List.append_assoc]
  · rw [pvec_append, pvec_append, parikh_beforeRun, parikh_alternating]
    funext a
    fin_cases a <;> simp [vec, pvec]
    all_goals omega

private lemma mark_tailC (d n : ℕ) {j : ℕ} (hj : j < d) :
    Mark d n 2 2 (vec 2 (d + n + 5) (n + 3 + j)) := by
  refine ⟨beforeRun d ++ alternating n ++ List.replicate j 2,
    List.replicate (d - (j + 1)) 2, ?_, ?_⟩
  · have hd : d = j + (d - (j + 1) + 1) := by omega
    have hrep : List.replicate d (2 : Letter) =
        List.replicate j 2 ++ 2 :: List.replicate (d - (j + 1)) 2 := by
      conv_lhs => rw [hd, List.replicate_add, List.replicate_succ]
    simp [substitution, hrep, List.append_assoc]
  · rw [pvec_append, pvec_append, parikh_beforeRun, parikh_alternating]
    funext a
    fin_cases a <;> simp [vec, pvec, List.count_replicate] <;> omega

private lemma mark_lastC (d n : ℕ) (hd : 1 ≤ d) :
    Mark d n 2 2 (vec 2 (d + n + 5) (d + n + 2)) := by
  have he : (n + 3 + ((d - 1 : ℕ) : ℤ) : ℤ) = d + n + 2 := by omega
  simpa only [he] using mark_tailC d n (j := d - 1) (by omega)

private lemma mark_penultimateC (d n : ℕ) (hd : 2 ≤ d) :
    Mark d n 2 2 (vec 2 (d + n + 5) (d + n + 1)) := by
  have he : (n + 3 + ((d - 2 : ℕ) : ℤ) : ℤ) = d + n + 1 := by omega
  simpa only [he] using mark_tailC d n (j := d - 2) (by omega)

private lemma mark_directC (d n : ℕ) (hn : 2 ≤ n) :
    Mark d n 2 2 (vec 2 (d + n + 3) n) := by
  by_cases h : n = 2
  · subst n
    change Mark d 2 2 2 (vec 2 ((d : ℤ) + 2 + 3) 2)
    rw [show (d + 2 + 3 : ℤ) = d + 5 by omega]
    exact mark_afterSecondA d 2
  · have he : ((n - 3 : ℕ) : ℤ) + 3 = n := by omega
    have he' : (d + 6 + ((n - 3 : ℕ) : ℤ) : ℤ) = d + n + 3 := by omega
    simpa only [he', add_comm (3 : ℤ), he] using mark_runC d n (j := n - 3) (by omega)

private def packet (a b : Letter) (x y z : ℤ) : Packet := ⟨a, b, vec x y z⟩

private abbrev Path (d n : ℕ) :=
  Relation.ReflTransGen (LiteralOverlapChild (substitution d n))

/-- The two relative origin phases for the C ray, while its letter is C. -/
def anchorPacket (d n : ℕ) (secondPhase : Bool) : OverlapCoordinates (Fin 3) :=
  if secondPhase then packet 2 2 (-2) (-(d + n + 2 : ℤ)) 0
    else packet 2 2 2 (d + n + 3) (-1)

/-- The intermediate B-anchor phase on the same ordered orbit. -/
def shortAnchorPacket (d n : ℕ) (secondPhase : Bool) : OverlapCoordinates (Fin 3) :=
  if secondPhase then packet 1 2 2 (d + n + 3) (-1)
    else packet 1 2 (-2) (-(d + n + 2 : ℤ)) 0

/-- Both routes finish with two actual C children at the same start. -/
def coincidentPacket : OverlapCoordinates (Fin 3) := packet 2 2 0 0 0

private lemma marked_child {d n : ℕ} {a b c e : Letter}
    {x y z px py pz qx qy qz x' y' z' : ℤ}
    (ht : Mark d n a c (vec px py pz)) (hb : Mark d n b e (vec qx qy qz))
    (hx : x' = 2 * z + qx - px)
    (hy : y' = x + (d + n + 5 : ℤ) * z + qy - py)
    (hz : z' = y + (d + n + 3 : ℤ) * z + qz - pz) :
    LiteralOverlapChild (substitution d n) (packet a b x y z) (packet c e x' y' z') := by
  obtain ⟨P, P', hP, hpt⟩ := ht
  obtain ⟨Q, Q', hQ, hpb⟩ := hb
  refine ⟨P, P', Q, Q', hP, hQ, ?_⟩
  change vec x' y' z' = incZ (substitution d n) *ᵥ vec x y z + pvec Q - pvec P
  rw [incidence_vec, hpt, hpb, hx, hy, hz]
  funext i
  fin_cases i <;> simp [vec]

/-- The leftmost anchor and the two interior C marks give the original two-step cycle. -/
theorem anchor_cycle_edges (d n : ℕ) (hd : 2 ≤ d) (secondPhase : Bool) :
    LiteralOverlapChild (substitution d n)
        (anchorPacket d n secondPhase) (shortAnchorPacket d n secondPhase) ∧
      LiteralOverlapChild (substitution d n)
        (shortAnchorPacket d n secondPhase) (anchorPacket d n secondPhase) := by
  cases secondPhase
  · constructor
    · apply marked_child (mark_firstB d n) (mark_firstC d n) <;> omega
    · apply marked_child (mark_short d n) (mark_penultimateC d n hd) <;> omega
  · constructor
    · apply marked_child (mark_firstB d n) (mark_penultimateC d n hd) <;> omega
    · apply marked_child (mark_short d n) (mark_firstC d n) <;> omega

private def swapped (u : Packet) : Packet := ⟨u.bottom, u.top, -u.shift⟩

private lemma swapped_packet (a b : Letter) (x y z : ℤ) :
    swapped (packet a b x y z) = packet b a (-x) (-y) (-z) := by
  change OverlapCoordinates.mk b a (-vec x y z) = OverlapCoordinates.mk b a (vec (-x) (-y) (-z))
  congr 1
  funext i
  fin_cases i <;> simp [vec]

private lemma path_swapped {d n : ℕ} {u v : Packet} (h : Path d n u v) :
    Path d n (swapped u) (swapped v) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨P, P', Q, Q', hP, hQ, hshift⟩ := hstep
    refine ih.tail ⟨Q, Q', P, P', hQ, hP, ?_⟩
    change -_ = incZ (substitution d n) *ᵥ (-_) + pvec P - pvec Q
    rw [hshift, Matrix.mulVec_neg]
    abel

private lemma counter_choice (w N : ℕ) (hw : 0 < w) (hN : w ≤ N) :
    ∃ j q, j < w ∧ 1 ≤ q ∧ N = j + w * q := by
  exact ⟨N % w, N / w, Nat.mod_lt N hw, (Nat.one_le_div_iff hw).mpr hN,
    (Nat.mod_add_div N w).symm⟩

private lemma alternating_counter_exit (d n q : ℕ) (hq : 1 ≤ q)
    (hbound : (d + 1) * q + 2 ≤ n) :
    Path d n (packet 1 2 0 ((d + 1) * q : ℕ) (-1)) coincidentPacket := by
  revert hq hbound
  induction q with
  | zero => omega
  | succ q ih =>
    intro hq hbound
    by_cases hz : q = 0
    · subst q
      have hn : 0 < n := by omega
      have hlast : (d + 6 + ((n - 1 : ℕ) : ℤ) : ℤ) = d + n + 5 := by omega
      have hpos : (3 + ((n - 1 : ℕ) : ℤ) : ℤ) = n + 2 := by omega
      have hm : Mark d n 2 2 (vec 2 (d + n + 5) (n + 2)) := by
        simpa only [hlast, hpos] using mark_runC d n (j := n - 1) (by omega)
      apply Relation.ReflTransGen.single
      unfold coincidentPacket
      apply marked_child (mark_short d n) hm <;> simp <;> omega
    · let h := (d + 1) * (q + 1)
      let h' := (d + 1) * q
      have hs : h = h' + (d + 1) := by simp [h, h', Nat.mul_add]
      have hh' : d + 1 ≤ h' := by
        unfold h'
        exact Nat.le_mul_of_pos_right _ (by omega)
      have hh : h + 2 ≤ n := hbound
      let j := d + n + 1 - h
      have hj : j < n := by dsimp [j]; omega
      have hj' : j + h = d + n + 1 := by dsimp [j]; omega
      have hs₁ : LiteralOverlapChild (substitution d n)
          (packet 1 2 0 h (-1)) (packet 2 1 0 (-(h' : ℤ)) 1) := by
        apply marked_child (mark_short d n) (mark_runB d n hj) <;> simp <;> omega
      have hs₂ := path_swapped (ih (by omega) (by change h' + 2 ≤ n; omega))
      have hzero : swapped coincidentPacket = coincidentPacket := by
        simp [coincidentPacket, swapped_packet]
      rw [hzero, swapped_packet] at hs₂
      exact (Relation.ReflTransGen.single hs₁).trans (by simpa only [neg_zero, neg_neg] using hs₂)

private lemma finish_short_pair (d n : ℕ) :
    Path d n (packet 1 2 (-1) 0 0) coincidentPacket := by
  apply Relation.ReflTransGen.single
  unfold coincidentPacket
  apply marked_child (mark_short d n) (mark_firstC d n) <;> omega

private lemma first_phase (d n : ℕ) (hd : 2 ≤ d) :
    Path d n (anchorPacket d n false) coincidentPacket := by
  simp only [anchorPacket, Bool.false_eq_true, ite_false]
  by_cases hn₀ : n = 0
  · subst n
    apply Relation.ReflTransGen.head _ (finish_short_pair d 0)
    apply marked_child (mark_initialB d 0 (j := 0) (by omega)) (mark_afterFirstA d 0) <;> omega
  by_cases hn₁ : n = 1
  · subst n
    have h : LiteralOverlapChild (substitution d 1)
        (packet 2 2 2 (d + (1 : ℕ) + 3) (-1)) (packet 2 2 (-1) (-1) 1) := by
      apply marked_child (mark_firstC d 1) (mark_afterFirstA d 1) <;> omega
    refine (Relation.ReflTransGen.single h).tail ?_
    unfold coincidentPacket
    apply marked_child (mark_lastC d 1 (by omega)) (mark_firstC d 1) <;> omega
  by_cases hm : n ≤ d + 2
  · have h : LiteralOverlapChild (substitution d n)
        (packet 2 2 2 (d + n + 3) (-1)) (packet 2 1 (-2) (-(d + 3 : ℤ)) 1) := by
      apply marked_child (mark_firstC d n) (mark_initialB d n (j := n) (by omega)) <;> omega
    refine (Relation.ReflTransGen.single h).tail ?_
    unfold coincidentPacket
    apply marked_child (mark_directC d n (by omega)) (mark_short d n) <;> omega
  obtain ⟨j, q, hj, hq, he⟩ := counter_choice (d + 1) (n - 2) (by omega) (by omega)
  let h := (d + 1) * q
  have hsum : n = j + h + 2 := by dsimp [h]; omega
  have h₁ : LiteralOverlapChild (substitution d n) (packet 2 2 2 (d + n + 3) (-1))
      (packet 2 1 (-2) (-(d + h + 3 : ℤ)) 1) := by
    apply marked_child (mark_firstC d n) (mark_initialB d n (j := j + 2) (by omega)) <;> simp
    all_goals omega
  have h₂ : LiteralOverlapChild (substitution d n) (packet 2 1 (-2) (-(d + h + 3 : ℤ)) 1)
      (packet 1 2 0 h (-1)) := by
    apply marked_child (mark_runB d n (j := j) (by omega)) (mark_short d n) <;> simp
    all_goals omega
  exact ((Relation.ReflTransGen.single h₁).tail h₂).trans
    (alternating_counter_exit d n q hq (by change h + 2 ≤ n; omega))

private lemma second_phase (d n : ℕ) (hd : 2 ≤ d) :
    Path d n (anchorPacket d n true) coincidentPacket := by
  simp only [anchorPacket, ite_true]
  by_cases hn : n ≤ 1
  · have h : LiteralOverlapChild (substitution d n) (packet 2 2 (-2) (-(d + n + 2 : ℤ)) 0)
        (packet 2 2 2 (d + n + 2) (-1)) := by
      apply marked_child (mark_firstC d n) (mark_penultimateC d n hd) <;> omega
    by_cases h₀ : n = 0
    · subst n
      have h₂ : LiteralOverlapChild (substitution d 0) (packet 2 2 2 (d + 0 + 2) (-1))
          (packet 2 2 (-1) 0 0) := by
        apply marked_child (mark_firstC d 0) (mark_afterFirstA d 0) <;> omega
      have h₃ : LiteralOverlapChild (substitution d 0) (packet 2 2 (-1) 0 0)
          (packet 1 1 0 0 0) := by
        apply marked_child
          (mark_initialB d 0 (j := 0) (by omega)) (mark_initialB d 0 (j := 1) (by omega)) <;> omega
      refine (((Relation.ReflTransGen.single h).tail h₂).tail h₃).tail ?_
      unfold coincidentPacket
      apply marked_child (mark_short d 0) (mark_short d 0) <;> omega
    · obtain rfl : n = 1 := by omega
      have h₂ : LiteralOverlapChild (substitution d 1) (packet 2 2 2 (d + 1 + 2) (-1))
          (packet 1 2 (-1) 0 0) := by
        apply marked_child (mark_firstB d 1) (mark_afterFirstA d 1) <;> omega
      exact ((Relation.ReflTransGen.single h).tail h₂).trans (finish_short_pair d 1)
  by_cases hm : n ≤ d + 3
  · have h : LiteralOverlapChild (substitution d n) (packet 2 2 (-2) (-(d + n + 2 : ℤ)) 0)
        (packet 1 2 2 (d + 3) (-1)) := by
      apply marked_child (mark_initialB d n (j := n - 1) (by omega))
        (mark_lastC d n (by omega)) <;> simp <;> omega
    refine (Relation.ReflTransGen.single h).tail ?_
    unfold coincidentPacket
    apply marked_child (mark_short d n) (mark_directC d n (by omega)) <;> omega
  obtain ⟨j, q, hj, hq, he⟩ := counter_choice (d + 1) (n - 3) (by omega) (by omega)
  let h := (d + 1) * q
  have hsum : n = j + h + 3 := by dsimp [h]; omega
  have h₁ : LiteralOverlapChild (substitution d n) (packet 2 2 (-2) (-(d + n + 2 : ℤ)) 0)
      (packet 1 2 2 (d + h + 3) (-1)) := by
    apply marked_child (mark_initialB d n (j := j + 2) (by omega))
      (mark_lastC d n (by omega)) <;> simp <;> omega
  have h₂ : LiteralOverlapChild (substitution d n) (packet 1 2 2 (d + h + 3) (-1))
      (packet 2 1 0 (-(h : ℤ)) 1) := by
    apply marked_child (mark_short d n) (mark_runB d n (j := j + 1) (by omega)) <;> simp <;> omega
  have h₃ := path_swapped (alternating_counter_exit d n q hq (by change h + 2 ≤ n; omega))
  have hzero : swapped coincidentPacket = coincidentPacket := by
    simp [coincidentPacket, swapped_packet]
  rw [hzero, swapped_packet] at h₃
  exact ((Relation.ReflTransGen.single h₁).tail h₂).trans (by simpa only [neg_zero, neg_neg] using h₃)

/-- Both phases exit for every number of deficits at least two and every run length. -/
theorem both_phases_literal_exit (d n : ℕ) (hd : 2 ≤ d) (secondPhase : Bool) :
    Relation.ReflTransGen (LiteralOverlapChild (substitution d n))
      (anchorPacket d n secondPhase) coincidentPacket := by
  cases secondPhase
  · exact first_phase d n hd
  · exact second_phase d n hd

/-- The literal exit has strict overlap at every step for the positive scaling lengths. -/
theorem both_phases_strict_exit (d n : ℕ) (hd : 2 ≤ d) (secondPhase : Bool)
    {L : (Fin 3 → ℤ) →+ ℝ} {β : ℝ} (hL : LengthData (substitution d n) L β) :
    ∃ h : (anchorPacket d n secondPhase).Interior L,
      OverlapProductive (substitution d n) L ⟨anchorPacket d n secondPhase, h⟩ := by
  have hi : coincidentPacket.Interior L := by
    have he : coincidentPacket = overlapOf (2, (0 : Fin 3 → ℤ)) (2, 0) := by
      simp [coincidentPacket, packet, overlapOf]
      funext a
      fin_cases a <;> simp [vec]
    rw [he]
    exact overlapOf_self_interior hL _
  obtain ⟨h, hp⟩ := overlap_reach_of_literal_path hL (both_phases_literal_exit d n hd secondPhase) hi
  refine ⟨h, ⟨coincidentPacket, hi⟩, hp, ?_⟩
  constructor
  · rfl
  · funext a
    fin_cases a <;> simp [coincidentPacket, packet, vec]

/-- The intermediate B phase first enters the corresponding C phase. -/
theorem short_anchor_strict_exit (d n : ℕ) (hd : 2 ≤ d) (secondPhase : Bool)
    {L : (Fin 3 → ℤ) →+ ℝ} {β : ℝ} (hL : LengthData (substitution d n) L β) :
    ∃ h : (shortAnchorPacket d n secondPhase).Interior L,
      OverlapProductive (substitution d n) L ⟨shortAnchorPacket d n secondPhase, h⟩ := by
  obtain ⟨hc, htarget, hreach, hzero⟩ := both_phases_strict_exit d n hd secondPhase hL
  have hstep := (anchor_cycle_edges d n hd secondPhase).2
  have hb := literalOverlapChild_source_interior hL hstep hc
  have hentry : OverlapReach (substitution d n) L
      ⟨shortAnchorPacket d n secondPhase, hb⟩ ⟨anchorPacket d n secondPhase, hc⟩ :=
    Relation.ReflTransGen.single hstep
  exact ⟨hb, htarget, hentry.trans hreach, hzero⟩

/-- The companion length functional with lengths `1`, `β`, and `β²`. -/
def companionLength (β : ℝ) : (Fin 3 → ℤ) →+ ℝ where
  toFun v := (v 0 : ℝ) + β * (v 1 : ℝ) + β ^ 2 * (v 2 : ℝ)
  map_zero' := by simp
  map_add' v w := by simp only [Pi.add_apply, Int.cast_add]; ring

/-- A companion incidence of trace `r` has a Perron root `β ∈ (r + 1, r + 2)` of
`X³ - rX² - (r + 2)X - 2`, and the lengths `1`, `β`, `β²` are length data. -/
theorem exists_companion_lengths_of_incidence {σ : Fin 3 → List (Fin 3)} (r : ℕ)
    (hinc : ∀ x y z : ℤ, incZ σ *ᵥ ![x, y, z] = ![2 * z, x + (r + 2 : ℤ) * z, y + (r : ℤ) * z]) :
    ∃ β : ℝ, (r + 1 : ℝ) < β ∧ β ^ 3 = r * β ^ 2 + (r + 2) * β + 2 ∧
      LengthData σ (companionLength β) β := by
  let poly (x : ℝ) := x ^ 3 - r * x ^ 2 - (r + 2) * x - 2
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hc : Continuous poly := by unfold poly; fun_prop
  have hlo : poly (r + 1) = -r - 3 := by unfold poly; ring
  have hhi : poly (r + 2) = (r + 2) ^ 2 - 2 := by unfold poly; ring
  have hz : (0 : ℝ) ∈ Set.Icc (poly (r + 1)) (poly (r + 2)) := by
    rw [hlo, hhi]
    exact ⟨by linarith, by nlinarith⟩
  obtain ⟨β, hβi, hroot⟩ := intermediate_value_Icc
    (by linarith : (r : ℝ) + 1 ≤ r + 2) hc.continuousOn hz
  have hne : β ≠ r + 1 := by rintro rfl; rw [hlo] at hroot; linarith
  have hβ : (r + 1 : ℝ) < β := lt_of_le_of_ne hβi.1 (Ne.symm hne)
  have hcubic : β ^ 3 = r * β ^ 2 + (r + 2) * β + 2 := by
    dsimp [poly] at hroot
    linear_combination hroot
  have hb : 0 < β := by linarith
  refine ⟨β, hβ, hcubic, ⟨hb, ?_, ?_⟩⟩
  · intro v
    have hv : v = ![v 0, v 1, v 2] := by
      funext a
      fin_cases a <;> simp
    conv_lhs => rw [hv, hinc]
    simp [companionLength, Int.cast_add, Int.cast_mul]
    linear_combination -(v 2 : ℝ) * hcubic
  · intro a
    fin_cases a <;> simp [companionLength, pvec] <;> positivity

/-- Construct the positive companion scaling lengths from the cubic root. -/
theorem exists_companion_lengths (d n : ℕ) :
    ∃ β : ℝ, 1 < β ∧ LengthData (substitution d n) (companionLength β) β := by
  obtain ⟨β, hβ, -, hL⟩ := exists_companion_lengths_of_incidence (d + n + 3)
    fun x y z => by
      rw [show ((d + n + 3 : ℕ) : ℤ) + 2 = d + n + 5 by push_cast; ring]
      simpa [vec] using incidence_vec d n x y z
  exact ⟨β, by push_cast at hβ; linarith, hL⟩

/-- The two anchored strict exits with a scaling factor supplied by the companion cubic. -/
theorem exists_both_phases_strict_exit (d n : ℕ) (hd : 2 ≤ d) :
    ∃ β : ℝ, 1 < β ∧ ∀ secondPhase,
      ∃ h : (anchorPacket d n secondPhase).Interior (companionLength β),
        OverlapProductive (substitution d n) (companionLength β)
          ⟨anchorPacket d n secondPhase, h⟩ := by
  obtain ⟨β, hβ, hL⟩ := exists_companion_lengths d n
  exact ⟨β, hβ, fun secondPhase => both_phases_strict_exit d n hd secondPhase hL⟩

end Psc.BHCompanionPeriodicExit
