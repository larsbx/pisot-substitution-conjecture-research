import PscVerif.BetaNumeration
import PscVerif.C4ParameterFamilyPisot
import Mathlib.Tactic.IntervalCases

/-!
# Greedy endpoint expansion for the determinant-two parameter family

The literal substitution has characteristic polynomial
`X^3 - k X^2 - 2 X - 2`. For its expanding real root, the greedy
Rényi expansion of one terminates with digits `[k,2,2]` for `k ≥ 2`,
but with `[2,0,1,0,2]` for `k = 1`. In particular the formal
three-letter companion at `k = 1` is not the greedy β-substitution.

The digit and remainder calculation uses the existing Rényi map and
expansion definitions, at the endpoint `x = 1`. The final theorem is
bound to the existing literal-substitution incidence characteristic
polynomial. No Čech cohomology or topological nonconjugacy theorem is
asserted in this arithmetic module.
-/
set_option autoImplicit false

namespace Psc.ParameterFamilyGreedy

open Psc.BetaNumeration (renyiMap renyiExpansion)

/-- A finite greedy expansion, with the exact first zero remainder. -/
def GreedyFinite (b : ℝ) (digits : List ℕ) : Prop :=
  (List.range digits.length).map (renyiExpansion b 1) = digits ∧
  (renyiMap b)^[digits.length] 1 = 0 ∧
  ∀ n < digits.length, 0 < (renyiMap b)^[n] 1

/-- First termination and greedy digit values uniquely determine the finite list. -/
theorem finite_unique {b : ℝ} {xs ys : List ℕ}
    (hx : GreedyFinite b xs) (hy : GreedyFinite b ys) : xs = ys := by
  have hl : xs.length = ys.length := by
    rcases lt_trichotomy xs.length ys.length with h | h | h
    · have hpos := hy.2.2 xs.length h
      rw [hx.2.1] at hpos
      exact (lt_irrefl 0 hpos).elim
    · exact h
    · have hpos := hx.2.2 ys.length h
      rw [hy.2.1] at hpos
      exact (lt_irrefl 0 hpos).elim
  rw [← hx.1, ← hy.1, hl]

/-- The standard simple-Parry construction from the finite digits: each
non-final image consists of its zeros followed by the successor letter;
the final image consists only of its zeros. The alphabet has exactly the
length of the finite greedy expansion. -/
def simpleParrySubstitution (digits : List ℕ) (a : Fin digits.length) :
    List (Fin digits.length) :=
  List.replicate (digits.get a) ⟨0, Nat.zero_lt_of_lt a.isLt⟩ ++
    if h : a.val + 1 < digits.length then [⟨a.val + 1, h⟩] else []

theorem simpleParryThree (k : ℕ) :
    simpleParrySubstitution [k, 2, 2] =
      (fun (a : Fin 3) =>
        if a = 0 then List.replicate k 0 ++ [1]
        else if a = 1 then [0, 0, 2] else [0, 0]) := by
  funext a
  fin_cases a <;> simp [simpleParrySubstitution, List.replicate_succ]

theorem simpleParryFive :
    simpleParrySubstitution [2, 0, 1, 0, 2] =
      (fun (a : Fin 5) =>
        if a = 0 then [0, 0, 1] else if a = 1 then [2]
        else if a = 2 then [0, 3] else if a = 3 then [4] else [0, 0]) := by
  funext a
  fin_cases a <;> simp [simpleParrySubstitution, List.replicate_succ]

/-- Every subsequent digit is zero after a terminating remainder. -/
theorem zero_tail {b : ℝ} {digits : List ℕ} (h : GreedyFinite b digits) :
    ∀ n, renyiExpansion b 1 (digits.length + n) = 0 := by
  have hz : ∀ n, (renyiMap b)^[digits.length + n] 1 = 0 := by
    intro n
    induction n with
    | zero => simpa using h.2.1
    | succ n ih =>
      rw [Nat.add_succ, Function.iterate_succ_apply', ih]
      simp [renyiMap]
  intro n
  simp [renyiExpansion, hz]

/-- A digit is forced by the specified remainder in `[0,1)`. -/
private theorem greedy_step {b x r : ℝ} {d : ℕ} (h : b * x = (d : ℝ) + r)
    (hr : 0 ≤ r) (hr1 : r < 1) :
    renyiMap b x = r ∧ ⌊b * x⌋₊ = d := by
  constructor
  · rw [renyiMap, h, Int.fract_eq_iff]
    refine ⟨hr, hr1, (d : ℤ), ?_⟩
    push_cast
    ring
  · rw [Nat.floor_eq_iff (by rw [h]; positivity)]
    rw [h]
    exact ⟨by linarith, by linarith⟩

/-- Exact bounds on the initial remainder at every `k ≥ 2`. -/
theorem bounds_ge_two (k : ℕ) (hk : 2 ≤ k) {b : ℝ} (hb2 : 2 < b)
    (hp : b ^ 3 - (k : ℝ) * b ^ 2 - 2 * b - 2 = 0) :
    (k : ℝ) < b ∧ b < (k : ℝ) + 1 ∧ b * (b - k) = 2 + 2 / b := by
  have hb0 : 0 < b := by linarith
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have heq : b * (b - k) = 2 + 2 / b := by
    field_simp
    nlinarith [hp]
  have hr0 : 0 < 2 / b := div_pos (by norm_num) hb0
  have hr1 : 2 / b < 1 := (div_lt_iff₀ hb0).2 (by linarith)
  have hd : 0 < b - k := by
    by_contra! hc
    have hm := mul_nonpos_of_nonneg_of_nonpos hb0.le hc
    linarith
  have hd1 : b - k < 1 := by
    by_contra! hc
    have hm := mul_le_mul_of_nonneg_left hc hb0.le
    linarith
  exact ⟨by linarith, by linarith, heq⟩

/-- Uniform terminating greedy expansion for `k ≥ 2`. -/
theorem greedy_ge_two_trace (k : ℕ) (hk : 2 ≤ k) {b : ℝ} (hb2 : 2 < b)
    (hp : b ^ 3 - (k : ℝ) * b ^ 2 - 2 * b - 2 = 0) :
    GreedyFinite b [k, 2, 2] ∧
    (List.range 4).map (fun n => (renyiMap b)^[n] 1) = [1, b-k, 2/b, 0] := by
  obtain ⟨hbk, hbk1, hr⟩ := bounds_ge_two k hk hb2 hp
  have hb0 : 0 < b := by linarith
  have h20 : 0 < 2 / b := div_pos (by norm_num) hb0
  have h21 : 2 / b < 1 := (div_lt_iff₀ hb0).2 (by linarith)
  have r1 : 0 < b - k := by linarith
  have r1lt : b - k < 1 := by linarith
  obtain ⟨hs1, hd1⟩ := greedy_step (d := k) (b := b) (x := 1) (r := b-k)
    (by ring) r1.le r1lt
  obtain ⟨hs2, hd2⟩ := greedy_step (d := 2) hr h20.le h21
  have hr3 : b * (2 / b) = (2 : ℝ) + 0 := by
    field_simp
    ring
  obtain ⟨hs3, hd3⟩ := greedy_step (d := 2) hr3 (by norm_num) (by norm_num)
  have h1 : (renyiMap b)^[1] 1 = b-k := by simpa using hs1
  have h2 : (renyiMap b)^[2] 1 = 2/b := by
    rw [show 2 = 1+1 by rfl, Function.iterate_succ_apply', h1, hs2]
  have h3 : (renyiMap b)^[3] 1 = 0 := by
    rw [show 3 = 2+1 by rfl, Function.iterate_succ_apply', h2, hs3]
  constructor
  · refine ⟨?_, h3, ?_⟩
    · change [renyiExpansion b 1 0, renyiExpansion b 1 1, renyiExpansion b 1 2] = [k, 2, 2]
      simp only [renyiExpansion, Function.iterate_zero_apply, h1, h2, hd1, hd2, hd3]
    · intro n hn
      simp only [List.length_cons, List.length_nil] at hn
      interval_cases n <;> simp_all
  · change [(renyiMap b)^[0] 1, (renyiMap b)^[1] 1, (renyiMap b)^[2] 1,
      (renyiMap b)^[3] 1] = [1, b-k, 2/b, 0]
    simp only [Function.iterate_zero_apply, h1, h2, h3]

/-- Uniform digits and exact first termination. -/
theorem greedy_ge_two (k : ℕ) (hk : 2 ≤ k) {b : ℝ} (hb2 : 2 < b)
    (hp : b ^ 3 - (k : ℝ) * b ^ 2 - 2 * b - 2 = 0) :
    GreedyFinite b [k, 2, 2] := (greedy_ge_two_trace k hk hb2 hp).1

private theorem cubic_one_mono {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    x ^ 3 - x ^ 2 - 2 * x - 2 ≤ y ^ 3 - y ^ 2 - 2 * y - 2 := by
  have hy : 2 ≤ y := hx.trans hxy
  have hpos : 0 ≤ y ^ 2 + y * x + x ^ 2 - y - x - 2 := by
    nlinarith [sq_nonneg (x - 2), sq_nonneg (y - 2),
      mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hx)]
  have hm := mul_nonneg (sub_nonneg.mpr hxy) hpos
  nlinarith only [hm]

/-- Rational isolating bracket, with no numerical root approximation. -/
theorem bounds_one {b : ℝ} (hb2 : 2 < b)
    (hp : b ^ 3 - b ^ 2 - 2 * b - 2 = 0) :
    (9 : ℝ)/4 < b ∧ b < (23 : ℝ)/10 := by
  constructor
  · by_contra! h
    have hmono := cubic_one_mono hb2.le h
    linarith
  · by_contra! h
    have hmono := cubic_one_mono (by norm_num : (2 : ℝ) ≤ 23/10) h
    linarith

/-- The exceptional endpoint expansion is exactly `20102`. -/
theorem greedy_one_trace {b : ℝ} (hb2 : 2 < b)
    (hp : b ^ 3 - b ^ 2 - 2 * b - 2 = 0) :
    GreedyFinite b [2, 0, 1, 0, 2] ∧
    (List.range 6).map (fun n => (renyiMap b)^[n] 1) =
      [1, b-2, b^2-2*b, -b^2+2*b+1, b^2-b-2, 0] := by
  obtain ⟨hlo, hhi⟩ := bounds_one hb2 hp
  have hb0 : 0 < b := by linarith
  let r1 : ℝ := b - 2
  let r2 : ℝ := b ^ 2 - 2*b
  let r3 : ℝ := -b ^ 2 + 2*b + 1
  let r4 : ℝ := b ^ 2 - b - 2
  have h12 : b * r1 = 0 + r2 := by dsimp [r1, r2]; ring
  have h23 : b * r2 = 1 + r3 := by dsimp [r2, r3]; nlinarith only [hp]
  have h34 : b * r3 = 0 + r4 := by dsimp [r3, r4]; nlinarith only [hp]
  have h45 : b * r4 = 2 + 0 := by dsimp [r4]; nlinarith only [hp]
  have hr1 : 0 < r1 ∧ r1 < 1 := by dsimp [r1]; constructor <;> linarith
  have hr2 : 0 < r2 ∧ r2 < 1 := by
    dsimp [r2]
    constructor
    · nlinarith [mul_pos hb0 (sub_pos.mpr hb2)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hhi.le)
        (show 0 ≤ b - 2 by linarith)]
  have hr3 : 0 < r3 ∧ r3 < 1 := by dsimp [r3, r2] at *; constructor <;> linarith
  have hr4 : 0 < r4 ∧ r4 < 1 := by
    have hd : r4 = 2/b := by
      apply (eq_div_iff (ne_of_gt hb0)).2
      linarith
    rw [hd]
    exact ⟨div_pos (by norm_num) hb0, (div_lt_iff₀ hb0).2 (by linarith)⟩
  obtain ⟨hs1, hd1⟩ := greedy_step (d := 2) (b := b) (x := 1) (r := r1)
    (by dsimp [r1]; ring) hr1.1.le hr1.2
  obtain ⟨hs2, hd2⟩ := greedy_step (b := b) (x := r1) (d := 0) (by simpa using h12) hr2.1.le hr2.2
  obtain ⟨hs3, hd3⟩ := greedy_step (b := b) (x := r2) (d := 1) (by simpa using h23) hr3.1.le hr3.2
  obtain ⟨hs4, hd4⟩ := greedy_step (b := b) (x := r3) (d := 0) (by simpa using h34) hr4.1.le hr4.2
  obtain ⟨hs5, hd5⟩ := greedy_step (b := b) (x := r4) (r := 0) (d := 2) (by simpa using h45) (by norm_num) (by norm_num)
  have h1 : (renyiMap b)^[1] 1 = r1 := by simpa using hs1
  have h2 : (renyiMap b)^[2] 1 = r2 := by
    rw [show 2 = 1+1 by rfl, Function.iterate_succ_apply', h1, hs2]
  have h3 : (renyiMap b)^[3] 1 = r3 := by
    rw [show 3 = 2+1 by rfl, Function.iterate_succ_apply', h2, hs3]
  have h4 : (renyiMap b)^[4] 1 = r4 := by
    rw [show 4 = 3+1 by rfl, Function.iterate_succ_apply', h3, hs4]
  have h5 : (renyiMap b)^[5] 1 = 0 := by
    rw [show 5 = 4+1 by rfl, Function.iterate_succ_apply', h4, hs5]
  constructor
  · refine ⟨?_, h5, ?_⟩
    · change [renyiExpansion b 1 0, renyiExpansion b 1 1, renyiExpansion b 1 2,
        renyiExpansion b 1 3, renyiExpansion b 1 4] = [2, 0, 1, 0, 2]
      simp only [renyiExpansion, Function.iterate_zero_apply, h1, h2, h3, h4, hd1, hd2, hd3, hd4, hd5]
    · intro n hn
      simp only [List.length_cons, List.length_nil] at hn
      interval_cases n <;> simp_all
  · change [(renyiMap b)^[0] 1, (renyiMap b)^[1] 1, (renyiMap b)^[2] 1,
      (renyiMap b)^[3] 1, (renyiMap b)^[4] 1, (renyiMap b)^[5] 1] =
      [1, r1, r2, r3, r4, 0]
    simp only [Function.iterate_zero_apply, h1, h2, h3, h4, h5]

/-- Exceptional digits and exact first termination. -/
theorem greedy_one {b : ℝ} (hb2 : 2 < b)
    (hp : b ^ 3 - b ^ 2 - 2 * b - 2 = 0) :
    GreedyFinite b [2, 0, 1, 0, 2] := (greedy_one_trace hb2 hp).1

/-- Literal incidence source binding, with its exceptional expansion intact. -/
theorem greedy_of_literal_root (k : ℕ) (hk : 1 ≤ k) {b : ℝ} (hb2 : 2 < b)
    (hp : Polynomial.aeval (b : ℂ) (Psc.ParameterFamilyPisot.incidenceQ k).charpoly = 0) :
    GreedyFinite b (if k = 1 then [2, 0, 1, 0, 2] else [k, 2, 2]) := by
  rw [Psc.ParameterFamilyPisot.charpoly_eq, Psc.ParameterFamilyPisot.aeval_polynomial] at hp
  have hb : b ^ 3 - (k : ℝ) * b ^ 2 - 2 * b - 2 = 0 := by exact_mod_cast hp
  by_cases h : k = 1
  · subst k
    simp only [Nat.cast_one, one_mul] at hb
    simpa using greedy_one hb2 hb
  · have hk2 : 2 ≤ k := by omega
    simpa [h] using greedy_ge_two k hk2 hb2 hb

/-- Any finite greedy endpoint packet for the expanding literal incidence
root must have precisely the claimed digits (and therefore alphabet size). -/
theorem literal_root_digits_unique (k : ℕ) (hk : 1 ≤ k) {b : ℝ} (hb2 : 2 < b)
    (hp : Polynomial.aeval (b : ℂ) (Psc.ParameterFamilyPisot.incidenceQ k).charpoly = 0)
    {digits : List ℕ} (hd : GreedyFinite b digits) :
    digits = if k = 1 then [2, 0, 1, 0, 2] else [k, 2, 2] :=
  finite_unique hd (greedy_of_literal_root k hk hb2 hp)

/-- Existence of the expanding root, with the exact greedy endpoint digits of its
actual literal incidence polynomial. -/
theorem exists_greedy_of_literal_root (k : ℕ) (hk : 1 ≤ k) :
    ∃ b : ℝ, 2 < b ∧
      Polynomial.aeval (b : ℂ) (Psc.ParameterFamilyPisot.incidenceQ k).charpoly = 0 ∧
      GreedyFinite b (if k = 1 then [2, 0, 1, 0, 2] else [k, 2, 2]) := by
  obtain ⟨b, hb, hp, _⟩ := Psc.ParameterFamilyPisot.pisot k hk
  exact ⟨b, hb, hp, greedy_of_literal_root k hk hb hp⟩

/-- Adversarial control: the three-digit same-cubic companion at `k = 1`
cannot be the greedy endpoint expansion. -/
theorem not_three_digit_at_one {b : ℝ} (hb2 : 2 < b)
    (hp : b ^ 3 - b ^ 2 - 2 * b - 2 = 0) :
    ¬ GreedyFinite b [1, 2, 2] := by
  intro hf
  have hg := greedy_one hb2 hp
  have h1 := congrArg List.head? hf.1
  have h2 := congrArg List.head? hg.1
  change some (renyiExpansion b 1 0) = some 1 at h1
  change some (renyiExpansion b 1 0) = some 2 at h2
  simp at h1 h2
  omega

end Psc.ParameterFamilyGreedy
