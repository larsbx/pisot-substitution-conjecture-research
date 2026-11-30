import PscVerif.BetaMetallic
import PscVerif.BetaRepresentation
import Mathlib.Tactic.IntervalCases

/-!
# The seven-state carry contract for the metallic bases

The contract is `finite-math-kernels/docs/beta-numeration-carry-contract-2026-11-27.md`
(ladder rows BC1–BC3). For `m ≥ 1`, `β = β_m` and digit streams `d, e` over
`{0,…,m}`, the carry `c₀ = 0`, `c_{n+1} = β cₙ + dₙ - eₙ` is kept in exact integer
coordinates `c = a + b β`, with step `(a, b) ↦ (b + d - e, a + m b)` (`step`, `carry`).
The carrier is the seven states `(0,0), ±(1,0), ±(-m,1), ±(1-m,1)`, i.e. the reals
`0, ±1, ±β⁻¹, ±(1+β⁻¹)` (`InCarrier`).

Proved here:

* `value_eq_iff`: two `{0,…,m}` streams have equal value iff every carry lies in the
  carrier (infinite acceptance; no terminal- or recurrent-zero condition);
* `finite_value_eq_iff`: for words padded by zeros after `n`, equality iff the carries
  stay in the carrier up to `n` and `cₙ = 0` (terminal zero);
* `collision_iff`: distinct streams of equal value iff infinite acceptance plus a sticky
  digit divergence (`Diverged`);
* controls: `finite_collision` (`100 = 0m1`), `infinite_collision` (`10^∞ = (0m)^∞`,
  accepted although the carry never returns to zero), `prefix_acceptance_insufficient`.

Necessity uses the tail bound `|cₙ| ≤ m/(β-1) = 1 + β⁻¹` and the strict conjugate bound
`|c'ₙ| < β + 1` (`abs_cj_carry_lt`), which together leave exactly the carrier
(`inCarrier_of_bounds`). Sufficiency: `re cₙ + (tail difference) = βⁿ (value difference)`
with both terms bounded, so the value difference vanishes (`eq_zero_of_expanding`).
No minimality, general-Pisot or decidability novelty is claimed (Frougny).
Source decision: `docs/beta-numeration-research-route-2026-11-27.md`.
-/

set_option autoImplicit false

namespace Psc.BetaCarry

open Psc.BetaNumeration Psc.BetaMetallic

variable (m : ℕ)

/-- One carry step: `a + b β ↦ β (a + b β) + d - e`. -/
def step (c : ℤ × ℤ) (d e : ℕ) : ℤ × ℤ := (c.2 + d - e, c.1 + m * c.2)

/-- The carry after the first `n` digit pairs. -/
def carry (d e : ℕ → ℕ) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | n + 1 => step m (carry d e n) (d n) (e n)

/-- The seven-state carrier `0, ±1, ±β⁻¹, ±(1+β⁻¹)`. -/
def InCarrier (c : ℤ × ℤ) : Prop :=
  c = (0, 0) ∨ c = (1, 0) ∨ c = (-1, 0) ∨ c = (-(m : ℤ), 1) ∨ c = ((m : ℤ), -1) ∨
    c = (1 - (m : ℤ), 1) ∨ c = ((m : ℤ) - 1, -1)

/-- The real embedding `a + b β`. -/
noncomputable def re (c : ℤ × ℤ) : ℝ := c.1 + c.2 * beta m

/-- The conjugate embedding `a + b β'`, `β' = m - β = -β⁻¹`. -/
noncomputable def cj (c : ℤ × ℤ) : ℝ := c.1 + c.2 * ((m : ℝ) - beta m)

/-- The digits differ somewhere before `n`; sticky by construction. -/
def Diverged (d e : ℕ → ℕ) (n : ℕ) : Prop := ∃ i < n, d i ≠ e i

variable {m}

theorem carry_zero (d e : ℕ → ℕ) : carry m d e 0 = (0, 0) := rfl

theorem carry_succ (d e : ℕ → ℕ) (n : ℕ) :
    carry m d e (n + 1) = step m (carry m d e n) (d n) (e n) := rfl

theorem re_step (c : ℤ × ℤ) (d e : ℕ) :
    re m (step m c d e) = beta m * re m c + d - e := by
  simp only [re, step]
  push_cast
  linear_combination (-(c.2 : ℝ)) * beta_sq m

theorem cj_step (c : ℤ × ℤ) (d e : ℕ) :
    cj m (step m c d e) = ((m : ℝ) - beta m) * cj m c + d - e := by
  simp only [cj, step]
  push_cast
  linear_combination (-(c.2 : ℝ)) * beta_sq m

theorem Diverged.mono {d e : ℕ → ℕ} {n n' : ℕ} (h : Diverged d e n) (hn : n ≤ n') :
    Diverged d e n' :=
  let ⟨i, hi, hne⟩ := h
  ⟨i, by omega, hne⟩

theorem ne_iff_diverged {d e : ℕ → ℕ} : d ≠ e ↔ ∃ n, Diverged d e n := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact ⟨i + 1, i, by omega, hi⟩
  · rintro ⟨n, i, -, hi⟩ rfl
    exact hi rfl

section Bounds

variable (hm : 1 ≤ m)
include hm

/-- `re cₙ + (tail difference at n) = βⁿ · (value difference)`. -/
theorem re_carry_add_tail {d e : ℕ → ℕ} (hd : Bounded m d) (he : Bounded m e) (n : ℕ) :
    re m (carry m d e n) + (value (beta m) (shift d n) - value (beta m) (shift e n)) =
      beta m ^ n * (value (beta m) d - value (beta m) e) := by
  have hβ := one_lt_beta hm
  induction n with
  | zero => simp [carry_zero, re]
  | succ n ih =>
    rw [carry_succ, re_step, pow_succ]
    have h1 := mul_value_shift hβ hd n
    have h2 := mul_value_shift hβ he n
    linear_combination beta m * ih - h1 + h2

/-- The strict conjugate bound from zero: `|c'ₙ| ≤ (β+1)(1 - β⁻ⁿ) < β + 1`. -/
theorem abs_cj_carry_le {d e : ℕ → ℕ} (hd : Bounded m d) (he : Bounded m e) (n : ℕ) :
    |cj m (carry m d e n)| ≤ (beta m + 1) * (1 - (beta m)⁻¹ ^ n) := by
  have hβ := one_lt_beta hm
  have hr := rinv_pos hβ
  have hsub := beta_sub m hm
  have hrβ : (beta m)⁻¹ * beta m = 1 := inv_mul_cancel₀ (by linarith)
  induction n with
  | zero => simp [carry_zero, cj]
  | succ n ih =>
    rw [carry_succ, cj_step, show (m : ℝ) - beta m = -(beta m)⁻¹ by linarith]
    have hde : |((d n : ℝ) - e n)| ≤ m := by
      have h1 : (d n : ℝ) ≤ m := by exact_mod_cast hd n
      have h2 : (e n : ℝ) ≤ m := by exact_mod_cast he n
      have h3 : (0 : ℝ) ≤ d n := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ e n := Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith
    calc |-(beta m)⁻¹ * cj m (carry m d e n) + d n - e n|
        = |-(beta m)⁻¹ * cj m (carry m d e n) + ((d n : ℝ) - e n)| := by rw [add_sub_assoc]
      _ ≤ |-(beta m)⁻¹ * cj m (carry m d e n)| + |((d n : ℝ) - e n)| := abs_add_le _ _
      _ = (beta m)⁻¹ * |cj m (carry m d e n)| + |((d n : ℝ) - e n)| := by
          rw [abs_mul, abs_neg, abs_of_pos hr]
      _ ≤ (beta m)⁻¹ * ((beta m + 1) * (1 - (beta m)⁻¹ ^ n)) + m :=
          add_le_add (mul_le_mul_of_nonneg_left ih hr.le) hde
      _ = (beta m + 1) * (1 - (beta m)⁻¹ ^ (n + 1)) := by
          rw [pow_succ]
          linear_combination hrβ - hsub

theorem abs_cj_carry_lt {d e : ℕ → ℕ} (hd : Bounded m d) (he : Bounded m e) (n : ℕ) :
    |cj m (carry m d e n)| < beta m + 1 := by
  have hβ := one_lt_beta hm
  have hpow := pow_pos (rinv_pos hβ) n
  calc |cj m (carry m d e n)| ≤ (beta m + 1) * (1 - (beta m)⁻¹ ^ n) :=
        abs_cj_carry_le hm hd he n
    _ < beta m + 1 := by nlinarith [mul_pos (by linarith : (0 : ℝ) < beta m + 1) hpow]

/-- **Lattice classification**: the two bounds leave exactly the seven carrier states. -/
theorem inCarrier_of_bounds {c : ℤ × ℤ} (h1 : |re m c| ≤ 1 + (beta m)⁻¹)
    (h2 : |cj m c| < beta m + 1) : InCarrier m c := by
  obtain ⟨a, b⟩ := c
  have hβ := one_lt_beta hm
  have hr := rinv_pos hβ
  have hr1 := rinv_lt_one hβ
  have hsub : beta m - m = (beta m)⁻¹ := beta_sub m hm
  have hrβ : (beta m)⁻¹ * beta m = 1 := inv_mul_cancel₀ (by linarith)
  have hβ0 : 0 < beta m := by linarith
  have hsum : 2 ≤ beta m + (beta m)⁻¹ := by nlinarith [sq_nonneg (beta m - 1), hrβ, hβ0]
  simp only [re, cj] at h1 h2
  rw [abs_le] at h1
  rw [abs_lt] at h2
  obtain ⟨h1l, h1u⟩ := h1
  obtain ⟨h2l, h2u⟩ := h2
  have hcj : ((m : ℝ) - beta m) = -(beta m)⁻¹ := by linarith
  rw [hcj] at h2l h2u
  -- `re - cj = b (β + β⁻¹)` bounds `b`.
  have hb_le : b ≤ 1 := by
    by_contra hb
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : (2 : ℤ) ≤ b)
    have := mul_le_mul_of_nonneg_right hb2 (by linarith : (0 : ℝ) ≤ beta m + (beta m)⁻¹)
    nlinarith
  have hb_ge : -1 ≤ b := by
    by_contra hb
    have hb2 : (b : ℝ) ≤ -2 := by exact_mod_cast (by omega : b ≤ (-2 : ℤ))
    have := mul_le_mul_of_nonneg_right hb2 (by linarith : (0 : ℝ) ≤ beta m + (beta m)⁻¹)
    nlinarith
  simp only [InCarrier, Prod.mk.injEq]
  interval_cases b
  · -- `b = -1`: `a ∈ {m - 1, m}`.
    have ha1 : ((m : ℤ) - 1 : ℝ) ≤ a := by push_cast at h1l ⊢; linarith
    have ha2 : (a : ℝ) < (m : ℤ) + 1 := by push_cast at h2u ⊢; linarith
    have ha1' : (m : ℤ) - 1 ≤ a := by exact_mod_cast ha1
    have ha2' : a < (m : ℤ) + 1 := by exact_mod_cast ha2
    omega
  · -- `b = 0`: `a ∈ {-1, 0, 1}`.
    have ha1 : (-2 : ℝ) < a := by push_cast at h1l; linarith
    have ha2 : (a : ℝ) < 2 := by push_cast at h1u; linarith
    have ha1' : (-2 : ℤ) < a := by exact_mod_cast ha1
    have ha2' : a < (2 : ℤ) := by exact_mod_cast ha2
    omega
  · -- `b = 1`: `a ∈ {-m, 1 - m}`.
    have ha1 : (a : ℝ) ≤ 1 - (m : ℤ) := by push_cast at h1u ⊢; linarith
    have ha2 : (-(m : ℤ) - 1 : ℝ) < a := by push_cast at h2l ⊢; linarith
    have ha1' : a ≤ 1 - (m : ℤ) := by exact_mod_cast ha1
    have ha2' : -(m : ℤ) - 1 < a := by exact_mod_cast ha2
    omega

/-- Carrier states have real value of size at most `1 + β⁻¹`. -/
theorem abs_re_le_of_inCarrier {c : ℤ × ℤ} (hc : InCarrier m c) :
    |re m c| ≤ 1 + (beta m)⁻¹ := by
  have hr := rinv_pos (one_lt_beta hm)
  have hsub : beta m - m = (beta m)⁻¹ := beta_sub m hm
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [re]
    push_cast
    rw [abs_le]
    constructor <;> linarith

/-- The only carrier state of real value zero is the origin. -/
theorem eq_zero_of_re_eq_zero {c : ℤ × ℤ} (hc : InCarrier m c) (h : re m c = 0) : c = (0, 0) := by
  have hr := rinv_pos (one_lt_beta hm)
  have hsub : beta m - m = (beta m)⁻¹ := beta_sub m hm
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  all_goals
    exfalso
    simp only [re] at h
    push_cast at h
    linarith

/-! ## The contract -/

/-- **Carry criterion** (infinite acceptance): equal values iff every carry is in the
carrier. -/
theorem value_eq_iff {d e : ℕ → ℕ} (hd : Bounded m d) (he : Bounded m e) :
    value (beta m) d = value (beta m) e ↔ ∀ n, InCarrier m (carry m d e n) := by
  have hβ := one_lt_beta hm
  have htop : (m : ℝ) / (beta m - 1) = 1 + (beta m)⁻¹ := by
    have := top_sub_one hm; linarith
  have htail : ∀ n, |value (beta m) (shift d n) - value (beta m) (shift e n)| ≤ 1 + (beta m)⁻¹ := by
    intro n
    have h1 := value_nonneg hβ (shift d n)
    have h2 := value_nonneg hβ (shift e n)
    have h3 := value_le_of_le hβ (hd.shift n)
    have h4 := value_le_of_le hβ (he.shift n)
    rw [htop] at h3 h4
    rw [abs_le]
    constructor <;> linarith
  constructor
  · intro hv n
    apply inCarrier_of_bounds hm _ (abs_cj_carry_lt hm hd he n)
    have h := re_carry_add_tail hm hd he n
    rw [hv, sub_self, mul_zero] at h
    have : re m (carry m d e n) = -(value (beta m) (shift d n) - value (beta m) (shift e n)) := by
      linarith
    rw [this, abs_neg]
    exact htail n
  · intro hc
    have hG : re m (carry m d e 0) + (value (beta m) (shift d 0) - value (beta m) (shift e 0)) = 0 :=
      eq_zero_of_expanding hβ
        (G := fun n => re m (carry m d e n) +
          (value (beta m) (shift d n) - value (beta m) (shift e n)))
        (C := 2 * (1 + (beta m)⁻¹))
        (fun n => by
          show re m (carry m d e (n + 1)) +
              (value (beta m) (shift d (n + 1)) - value (beta m) (shift e (n + 1))) =
            beta m * (re m (carry m d e n) +
              (value (beta m) (shift d n) - value (beta m) (shift e n)))
          rw [re_carry_add_tail hm hd he, re_carry_add_tail hm hd he, pow_succ]
          ring)
        (fun n => by
          show |re m (carry m d e n) +
              (value (beta m) (shift d n) - value (beta m) (shift e n))| ≤ 2 * (1 + (beta m)⁻¹)
          calc _ ≤ |re m (carry m d e n)| +
                |value (beta m) (shift d n) - value (beta m) (shift e n)| := abs_add_le _ _
            _ ≤ (1 + (beta m)⁻¹) + (1 + (beta m)⁻¹) :=
                add_le_add (abs_re_le_of_inCarrier hm (hc n)) (htail n)
            _ = 2 * (1 + (beta m)⁻¹) := by ring)
    rw [carry_zero, shift_zero, shift_zero] at hG
    simp only [re, Int.cast_zero, zero_mul, add_zero, zero_add] at hG
    linarith

/-- **Finite words** (terminal zero): streams vanishing from `n` on have equal value iff
the carries stay in the carrier up to `n` and `cₙ = 0`. -/
theorem finite_value_eq_iff {d e : ℕ → ℕ} (hd : Bounded m d) (he : Bounded m e) {n : ℕ}
    (hdz : ∀ i, n ≤ i → d i = 0) (hez : ∀ i, n ≤ i → e i = 0) :
    value (beta m) d = value (beta m) e ↔
      (∀ k ≤ n, InCarrier m (carry m d e k)) ∧ carry m d e n = (0, 0) := by
  have hβ := one_lt_beta hm
  have hsd : shift d n = fun _ => 0 := funext fun k => hdz _ (by omega)
  have hse : shift e n = fun _ => 0 := funext fun k => hez _ (by omega)
  have key := re_carry_add_tail hm hd he n
  rw [hsd, hse, value_zero, sub_self, add_zero] at key
  constructor
  · intro hv
    have hall := (value_eq_iff hm hd he).mp hv
    refine ⟨fun k _ => hall k, eq_zero_of_re_eq_zero hm (hall n) ?_⟩
    rw [key, hv, sub_self, mul_zero]
  · rintro ⟨-, hc⟩
    rw [hc] at key
    simp only [re, Int.cast_zero, zero_mul, add_zero] at key
    have hpow : beta m ^ n ≠ 0 := pow_ne_zero _ (by linarith)
    have := (mul_eq_zero.mp key.symm).resolve_left hpow
    linarith

/-- **Collisions**: distinct streams of equal value iff infinite acceptance plus a
digit divergence. -/
theorem collision_iff {d e : ℕ → ℕ} (hd : Bounded m d) (he : Bounded m e) :
    (value (beta m) d = value (beta m) e ∧ d ≠ e) ↔
      (∀ n, InCarrier m (carry m d e n)) ∧ ∃ n, Diverged d e n := by
  rw [value_eq_iff hm hd he, ne_iff_diverged]

/-- Uniqueness read through the carrier: no other stream has an accepted carry run. -/
theorem isUnique_iff_carrier {d : ℕ → ℕ} :
    IsUnique (beta m) m d ↔ Bounded m d ∧
      ∀ e, Bounded m e → (∀ n, InCarrier m (carry m e d n)) → e = d :=
  ⟨fun ⟨hd, h⟩ => ⟨hd, fun e he hc => h e he ((value_eq_iff hm he hd).mpr hc)⟩,
    fun ⟨hd, h⟩ => ⟨hd, fun e he hv => h e he ((value_eq_iff hm he hd).mp hv)⟩⟩

end Bounds

/-! ## Controls -/

/-- `1 0 0`. -/
def w100 : ℕ → ℕ := fun i => if i = 0 then 1 else 0

/-- `0 m 1`. -/
def w0m1 (k : ℕ) : ℕ → ℕ := fun i => if i = 1 then k else if i = 2 then 1 else 0

/-- `1 0^∞`. -/
def oneZeros : ℕ → ℕ := fun i => if i = 0 then 1 else 0

/-- `(0 m)^∞`. -/
def zeroM (k : ℕ) : ℕ → ℕ := fun i => if i % 2 = 1 then k else 0

/-- `0^N 1 0^∞`. -/
def spike (N : ℕ) : ℕ → ℕ := fun i => if i = N then 1 else 0

theorem carry_oneZeros_zeroM (k : ℕ) :
    carry m oneZeros (zeroM m) (2 * k + 1) = (1, 0) ∧
      carry m oneZeros (zeroM m) (2 * k + 2) = (-(m : ℤ), 1) := by
  induction k with
  | zero =>
    have c1 : carry m oneZeros (zeroM m) 1 = (1, 0) := by
      show step m (carry m oneZeros (zeroM m) 0) (oneZeros 0) (zeroM m 0) = _
      simp [carry_zero, step, oneZeros, zeroM]
    have c2 : carry m oneZeros (zeroM m) 2 = (-(m : ℤ), 1) := by
      show step m (carry m oneZeros (zeroM m) 1) (oneZeros 1) (zeroM m 1) = _
      rw [c1]
      simp [step, oneZeros, zeroM]
    exact ⟨c1, c2⟩
  | succ k ih =>
    have c1 : carry m oneZeros (zeroM m) (2 * (k + 1) + 1) = (1, 0) := by
      show step m (carry m oneZeros (zeroM m) (2 * k + 2)) (oneZeros (2 * k + 2))
        (zeroM m (2 * k + 2)) = _
      rw [ih.2]
      simp only [step, oneZeros, zeroM, if_neg (show 2 * k + 2 ≠ 0 by omega),
        if_neg (show ¬ ((2 * k + 2) % 2 = 1) by omega)]
      simp
    refine ⟨c1, ?_⟩
    show step m (carry m oneZeros (zeroM m) (2 * (k + 1) + 1)) (oneZeros (2 * (k + 1) + 1))
      (zeroM m (2 * (k + 1) + 1)) = _
    rw [c1]
    simp only [step, oneZeros, zeroM, if_neg (show 2 * (k + 1) + 1 ≠ 0 by omega),
      if_pos (show (2 * (k + 1) + 1) % 2 = 1 by omega)]
    simp

theorem carry_spike {N k : ℕ} (hk : k ≤ N) : carry m (fun _ => 0) (spike N) k = (0, 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [carry_succ, ih (by omega)]
    simp only [step, spike, if_neg (show k ≠ N by omega)]
    simp

section Controls

variable (hm : 1 ≤ m)
include hm

/-- The finite collision `100 = 0m1`: accepted with terminal zero at `n = 3`. -/
theorem finite_collision : value (beta m) w100 = value (beta m) (w0m1 m) := by
  have hb1 : Bounded m w100 := fun i => by unfold w100; split_ifs <;> omega
  have hb2 : Bounded m (w0m1 m) := fun i => by unfold w0m1; split_ifs <;> omega
  have c1 : carry m w100 (w0m1 m) 1 = (1, 0) := by
    show step m (carry m w100 (w0m1 m) 0) (w100 0) (w0m1 m 0) = _
    simp [carry_zero, step, w100, w0m1]
  have c2 : carry m w100 (w0m1 m) 2 = (-(m : ℤ), 1) := by
    show step m (carry m w100 (w0m1 m) 1) (w100 1) (w0m1 m 1) = _
    rw [c1]
    simp [step, w100, w0m1]
  have c3 : carry m w100 (w0m1 m) 3 = (0, 0) := by
    show step m (carry m w100 (w0m1 m) 2) (w100 2) (w0m1 m 2) = _
    rw [c2]
    simp [step, w100, w0m1]
  refine (finite_value_eq_iff hm hb1 hb2 (n := 3) (fun i hi => ?_) (fun i hi => ?_)).mpr
    ⟨fun k hk => ?_, c3⟩
  · simp only [w100]; rw [if_neg (by omega)]
  · simp only [w0m1]; rw [if_neg (by omega), if_neg (by omega)]
  · interval_cases k
    · exact Or.inl rfl
    · rw [c1]; exact Or.inr (Or.inl rfl)
    · rw [c2]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [c3]; exact Or.inl rfl

/-- The infinite collision `1 0^∞ = (0 m)^∞`: accepted at every prefix although the
carry never returns to zero after the divergence at position `0`. -/
theorem infinite_collision :
    value (beta m) oneZeros = value (beta m) (zeroM m) ∧ oneZeros ≠ zeroM m ∧
      ∀ n, 1 ≤ n → carry m oneZeros (zeroM m) n ≠ (0, 0) := by
  have hb1 : Bounded m oneZeros := fun i => by unfold oneZeros; split_ifs <;> omega
  have hb2 : Bounded m (zeroM m) := fun i => by unfold zeroM; split_ifs <;> omega
  have hform : ∀ n, 1 ≤ n → carry m oneZeros (zeroM m) n = (1, 0) ∨
      carry m oneZeros (zeroM m) n = (-(m : ℤ), 1) := by
    intro n hn
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' n
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      right
      rw [hk, show 2 * (j + 1) = 2 * j + 2 by ring]
      exact (carry_oneZeros_zeroM j).2
    · left
      rw [hk]
      exact (carry_oneZeros_zeroM k).1
  refine ⟨(value_eq_iff hm hb1 hb2).mpr fun n => ?_, fun h => ?_, fun n hn => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl rfl
    · rcases hform n hn with h | h <;> rw [h]
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · have := congrFun h 0
    simp [oneZeros, zeroM] at this
  · rcases hform n hn with h | h <;> rw [h] <;> simp

/-- Acceptance of any finite prefix does not imply equality: `0^∞` and `0^N 1 0^∞`
have accepted carries up to `N` but different values. -/
theorem prefix_acceptance_insufficient (N : ℕ) :
    ∃ d e : ℕ → ℕ, Bounded m d ∧ Bounded m e ∧ (∀ k ≤ N, InCarrier m (carry m d e k)) ∧
      value (beta m) d ≠ value (beta m) e := by
  have he : Bounded m (spike N) := fun i => by unfold spike; split_ifs <;> omega
  have hzero : Bounded m (fun _ => 0) := fun _ => Nat.zero_le _
  refine ⟨fun _ => 0, spike N, hzero, he, fun k hk => by rw [carry_spike hk]; exact Or.inl rfl,
    fun hv => ?_⟩
  have h := (finite_value_eq_iff hm hzero he (n := N + 1) (fun _ _ => rfl)
    (fun i hi => by simp only [spike]; rw [if_neg (by omega)])).mp hv
  have h2 := h.2
  rw [carry_succ, carry_spike le_rfl] at h2
  simp [step, spike] at h2

end Controls

end Psc.BetaCarry
