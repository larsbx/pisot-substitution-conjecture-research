import PscVerif.BetaMetallicClassification
import PscVerif.WordComplexity
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# How many golden-ratio expansions a number has (Sidorov–Vershik)

With `φ = beta 1` and digits `{0,1}`, `Expansions x` is the set of streams of value `x`;
it is nonempty exactly on `[0, φ]` (`exists_value_eq`). Proved here:

* `countable_iff`: for `x ∈ [0, φ]`, `Expansions x` is countable iff `x ∈ ℤ[φ]`;
* `not_countable_of_not_inZPhi`, `sdig_injective`: off `ℤ[φ]` an explicit injection
  `(ℕ → Bool) ↪ Expansions x` (continuum many expansions);
* `eventuallyPeriodic_of_val`: on `ℤ[φ]` every expansion is eventually periodic,
  with eventual period at most 2;
* `infinite_of_mem`: every `x ∈ (0, φ)` has infinitely many expansions.

Continuum: steer the orbit `y ↦ φ y - d` through `(0, φ)`. The choice of `d` is free
exactly on the switch region `[φ⁻¹, 1]`, and the `k`-th visit reads bit `k` of `s`.
Off `ℤ[φ]` the orbit never meets `0, φ⁻¹, 1, φ`, so it returns to the switch region
infinitely often (otherwise `y` or `φ - y` grows by `φ` while staying bounded:
`eq_zero_of_expanding`).

`ℤ[φ]`: write the tail values `a + b φ`, so `(a, b) ↦ (b - d, a + b)`. The conjugate
`a + b (1 - φ)` contracts by `φ - 1` and is eventually at most `4` in absolute value.
That leaves the seven states `0, 1, φ⁻¹, φ, 2-φ, 3-φ, 2φ-2` (`inS7_of_bounds`), whose
transitions end in `0^∞`, `1^∞` or `(10)^∞`.

Classical (Sidorov–Vershik 1998; Sidorov 2003). Formalized without a novelty claim.
Source decision: `docs/beta-numeration-research-route-2026-11-27.md`.
-/

set_option autoImplicit false

namespace Psc.BetaGolden

open Psc.BetaNumeration Psc.BetaMetallic Psc.WordComplexity

local notation "φ" => beta 1

/-! ## The golden ratio -/

theorem phi_sq : φ ^ 2 = φ + 1 := by
  have h := beta_sq 1
  rw [Nat.cast_one, one_mul] at h
  exact h

theorem one_lt_phi : 1 < φ := one_lt_beta le_rfl

theorem phi_pos : 0 < φ := beta_pos le_rfl

theorem phi_inv : φ⁻¹ = φ - 1 := by
  have h := beta_sub 1 le_rfl
  rw [Nat.cast_one] at h
  exact h.symm

theorem phi_lt : φ < 13 / 8 := by nlinarith [phi_sq, one_lt_phi]

theorem lt_phi : 8 / 5 < φ := by nlinarith [phi_sq, one_lt_phi]

theorem top_eq : ((1 : ℕ) : ℝ) / (φ - 1) = φ := by
  have h := top_sub_one (m := 1) le_rfl
  rw [phi_inv] at h
  linarith

theorem value_le_phi {d : ℕ → ℕ} (hd : Bounded 1 d) : value φ d ≤ φ :=
  (value_le_of_le one_lt_phi hd).trans_eq top_eq

/-- The `{0,1}` streams of golden value `x`. -/
def Expansions (x : ℝ) : Set (ℕ → ℕ) := {d | Bounded 1 d ∧ value φ d = x}

/-- `x ∈ ℤ[φ]`. -/
def InZPhi (x : ℝ) : Prop := ∃ a b : ℤ, x = a + b * φ

theorem inZPhi_zero : InZPhi 0 := ⟨0, 0, by simp⟩

theorem inZPhi_phi : InZPhi φ := ⟨0, 1, by simp⟩

/-- `ℤ[φ]` is closed under the inverse step `φ y - c ↦ y`. -/
theorem inZPhi_of_step {y : ℝ} {c : ℕ} (h : InZPhi (φ * y - c)) : InZPhi y := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨b - a - c, a + c, ?_⟩
  push_cast
  linear_combination (φ - 1) * h - (y - b) * phi_sq

/-! ## Steering through the switch region -/

/-- Both digits are admissible at `y` exactly when `φ⁻¹ ≤ y ≤ 1`. -/
def Sw (y : ℝ) : Prop := φ - 1 ≤ y ∧ y ≤ 1

/-- A bit as a digit. -/
def bitDigit (b : Bool) : ℕ := if b then 1 else 0

theorem bitDigit_true : bitDigit true = 1 := by simp [bitDigit]

theorem bitDigit_false : bitDigit false = 0 := by simp [bitDigit]

theorem bitDigit_injective : Function.Injective bitDigit := by
  intro a b h
  cases a <;> cases b <;> simp_all [bitDigit]

open Classical in
/-- The digit at `y`: the bit on the switch region, the forced digit elsewhere. -/
noncomputable def digitOf (y : ℝ) (b : Bool) : ℕ :=
  if Sw y then bitDigit b else if y < φ - 1 then 0 else 1

theorem digitOf_sw {y : ℝ} (h : Sw y) (b : Bool) : digitOf y b = bitDigit b := by
  unfold digitOf; rw [if_pos h]

theorem digitOf_low {y : ℝ} (h : ¬ Sw y) (hy : y < φ - 1) (b : Bool) : digitOf y b = 0 := by
  unfold digitOf; rw [if_neg h, if_pos hy]

theorem digitOf_high {y : ℝ} (h : ¬ Sw y) (hy : ¬ y < φ - 1) (b : Bool) :
    digitOf y b = 1 := by
  unfold digitOf; rw [if_neg h, if_neg hy]

theorem digitOf_le (y : ℝ) (b : Bool) : digitOf y b ≤ 1 := by
  unfold digitOf
  split_ifs
  · cases b
    · rw [bitDigit_false]; omega
    · rw [bitDigit_true]
  · omega
  · omega

/-- One step keeps the orbit in `[0, φ]`. -/
theorem step_mem {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ φ) (b : Bool) :
    0 ≤ φ * y - digitOf y b ∧ φ * y - digitOf y b ≤ φ := by
  have hsq := phi_sq
  have hp := one_lt_phi
  have k0 := mul_le_mul_of_nonneg_left h0 phi_pos.le
  have k1 := mul_le_mul_of_nonneg_left h1 phi_pos.le
  unfold digitOf
  split_ifs with hs hl
  · have k2 := mul_le_mul_of_nonneg_left hs.1 phi_pos.le
    have k3 := mul_le_mul_of_nonneg_left hs.2 phi_pos.le
    cases b
    · rw [bitDigit_false, Nat.cast_zero]; constructor <;> linarith
    · rw [bitDigit_true, Nat.cast_one]; constructor <;> linarith
  · have k2 := mul_le_mul_of_nonneg_left hl.le phi_pos.le
    rw [Nat.cast_zero]; constructor <;> linarith
  · have hy : 1 ≤ y := by
      unfold Sw at hs; push_neg at hs; exact (hs (not_lt.mp hl)).le
    have k2 := mul_le_mul_of_nonneg_left hy phi_pos.le
    rw [Nat.cast_one]; constructor <;> linarith

open Classical in
/-- Orbit and switch counter: the `k`-th switch visit reads `s k`. -/
noncomputable def steer (x : ℝ) (s : ℕ → Bool) : ℕ → ℝ × ℕ
  | 0 => (x, 0)
  | n + 1 => (φ * (steer x s n).1 - digitOf (steer x s n).1 (s (steer x s n).2),
      (steer x s n).2 + if Sw (steer x s n).1 then 1 else 0)

/-- The steered orbit. -/
noncomputable def orb (x : ℝ) (s : ℕ → Bool) (n : ℕ) : ℝ := (steer x s n).1

/-- Switch visits before time `n`. -/
noncomputable def ctr (x : ℝ) (s : ℕ → Bool) (n : ℕ) : ℕ := (steer x s n).2

/-- The steered digits. -/
noncomputable def sdig (x : ℝ) (s : ℕ → Bool) (n : ℕ) : ℕ := digitOf (orb x s n) (s (ctr x s n))

section Steer

variable {x : ℝ} {s : ℕ → Bool}

theorem orb_zero : orb x s 0 = x := rfl

theorem ctr_zero : ctr x s 0 = 0 := rfl

theorem orb_succ (n : ℕ) : orb x s (n + 1) = φ * orb x s n - sdig x s n := rfl

open Classical in
theorem ctr_succ (n : ℕ) : ctr x s (n + 1) = ctr x s n + if Sw (orb x s n) then 1 else 0 := rfl

theorem ctr_sw {n : ℕ} (h : Sw (orb x s n)) : ctr x s (n + 1) = ctr x s n + 1 := by
  rw [ctr_succ, if_pos h]

theorem ctr_not {n : ℕ} (h : ¬ Sw (orb x s n)) : ctr x s (n + 1) = ctr x s n := by
  rw [ctr_succ, if_neg h, add_zero]

theorem ctr_le_succ (n : ℕ) : ctr x s n ≤ ctr x s (n + 1) := by
  by_cases h : Sw (orb x s n)
  · rw [ctr_sw h]; omega
  · rw [ctr_not h]

theorem sdig_bounded : Bounded 1 (sdig x s) := fun _ => digitOf_le _ _

variable (hx0 : 0 ≤ x) (hx1 : x ≤ φ) (hxz : ¬ InZPhi x)
include hx0 hx1 hxz

/-- The orbit stays in `[0, φ] \ ℤ[φ]`. -/
theorem orb_mem (n : ℕ) : 0 ≤ orb x s n ∧ orb x s n ≤ φ ∧ ¬ InZPhi (orb x s n) := by
  induction n with
  | zero => exact ⟨hx0, hx1, hxz⟩
  | succ n ih =>
    obtain ⟨a0, a1, a2⟩ := ih
    obtain ⟨b0, b1⟩ := step_mem a0 a1 (s (ctr x s n))
    rw [orb_succ]
    exact ⟨b0, b1, fun h => a2 (inZPhi_of_step h)⟩

/-- The steered digits expand `x`. -/
theorem value_sdig : value φ (sdig x s) = x := by
  have hb : Bounded 1 (sdig x s) := sdig_bounded
  have hG : ∀ n, orb x s (n + 1) - value φ (shift (sdig x s) (n + 1)) =
      φ * (orb x s n - value φ (shift (sdig x s) n)) := by
    intro n
    have h := mul_value_shift one_lt_phi hb n
    rw [orb_succ]
    linear_combination h
  have hC : ∀ n, |orb x s n - value φ (shift (sdig x s) n)| ≤ φ := by
    intro n
    have v0 := value_nonneg one_lt_phi (shift (sdig x s) n)
    have v1 := value_le_phi (hb.shift n)
    have o := orb_mem hx0 hx1 hxz (s := s) n
    rw [abs_le]; constructor <;> linarith [o.1, o.2.1]
  have h0 : orb x s 0 - value φ (shift (sdig x s) 0) = 0 :=
    eq_zero_of_expanding one_lt_phi
      (G := fun n => orb x s n - value φ (shift (sdig x s) n)) hG hC
  rw [shift_zero, orb_zero] at h0
  linarith

/-- The orbit returns to the switch region infinitely often. -/
theorem sw_frequently (N : ℕ) : ∃ n, N ≤ n ∧ Sw (orb x s n) := by
  by_contra hno
  push_neg at hno
  have hmem := orb_mem hx0 hx1 hxz (s := s)
  have hsq := phi_sq
  have hp := one_lt_phi
  have hpl := phi_lt
  have hns : ∀ k, ¬ Sw (orb x s (N + k)) := fun k => hno _ (Nat.le_add_right _ _)
  have hout : ∀ k, orb x s (N + k) < φ - 1 ∨ 1 < orb x s (N + k) := by
    intro k
    have := hns k
    unfold Sw at this
    by_contra h
    push_neg at h
    exact this ⟨h.1, h.2⟩
  rcases hout 0 with hl | hu
  · have hlow : ∀ k, orb x s (N + k) < φ - 1 := by
      intro k
      induction k with
      | zero => exact hl
      | succ k ih =>
        have hd : sdig x s (N + k) = 0 := digitOf_low (hns k) ih _
        have e : orb x s (N + k + 1) = φ * orb x s (N + k) := by
          rw [orb_succ, hd, Nat.cast_zero, sub_zero]
        have h1 : orb x s (N + k + 1) < 1 := by
          rw [e]; nlinarith [mul_lt_mul_of_pos_left ih phi_pos]
        rcases hout (k + 1) with h | h
        · exact h
        · exact absurd h (not_lt.mpr h1.le)
    have hG : ∀ k, orb x s (N + k + 1) = φ * orb x s (N + k) := fun k => by
      have hd : sdig x s (N + k) = 0 := digitOf_low (hns k) (hlow k) _
      rw [orb_succ, hd, Nat.cast_zero, sub_zero]
    have hC : ∀ k, |orb x s (N + k)| ≤ φ := fun k =>
      abs_le.mpr ⟨by linarith [(hmem (N + k)).1], (hmem (N + k)).2.1⟩
    have h0 : orb x s (N + 0) = 0 :=
      eq_zero_of_expanding hp (G := fun k => orb x s (N + k)) hG hC
    exact (hmem (N + 0)).2.2 (by rw [h0]; exact inZPhi_zero)
  · have hup : ∀ k, 1 < orb x s (N + k) := by
      intro k
      induction k with
      | zero => exact hu
      | succ k ih =>
        have hd : sdig x s (N + k) = 1 := digitOf_high (hns k) (not_lt.mpr (by linarith)) _
        have e : orb x s (N + k + 1) = φ * orb x s (N + k) - 1 := by
          rw [orb_succ, hd, Nat.cast_one]
        have h1 : φ - 1 < orb x s (N + k + 1) := by
          rw [e]; nlinarith [mul_lt_mul_of_pos_left ih phi_pos]
        rcases hout (k + 1) with h | h
        · exact absurd h (not_lt.mpr h1.le)
        · exact h
    have hG : ∀ k, φ - orb x s (N + k + 1) = φ * (φ - orb x s (N + k)) := fun k => by
      have hd : sdig x s (N + k) = 1 :=
        digitOf_high (hns k) (not_lt.mpr (by linarith [hup k])) _
      rw [orb_succ, hd, Nat.cast_one]
      linear_combination (-1 : ℝ) * phi_sq
    have hC : ∀ k, |φ - orb x s (N + k)| ≤ φ := fun k =>
      abs_le.mpr ⟨by linarith [(hmem (N + k)).2.1], by linarith [(hmem (N + k)).1]⟩
    have h0 : φ - orb x s (N + 0) = 0 :=
      eq_zero_of_expanding hp (G := fun k => φ - orb x s (N + k)) hG hC
    exact (hmem (N + 0)).2.2 (by rw [show orb x s (N + 0) = φ by linarith]; exact inZPhi_phi)

theorem ctr_unbounded (k : ℕ) : ∃ n, k ≤ ctr x s n := by
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm, hsw⟩ := sw_frequently hx0 hx1 hxz (s := s) n
    refine ⟨m + 1, ?_⟩
    rw [ctr_sw hsw]
    have := (monotone_nat_of_le_succ (ctr_le_succ (x := x) (s := s))) hm
    omega

omit hx0 hx1 hxz in
theorem exists_switch_ctr (n : ℕ) :
    ∀ k, k < ctr x s n → ∃ j, Sw (orb x s j) ∧ ctr x s j = k := by
  induction n with
  | zero => intro k hk; rw [ctr_zero] at hk; omega
  | succ n ih =>
    intro k hk
    by_cases h : Sw (orb x s n)
    · rw [ctr_sw h] at hk
      by_cases hk' : k < ctr x s n
      · exact ih k hk'
      · exact ⟨n, h, by omega⟩
    · rw [ctr_not h] at hk
      exact ih k hk

end Steer

/-- Distinct bit streams steer to distinct expansions. -/
theorem sdig_injective {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ φ) (hxz : ¬ InZPhi x) :
    Function.Injective (sdig x) := by
  intro s t h
  have hst : ∀ n, steer x s n = steer x t n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have ho : orb x s n = orb x t n := congrArg Prod.fst ih
      have hc : ctr x s n = ctr x t n := congrArg Prod.snd ih
      have e1 : orb x s (n + 1) = orb x t (n + 1) := by
        rw [orb_succ, orb_succ, congrFun h n, ho]
      have e2 : ctr x s (n + 1) = ctr x t (n + 1) := by
        rw [ctr_succ, ctr_succ, ho, hc]
      exact Prod.ext e1 e2
  funext k
  obtain ⟨n0, hn0⟩ := ctr_unbounded hx0 hx1 hxz (s := s) (k + 1)
  obtain ⟨n, hsw, hk⟩ := exists_switch_ctr (x := x) (s := s) n0 k (by omega)
  have ho : orb x t n = orb x s n := (congrArg Prod.fst (hst n)).symm
  have hc : ctr x t n = ctr x s n := (congrArg Prod.snd (hst n)).symm
  have hd : sdig x s n = sdig x t n := congrFun h n
  simp only [sdig, ho, hc, hk, digitOf_sw hsw] at hd
  exact bitDigit_injective hd

/-- Off `ℤ[φ]`: continuum many expansions. -/
theorem not_countable_of_not_inZPhi {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ φ) (hxz : ¬ InZPhi x) :
    ¬ (Expansions x).Countable :=
  not_countable_of_nat_bool (sdig x) (sdig_injective hx0 hx1 hxz)
    fun _ => ⟨sdig_bounded, value_sdig hx0 hx1 hxz⟩

/-! ## Eventually periodic words are countable -/

/-- Read a word from a preperiod, a period and the first `q + p` letters. -/
def periodicDecode (c : ℕ × ℕ × List ℕ) (n : ℕ) : ℕ :=
  c.2.2.getD (if n < c.1 then n else c.1 + (n - c.1) % c.2.1) 0

theorem getD_range_map (u : ℕ → ℕ) {N i : ℕ} (h : i < N) :
    ((List.range N).map u).getD i 0 = u i := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  simp

theorem periodic_iter {u : ℕ → ℕ} {q p : ℕ} (hu : ∀ n, q ≤ n → u (n + p) = u n) :
    ∀ t k, q ≤ k → u (k + p * t) = u k := by
  intro t
  induction t with
  | zero => intro k _; simp
  | succ t ih =>
    intro k hk
    rw [show k + p * (t + 1) = (k + p * t) + p by ring,
      hu _ (hk.trans (Nat.le_add_right k (p * t))), ih k hk]

theorem countable_eventuallyPeriodic : {u : ℕ → ℕ | EventuallyPeriodic u}.Countable := by
  refine (Set.countable_range periodicDecode).mono ?_
  rintro u ⟨q, p, hp, hu⟩
  refine ⟨(q, p, (List.range (q + p)).map u), funext fun n => ?_⟩
  simp only [periodicDecode]
  split_ifs with h
  · exact getD_range_map u (by omega)
  · rw [getD_range_map u (N := q + p) (i := q + (n - q) % p)
      (by have := Nat.mod_lt (n - q) hp; omega)]
    have e : n = q + (n - q) % p + p * ((n - q) / p) := by
      have := Nat.mod_add_div (n - q) p
      generalize p * ((n - q) / p) = M at this ⊢
      generalize (n - q) % p = R at this ⊢
      omega
    calc u (q + (n - q) % p) = u (q + (n - q) % p + p * ((n - q) / p)) :=
          (periodic_iter hu _ _ (Nat.le_add_right _ _)).symm
      _ = u n := by rw [← e]

/-! ## Tails in `ℤ[φ]` -/

/-- Tail coordinates: `a + b φ ↦ φ (a + b φ) - d = (b - d) + (a + b) φ`. -/
def pairs (p : ℤ × ℤ) (d : ℕ → ℕ) : ℕ → ℤ × ℤ
  | 0 => p
  | n + 1 => ((pairs p d n).2 - d n, (pairs p d n).1 + (pairs p d n).2)

/-- The real embedding `a + b φ`. -/
noncomputable def pval (p : ℤ × ℤ) : ℝ := p.1 + p.2 * φ

/-- The conjugate embedding `a + b (1 - φ)`. -/
noncomputable def pcnj (p : ℤ × ℤ) : ℝ := p.1 + p.2 - p.2 * φ

section Pairs

variable {p : ℤ × ℤ} {d : ℕ → ℕ}

theorem pairs_fst_succ (p : ℤ × ℤ) (d : ℕ → ℕ) (n : ℕ) :
    (pairs p d (n + 1)).1 = (pairs p d n).2 - d n := rfl

theorem pairs_snd_succ (p : ℤ × ℤ) (d : ℕ → ℕ) (n : ℕ) :
    (pairs p d (n + 1)).2 = (pairs p d n).1 + (pairs p d n).2 := rfl

theorem digit_eq (p : ℤ × ℤ) (d : ℕ → ℕ) (n : ℕ) :
    (d n : ℤ) = (pairs p d n).2 - (pairs p d (n + 1)).1 := by
  rw [pairs_fst_succ]; ring

theorem tail_pairs (hd : Bounded 1 d) (hv : value φ d = pval p) (n : ℕ) :
    value φ (shift d n) = pval (pairs p d n) := by
  induction n with
  | zero => rw [shift_zero]; exact hv
  | succ n ih =>
    have h := mul_value_shift one_lt_phi hd n
    rw [ih] at h
    simp only [pval, pairs_fst_succ, pairs_snd_succ] at h ⊢
    push_cast
    linear_combination (-1 : ℝ) * h + ((pairs p d n).2 : ℝ) * phi_sq

theorem pcnj_succ (n : ℕ) :
    pcnj (pairs p d (n + 1)) = (1 - φ) * pcnj (pairs p d n) - d n := by
  simp only [pcnj, pairs_fst_succ, pairs_snd_succ]
  push_cast
  linear_combination (-((pairs p d n).2 : ℝ)) * phi_sq

theorem abs_pcnj_succ (hd : Bounded 1 d) (n : ℕ) :
    |pcnj (pairs p d (n + 1))| ≤ (φ - 1) * |pcnj (pairs p d n)| + 1 := by
  rw [pcnj_succ]
  have hr : 0 ≤ φ - 1 := by linarith [one_lt_phi]
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self (pcnj (pairs p d n))) hr
  have h2 := mul_le_mul_of_nonneg_left (neg_abs_le (pcnj (pairs p d n))) hr
  have hd1 : ((d n : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hd n
  have hd0 : (0 : ℝ) ≤ d n := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

/-- The conjugate is eventually at most `4` in absolute value. -/
theorem eventually_pcnj (hd : Bounded 1 d) :
    ∃ N, ∀ n, N ≤ n → |pcnj (pairs p d n)| ≤ 4 := by
  have hr0 : 0 ≤ φ - 1 := by linarith [one_lt_phi]
  have hr1 : φ - 1 < 1 := by linarith [phi_lt]
  have hpl := phi_lt
  have hb : ∀ n, |pcnj (pairs p d n)| ≤ (φ - 1) ^ n * |pcnj p| + 3 := by
    intro n
    induction n with
    | zero =>
      show |pcnj p| ≤ (φ - 1) ^ 0 * |pcnj p| + 3
      rw [pow_zero, one_mul]; linarith
    | succ n ih =>
      have h := abs_pcnj_succ (p := p) hd n
      have h3 := mul_le_mul_of_nonneg_left ih hr0
      rw [pow_succ]
      linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < 1 / (|pcnj p| + 1) by positivity) hr1
  rw [lt_div_iff₀ (by positivity)] at hN
  refine ⟨N, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base =>
    have h := hb N
    have := pow_nonneg hr0 N
    linarith
  | succ n _ ih =>
    have h := abs_pcnj_succ (p := p) hd n
    have h3 := mul_le_mul_of_nonneg_left ih hr0
    linarith

end Pairs

/-- The seven tail states `0, 1, φ⁻¹, φ, 2-φ, 3-φ, 2φ-2`. -/
def InS7 (a b : ℤ) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 1) ∨ (a = 0 ∧ b = 1) ∨
    (a = 2 ∧ b = -1) ∨ (a = 3 ∧ b = -1) ∨ (a = -2 ∧ b = 2)

/-- The absorbing states `0` and `φ`. -/
def ZP (a b : ℤ) : Prop := (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1)

/-- The two-cycle `1 ↔ φ⁻¹`. -/
def OI (a b : ℤ) : Prop := (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 1)

/-- The targets of non-absorbing transitions: `1, φ⁻¹, 2φ-2`. -/
def ICO (a b : ℤ) : Prop := OI a b ∨ (a = -2 ∧ b = 2)

/-- Value in `[0, φ]` and conjugate in `[-4, 4]` leave exactly seven states. -/
theorem inS7_of_bounds {a b : ℤ} (h0 : 0 ≤ (a : ℝ) + b * φ) (h1 : (a : ℝ) + b * φ ≤ φ)
    (h2 : -4 ≤ (a : ℝ) + b - b * φ) (h3 : (a : ℝ) + b - b * φ ≤ 4) : InS7 a b := by
  have hl := lt_phi
  have hu := phi_lt
  have hk1 : -4 ≤ 2 * a + b := by
    have : ((-4 : ℤ) : ℝ) ≤ ((2 * a + b : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hk2 : 2 * a + b < 6 := by
    have : ((2 * a + b : ℤ) : ℝ) < ((6 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hb1 : -1 ≤ b := by
    by_contra h
    have h' : (b : ℝ) ≤ -2 := by exact_mod_cast (show b ≤ -2 by omega)
    have := mul_le_mul_of_nonneg_right h' (show (0 : ℝ) ≤ 2 * φ - 1 by linarith)
    linarith
  have hb2 : b ≤ 2 := by
    by_contra h
    have h' : (3 : ℝ) ≤ b := by exact_mod_cast (show 3 ≤ b by omega)
    have := mul_le_mul_of_nonneg_right h' (show (0 : ℝ) ≤ 2 * φ - 1 by linarith)
    linarith
  have ha1 : -3 ≤ a := by omega
  have ha2 : a ≤ 3 := by omega
  unfold InS7
  interval_cases a <;> interval_cases b <;>
    first
    | omega
    | (exfalso; push_cast at h0 h1 h2 h3; linarith)

theorem zp_step {a b a' b' : ℤ} {c : ℕ} (hc : c ≤ 1) (he1 : a' = b - c) (he2 : b' = a + b)
    (h' : InS7 a' b') (hz : ZP a b) : a' = a ∧ b' = b := by
  unfold InS7 at h'; unfold ZP at hz; omega

theorem ico_step {a b a' b' : ℤ} {c : ℕ} (hc : c ≤ 1) (he1 : a' = b - c) (he2 : b' = a + b)
    (h : InS7 a b) (h' : InS7 a' b') (hz : ¬ ZP a' b') : ICO a' b' := by
  unfold InS7 at h h'; unfold ZP at hz; unfold ICO OI; omega

theorem oi_step {a b a' b' : ℤ} {c : ℕ} (hc : c ≤ 1) (he1 : a' = b - c) (he2 : b' = a + b)
    (h : ICO a b) (h' : InS7 a' b') (hz : ¬ ZP a' b') : OI a' b' := by
  unfold ICO OI at h; unfold InS7 at h'; unfold ZP at hz; unfold OI; omega

theorem oi_two {a b a' b' a'' b'' : ℤ} {c c' : ℕ} (hc : c ≤ 1) (hc' : c' ≤ 1)
    (he1 : a' = b - c) (he2 : b' = a + b) (he3 : a'' = b' - c') (he4 : b'' = a' + b')
    (h : OI a b) (hz : ¬ ZP a' b') (hz' : ¬ ZP a'' b'') : a'' = a ∧ b'' = b := by
  unfold OI at h; unfold ZP at hz hz'; omega

section Analysis

variable {p : ℤ × ℤ} {d : ℕ → ℕ} (hd : Bounded 1 d) (hv : value φ d = pval p)
include hd hv

theorem eventually_inS7 : ∃ N, ∀ n, N ≤ n → InS7 (pairs p d n).1 (pairs p d n).2 := by
  obtain ⟨N, hN⟩ := eventually_pcnj (p := p) hd
  refine ⟨N, fun n hn => ?_⟩
  have ht := tail_pairs hd hv n
  have h0 : 0 ≤ pval (pairs p d n) := by rw [← ht]; exact value_nonneg one_lt_phi _
  have h1 : pval (pairs p d n) ≤ φ := by rw [← ht]; exact value_le_phi (hd.shift n)
  obtain ⟨h2, h3⟩ := abs_le.mp (hN n hn)
  simp only [pval] at h0 h1
  simp only [pcnj] at h2 h3
  exact inS7_of_bounds h0 h1 h2 h3

/-- Eventually absorbed in `0` or `φ`, or eventually on the two-cycle `1 ↔ φ⁻¹`. -/
theorem dichotomy : ∃ M, (ZP (pairs p d M).1 (pairs p d M).2 ∧
    ∀ k, pairs p d (M + k) = pairs p d M) ∨
    ∀ k, OI (pairs p d (M + k)).1 (pairs p d (M + k)).2 ∧
      pairs p d (M + k + 2) = pairs p d (M + k) := by
  obtain ⟨N, hN⟩ := eventually_inS7 hd hv
  by_cases hz : ∃ n, N ≤ n ∧ ZP (pairs p d n).1 (pairs p d n).2
  · obtain ⟨n, hn, hzn⟩ := hz
    refine ⟨n, Or.inl ⟨hzn, fun k => ?_⟩⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      have hzk : ZP (pairs p d (n + k)).1 (pairs p d (n + k)).2 := by rw [ih]; exact hzn
      obtain ⟨e1, e2⟩ := zp_step (hd (n + k)) (pairs_fst_succ p d (n + k))
        (pairs_snd_succ p d (n + k)) (hN (n + k + 1) (by omega)) hzk
      rw [← ih]
      exact Prod.ext e1 e2
  · push_neg at hz
    refine ⟨N + 2, Or.inr fun k => ?_⟩
    rw [show N + 2 + k = N + k + 2 by omega]
    have h1 := ico_step (hd (N + k)) (pairs_fst_succ p d (N + k)) (pairs_snd_succ p d (N + k))
      (hN (N + k) (by omega)) (hN (N + k + 1) (by omega)) (hz (N + k + 1) (by omega))
    have h2 := oi_step (hd (N + k + 1)) (pairs_fst_succ p d (N + k + 1))
      (pairs_snd_succ p d (N + k + 1)) h1 (hN (N + k + 2) (by omega)) (hz (N + k + 2) (by omega))
    have h3 := oi_two (hd (N + k + 2)) (hd (N + k + 3)) (pairs_fst_succ p d (N + k + 2))
      (pairs_snd_succ p d (N + k + 2)) (pairs_fst_succ p d (N + k + 3))
      (pairs_snd_succ p d (N + k + 3)) h2 (hz (N + k + 3) (by omega)) (hz (N + k + 4) (by omega))
    exact ⟨h2, Prod.ext h3.1 h3.2⟩

/-- On `ℤ[φ]` every expansion is eventually periodic. -/
theorem eventuallyPeriodic_of_val : EventuallyPeriodic d := by
  obtain ⟨M, h | h⟩ := dichotomy hd hv
  · refine ⟨M, 1, one_pos, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have e1 := digit_eq p d (M + k)
    have e2 := digit_eq p d (M + k + 1)
    have h0 : pairs p d (M + k) = pairs p d M := h.2 k
    have h1 : pairs p d (M + k + 1) = pairs p d M := h.2 (k + 1)
    have h2 : pairs p d (M + k + 1 + 1) = pairs p d M := h.2 (k + 2)
    rw [h0, h1] at e1
    rw [h1, h2] at e2
    exact_mod_cast e2.trans e1.symm
  · refine ⟨M, 2, two_pos, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have e1 := digit_eq p d (M + k)
    have e2 := digit_eq p d (M + k + 2)
    have ha : pairs p d (M + k + 2) = pairs p d (M + k) := (h k).2
    have hb : pairs p d (M + k + 1 + 2) = pairs p d (M + k + 1) := (h (k + 1)).2
    rw [ha] at e2
    rw [show M + k + 2 + 1 = M + k + 1 + 2 by omega, hb] at e2
    exact_mod_cast e2.trans e1.symm

end Analysis

/-- On `ℤ[φ]`: countably many expansions. -/
theorem countable_of_inZPhi {x : ℝ} (hx : InZPhi x) : (Expansions x).Countable := by
  obtain ⟨a, b, rfl⟩ := hx
  exact countable_eventuallyPeriodic.mono fun d hd =>
    eventuallyPeriodic_of_val (p := (a, b)) hd.1 hd.2

/-- **Sidorov–Vershik.** On `[0, φ]`, countably many expansions iff `x ∈ ℤ[φ]`. -/
theorem countable_iff {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ φ) :
    (Expansions x).Countable ↔ InZPhi x :=
  ⟨fun hc => by
    by_contra hz
    exact not_countable_of_not_inZPhi hx0 hx1 hz hc, countable_of_inZPhi⟩

/-! ## Infinitely many expansions on `(0, φ)` -/

/-- A tail `0` or `φ` reached from inside `(0, φ)` passes through `φ⁻¹` or `1`. -/
theorem exists_special {d : ℕ → ℕ} (hd : Bounded 1 d) (h0 : 0 < value φ d)
    (h1 : value φ d < φ) {n : ℕ} (hn : value φ (shift d n) = 0 ∨ value φ (shift d n) = φ) :
    ∃ k, value φ (shift d k) = φ - 1 ∨ value φ (shift d k) = 1 := by
  induction n with
  | zero =>
    rw [shift_zero] at hn
    rcases hn with h | h <;> linarith
  | succ n ih =>
    by_cases hprev : value φ (shift d n) = 0 ∨ value φ (shift d n) = φ
    · exact ih hprev
    · push_neg at hprev
      refine ⟨n, ?_⟩
      have hm := mul_value_shift one_lt_phi hd n
      have hne := phi_pos.ne'
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hd n) with hdn | hdn
      · rw [hdn, Nat.cast_zero, zero_add] at hm
        rcases hn with h | h
        · rw [h] at hm
          exact absurd ((mul_eq_zero.mp hm).resolve_left hne) hprev.1
        · rw [h] at hm
          right
          have : φ * (value φ (shift d n) - 1) = 0 := by linear_combination hm
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)
      · rw [hdn, Nat.cast_one] at hm
        rcases hn with h | h
        · rw [h, add_zero] at hm
          left
          have : φ * (value φ (shift d n) - (φ - 1)) = 0 := by linear_combination hm - phi_sq
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)
        · rw [h] at hm
          have : φ * (value φ (shift d n) - φ) = 0 := by linear_combination hm - phi_sq
          exact absurd (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)) hprev.2

/-- `(01)^k 1 0^∞`, all of value `φ⁻¹`. -/
def tk : ℕ → ℕ → ℕ
  | 0 => cons 1 fun _ => 0
  | k + 1 => cons 0 (cons 1 (tk k))

theorem tk_bounded (k : ℕ) : Bounded 1 (tk k) := by
  induction k with
  | zero => exact Bounded.cons (fun _ => Nat.zero_le 1) le_rfl
  | succ k ih => exact (ih.cons le_rfl).cons (Nat.zero_le _)

theorem value_tk (k : ℕ) : value φ (tk k) = φ - 1 := by
  induction k with
  | zero =>
    show value φ (cons 1 fun _ => 0) = _
    rw [value_cons one_lt_phi (m := 1) (fun _ => Nat.zero_le 1) le_rfl, value_zero, phi_inv]
    push_cast; ring
  | succ k ih =>
    show value φ (cons 0 (cons 1 (tk k))) = _
    rw [value_cons one_lt_phi ((tk_bounded k).cons le_rfl) (Nat.zero_le 1),
      value_cons one_lt_phi (tk_bounded k) le_rfl, ih, phi_inv]
    push_cast
    linear_combination (φ - 1) * phi_sq

theorem value_one_tk (k : ℕ) : value φ (cons 1 (tk k)) = 1 := by
  rw [value_cons one_lt_phi (tk_bounded k) le_rfl, value_tk, phi_inv]
  push_cast
  linear_combination phi_sq

theorem cons_inj {c c' : ℕ} {t t' : ℕ → ℕ} (h : cons c t = cons c' t') : c = c' ∧ t = t' :=
  ⟨by simpa using congrFun h 0, funext fun i => by simpa using congrFun h (i + 1)⟩

theorem tk_injective : Function.Injective tk := by
  intro j k h
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      have h' : cons 1 (fun _ => 0) = cons 0 (cons 1 (tk k)) := h
      exact absurd (cons_inj h').1 (by norm_num)
  | succ j ih =>
    cases k with
    | zero =>
      have h' : cons 0 (cons 1 (tk j)) = cons 1 (fun _ => 0) := h
      exact absurd (cons_inj h').1 (by norm_num)
    | succ k =>
      have h' : cons 0 (cons 1 (tk j)) = cons 0 (cons 1 (tk k)) := h
      exact congrArg (· + 1) (ih (cons_inj (cons_inj h').2).2)

/-- Splicing an injective family of tails of the right value gives infinitely many. -/
theorem infinite_of_tail {x : ℝ} {d : ℕ → ℕ} (hd : Bounded 1 d) (hv : value φ d = x) {n : ℕ}
    {F : ℕ → ℕ → ℕ} (hF : Function.Injective F) (hFb : ∀ k, Bounded 1 (F k))
    (hFv : ∀ k, value φ (F k) = value φ (shift d n)) : (Expansions x).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k => splice d n (F k))
    (fun j k h => hF (by simpa [shift_splice] using congrArg (fun e => shift e n) h))
    fun k => ⟨hd.splice (hFb k), (value_splice one_lt_phi hd (hFb k) (hFv k)).trans hv⟩

theorem infinite_of_special {x : ℝ} {d : ℕ → ℕ} (hd : Bounded 1 d) (hv : value φ d = x)
    {n : ℕ} (h : value φ (shift d n) = φ - 1 ∨ value φ (shift d n) = 1) :
    (Expansions x).Infinite := by
  rcases h with h | h
  · exact infinite_of_tail hd hv tk_injective tk_bounded fun k => (value_tk k).trans h.symm
  · exact infinite_of_tail hd hv (F := fun k => cons 1 (tk k))
      (fun j k hjk => tk_injective (cons_inj hjk).2) (fun k => (tk_bounded k).cons le_rfl)
      fun k => (value_one_tk k).trans h.symm

/-- Every `x ∈ (0, φ)` has infinitely many golden expansions. -/
theorem infinite_of_mem {x : ℝ} (h0 : 0 < x) (h1 : x < φ) : (Expansions x).Infinite := by
  by_cases hz : InZPhi x
  · obtain ⟨d, hd, hv⟩ := exists_value_eq one_lt_phi (beta_le_succ le_rfl) h0.le
      (by rw [top_eq]; exact h1.le)
    obtain ⟨a, b, hab⟩ := hz
    have hv' : value φ d = pval (a, b) := hv.trans hab
    have hx0 : 0 < value φ d := hv ▸ h0
    have hx1 : value φ d < φ := hv ▸ h1
    obtain ⟨M, hM | hM⟩ := dichotomy hd hv'
    · have ht := tail_pairs hd hv' M
      have hs : value φ (shift d M) = 0 ∨ value φ (shift d M) = φ := by
        rcases hM.1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · left; rw [ht]; simp only [pval, ha, hb]; push_cast; ring
        · right; rw [ht]; simp only [pval, ha, hb]; push_cast; ring
      obtain ⟨k, hk⟩ := exists_special hd hx0 hx1 hs
      exact infinite_of_special hd hv hk
    · have ht := tail_pairs hd hv' M
      have hOI : OI (pairs (a, b) d M).1 (pairs (a, b) d M).2 := (hM 0).1
      refine infinite_of_special hd hv (n := M) ?_
      rcases hOI with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · right; rw [ht]; simp only [pval, ha, hb]; push_cast; ring
      · left; rw [ht]; simp only [pval, ha, hb]; push_cast; ring
  · exact fun hfin => not_countable_of_not_inZPhi h0.le h1.le hz hfin.countable

end Psc.BetaGolden
