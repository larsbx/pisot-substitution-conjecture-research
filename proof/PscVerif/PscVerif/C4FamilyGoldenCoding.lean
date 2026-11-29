import PscVerif.BetaGoldenMultiplicity
import PscVerif.C4FamilyFixedWord

/-!
# The literal family at the golden ratio: block coding `0 ↦ 0000, 1 ↦ 0010, 2 ↦ 0100`

For `k ≥ 1` let `w = fixedWord k` and `u = goldenDigits k` its block coding, a `{0,1}`
stream in which every `1` is followed by `00`. With `φ = beta 1` and
`ζ_k = value φ u`:

* `sparse_value_le`: a `{0,1}` stream with every `1` followed by `00` has value at most
  `φ/2` (the value of `(100)^∞`), so every tail of `u` is below `1` and `u` is the greedy
  expansion of `ζ_k` (`renyi_goldenXi`);
* `goldenDigits_not_eventuallyPeriodic`, `goldenDigits_frequently_linear`: aperiodicity
  and linear complexity along a subsequence transfer from `w`
  (`p_u(4n) ≤ 4 p_w(n+1)`, `complexity_goldenDigits`);
* `goldenXi_transcendental`: given Adamczewski–Bugeaud, Corollary 1, `ζ_k` is
  transcendental;
* `goldenXi_not_isUnique` (unconditional) and `goldenXi_expansions_not_countable`
  (given Corollary 1): `ζ_k` is not uniquely represented, and has continuum many
  expansions, since `ℤ[φ]` is algebraic (`isAlgebraic_of_inZPhi`).

At `m ≤ 3` the coding `a ↦ a + 1` of `Psc.FamilyBetaTranscendence` is not admissible;
this sparse block coding is the replacement at `m = 1`. No novelty is claimed and no
PSC claim or status changes. Source decision:
`docs/beta-numeration-research-route-2026-11-27.md`.
-/

set_option autoImplicit false

namespace Psc.FamilyGoldenCoding

open Psc.BetaNumeration Psc.BetaMetallic Psc.BetaGolden Psc.ParameterFamilyFixedWord
open Psc.WordComplexity Polynomial

local notation "φ" => beta 1

/-! ## Sparse streams -/

/-- A `{0,1}` stream in which every `1` is followed by `00` has value at most `φ/2`. -/
theorem sparse_value_le {t : ℕ → ℕ} (ht : Bounded 1 t)
    (hs : ∀ n, t n = 1 → t (n + 1) = 0 ∧ t (n + 2) = 0) : value φ t ≤ φ / 2 := by
  have hsq := phi_sq
  have hp := one_lt_phi
  have hm : ∀ j, φ * value φ (shift t j) = t j + value φ (shift t (j + 1)) :=
    mul_value_shift one_lt_phi ht
  have hcube : φ ≤ φ ^ 3 := by
    have : φ ^ 3 = φ ^ 2 + φ := by linear_combination φ * phi_sq
    nlinarith [sq_nonneg φ]
  -- A nonnegative excess over `φ/2` is multiplied by at least `φ` along the stream.
  have hE : ∀ j, 0 ≤ value φ (shift t j) - φ / 2 →
      ∃ j', φ * (value φ (shift t j) - φ / 2) ≤ value φ (shift t j') - φ / 2 := by
    intro j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (ht j) with h0 | h1
    · refine ⟨j + 1, ?_⟩
      have a0 := hm j
      rw [h0, Nat.cast_zero, zero_add] at a0
      linarith
    · obtain ⟨z1, z2⟩ := hs j h1
      refine ⟨j + 3, ?_⟩
      have a0 := hm j
      have a1 : φ * value φ (shift t (j + 1)) = t (j + 1) + value φ (shift t (j + 2)) :=
        hm (j + 1)
      have a2 : φ * value φ (shift t (j + 2)) = t (j + 2) + value φ (shift t (j + 3)) :=
        hm (j + 2)
      rw [h1, Nat.cast_one] at a0
      rw [z1, Nat.cast_zero, zero_add] at a1
      rw [z2, Nat.cast_zero, zero_add] at a2
      have key : value φ (shift t (j + 3)) - φ / 2 = φ ^ 3 * (value φ (shift t j) - φ / 2) := by
        linear_combination (-φ ^ 2) * a0 + (-φ) * a1 + (-1 : ℝ) * a2 +
          ((φ ^ 2 + φ) / 2) * phi_sq
      rw [key]
      exact mul_le_mul_of_nonneg_right hcube hj
  by_contra hgt
  push_neg at hgt
  have hE0 : 0 < value φ (shift t 0) - φ / 2 := by rw [shift_zero]; linarith
  have hgrow : ∀ i, ∃ j, φ ^ i * (value φ (shift t 0) - φ / 2) ≤ value φ (shift t j) - φ / 2 := by
    intro i
    induction i with
    | zero => exact ⟨0, by rw [pow_zero, one_mul]⟩
    | succ i ih =>
      obtain ⟨j, hj⟩ := ih
      have hpos : 0 ≤ value φ (shift t j) - φ / 2 :=
        (mul_pos (pow_pos phi_pos i) hE0).le.trans hj
      obtain ⟨j', hj'⟩ := hE j hpos
      refine ⟨j', ?_⟩
      have := mul_le_mul_of_nonneg_left hj phi_pos.le
      rw [pow_succ]
      linarith
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (φ / 2 / (value φ (shift t 0) - φ / 2)) one_lt_phi
  obtain ⟨j, hj⟩ := hgrow i
  have hV := value_le_phi (ht.shift j)
  rw [div_lt_iff₀ hE0] at hi
  linarith

/-! ## The block coding -/

/-- Digit `j` of the block of `a`: `0 ↦ 0000`, `1 ↦ 0010`, `2 ↦ 0100`. -/
def blockDigit (a : Fin 3) (j : ℕ) : ℕ := if (a.val = 1 ∧ j = 2) ∨ (a.val = 2 ∧ j = 1) then 1 else 0

theorem blockDigit_le (a : Fin 3) (j : ℕ) : blockDigit a j ≤ 1 := by
  unfold blockDigit; split_ifs <;> omega

theorem blockDigit_eq_one {a : Fin 3} {j : ℕ} (h : blockDigit a j = 1) :
    (a.val = 1 ∧ j = 2) ∨ (a.val = 2 ∧ j = 1) := by
  unfold blockDigit at h
  split_ifs at h with hc
  · exact hc

theorem blockDigit_zero (a : Fin 3) : blockDigit a 0 = 0 := by simp [blockDigit]

theorem blockDigit_three (a : Fin 3) : blockDigit a 3 = 0 := by simp [blockDigit]

theorem blockDigit_two_of_two {a : Fin 3} (ha : a.val = 2) : blockDigit a 2 = 0 := by
  simp [blockDigit, ha]

/-- Digits `1` and `2` of a block determine the letter. -/
theorem letter_eq {a b : Fin 3} (h1 : blockDigit a 1 = blockDigit b 1)
    (h2 : blockDigit a 2 = blockDigit b 2) : a = b := by
  revert h1 h2
  fin_cases a <;> fin_cases b <;> decide

variable (k : ℕ)

/-- The block-coded fixed word. -/
def goldenDigits (n : ℕ) : ℕ := blockDigit (fixedWord k (n / 4)) (n % 4)

/-- `ζ_k`. -/
noncomputable def goldenXi : ℝ := value φ (goldenDigits k)

theorem goldenDigits_bounded : Bounded 1 (goldenDigits k) := fun _ => blockDigit_le _ _

theorem goldenDigits_block (i : ℕ) {j : ℕ} (hj : j < 4) :
    goldenDigits k (4 * i + j) = blockDigit (fixedWord k i) j := by
  unfold goldenDigits
  rw [show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega]

/-- Every `1` is followed by `00`. -/
theorem goldenDigits_sparse (n : ℕ) (h : goldenDigits k n = 1) :
    goldenDigits k (n + 1) = 0 ∧ goldenDigits k (n + 2) = 0 := by
  unfold goldenDigits at h ⊢
  rcases blockDigit_eq_one h with ⟨_, hj⟩ | ⟨ha, hj⟩
  · rw [show (n + 1) % 4 = 3 by omega, show (n + 2) % 4 = 0 by omega]
    exact ⟨blockDigit_three _, blockDigit_zero _⟩
  · rw [show (n + 1) % 4 = 2 by omega, show (n + 1) / 4 = n / 4 by omega,
      show (n + 2) % 4 = 3 by omega]
    exact ⟨blockDigit_two_of_two ha, blockDigit_three _⟩

theorem goldenDigits_tail_lt_one (n : ℕ) : value φ (shift (goldenDigits k) n) < 1 := by
  have hs : ∀ j, shift (goldenDigits k) n j = 1 →
      shift (goldenDigits k) n (j + 1) = 0 ∧ shift (goldenDigits k) n (j + 2) = 0 := by
    intro j hj
    simp only [shift_apply] at hj ⊢
    rw [show j + 1 + n = j + n + 1 by omega, show j + 2 + n = j + n + 2 by omega]
    exact goldenDigits_sparse k (j + n) hj
  have := sparse_value_le ((goldenDigits_bounded k).shift n) hs
  linarith [phi_lt]

theorem goldenXi_le : goldenXi k ≤ φ / 2 :=
  sparse_value_le (goldenDigits_bounded k) (goldenDigits_sparse k)

/-- The coding is the greedy (Rényi) expansion of `ζ_k`. -/
theorem renyi_goldenXi : renyiExpansion φ (goldenXi k) = goldenDigits k :=
  renyiExpansion_value one_lt_phi (goldenDigits_bounded k) (goldenDigits_tail_lt_one k)

/-! ## Aperiodicity and complexity transfer -/

theorem goldenDigits_not_eventuallyPeriodic {k : ℕ} (hk : 1 ≤ k) :
    ¬ EventuallyPeriodic (goldenDigits k) := by
  rintro ⟨q, p, hp, hu⟩
  apply not_eventuallyPeriodic k hk
  refine ⟨q, p, hp, fun i hi => ?_⟩
  have h1 := periodic_iter hu 4 (4 * i + 1) (by omega)
  have h2 := periodic_iter hu 4 (4 * i + 2) (by omega)
  rw [show 4 * i + 1 + p * 4 = 4 * (i + p) + 1 by ring,
    goldenDigits_block k (i + p) (j := 1) (by norm_num),
    goldenDigits_block k i (j := 1) (by norm_num)] at h1
  rw [show 4 * i + 2 + p * 4 = 4 * (i + p) + 2 by ring,
    goldenDigits_block k (i + p) (j := 2) (by norm_num),
    goldenDigits_block k i (j := 2) (by norm_num)] at h2
  exact letter_eq h1 h2

/-- A length-`4n` window of the coding at offset `r` inside the coded word `L`. -/
def window (n r : ℕ) (L : List (Fin 3)) : List ℕ :=
  (List.range (4 * n)).map fun j => blockDigit (L.getD ((r + j) / 4) 0) ((r + j) % 4)

theorem getD_map_range {α : Type*} (u : ℕ → α) (a : α) {N t : ℕ} (h : t < N) :
    ((List.range N).map u).getD t a = u t := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  simp

theorem block_goldenDigits (n i : ℕ) :
    block (goldenDigits k) i (4 * n) = window n (i % 4) (block (fixedWord k) (i / 4) (n + 1)) := by
  unfold window block
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [getD_map_range (fun t => fixedWord k (i / 4 + t)) 0 (N := n + 1) (t := (i % 4 + j) / 4)
    (by omega)]
  unfold goldenDigits
  rw [show i / 4 + (i % 4 + j) / 4 = (i + j) / 4 by omega,
    show (i % 4 + j) % 4 = (i + j) % 4 by omega]

/-- `p_u(4n) ≤ 4 p_w(n+1)`. -/
theorem complexity_goldenDigits (n : ℕ) :
    complexity (goldenDigits k) (4 * n) ≤ 4 * complexity (fixedWord k) (n + 1) := by
  have hfin := factors_finite (fixedWord k) (n + 1)
  have hsub : Factors (goldenDigits k) (4 * n) ⊆
      window n 0 '' Factors (fixedWord k) (n + 1) ∪ window n 1 '' Factors (fixedWord k) (n + 1) ∪
        window n 2 '' Factors (fixedWord k) (n + 1) ∪
        window n 3 '' Factors (fixedWord k) (n + 1) := by
    rintro _ ⟨i, rfl⟩
    show block (goldenDigits k) i (4 * n) ∈ _
    rw [block_goldenDigits]
    have hm : block (fixedWord k) (i / 4) (n + 1) ∈ Factors (fixedWord k) (n + 1) :=
      block_mem _ _ _
    have : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases this with h | h | h | h <;> rw [h]
    · exact Or.inl (Or.inl (Or.inl ⟨_, hm, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨_, hm, rfl⟩))
    · exact Or.inl (Or.inr ⟨_, hm, rfl⟩)
    · exact Or.inr ⟨_, hm, rfl⟩
  have hG := (((hfin.image (window n 0)).union (hfin.image (window n 1))).union
    (hfin.image (window n 2))).union (hfin.image (window n 3))
  have e0 := Set.ncard_le_ncard hsub hG
  have e1 := Set.ncard_union_le (window n 0 '' Factors (fixedWord k) (n + 1) ∪
    window n 1 '' Factors (fixedWord k) (n + 1) ∪ window n 2 '' Factors (fixedWord k) (n + 1))
    (window n 3 '' Factors (fixedWord k) (n + 1))
  have e2 := Set.ncard_union_le (window n 0 '' Factors (fixedWord k) (n + 1) ∪
    window n 1 '' Factors (fixedWord k) (n + 1)) (window n 2 '' Factors (fixedWord k) (n + 1))
  have e3 := Set.ncard_union_le (window n 0 '' Factors (fixedWord k) (n + 1))
    (window n 1 '' Factors (fixedWord k) (n + 1))
  have i0 := Set.ncard_image_le (f := window n 0) hfin
  have i1 := Set.ncard_image_le (f := window n 1) hfin
  have i2 := Set.ncard_image_le (f := window n 2) hfin
  have i3 := Set.ncard_image_le (f := window n 3) hfin
  unfold complexity
  omega

theorem goldenDigits_frequently_linear {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℕ, ∀ N, ∃ n, N ≤ n ∧ complexity (goldenDigits k) n ≤ C * n := by
  obtain ⟨C, hC⟩ := frequently_linear k hk
  refine ⟨2 * C, fun N => ?_⟩
  obtain ⟨n, hn, hle⟩ := hC (N + 2)
  refine ⟨4 * (n - 1), by omega, ?_⟩
  have h := complexity_goldenDigits k (n - 1)
  rw [show n - 1 + 1 = n by omega] at h
  have h2 : C * n ≤ C * (2 * (n - 1)) := Nat.mul_le_mul_left C (by omega)
  calc complexity (goldenDigits k) (4 * (n - 1)) ≤ 4 * complexity (fixedWord k) n := h
    _ ≤ 4 * (C * n) := Nat.mul_le_mul_left 4 hle
    _ ≤ 4 * (C * (2 * (n - 1))) := Nat.mul_le_mul_left 4 h2
    _ = 2 * C * (4 * (n - 1)) := by ring

/-! ## Consequences -/

/-- **Transcendence**, conditional only on Adamczewski–Bugeaud, Corollary 1. -/
theorem goldenXi_transcendental (hAB : ABCorollary1) {k : ℕ} (hk : 1 ≤ k) :
    Transcendental ℚ (goldenXi k) :=
  transcendental_of_greedy hAB (isPisot le_rfl) (goldenDigits_bounded k)
    (goldenDigits_tail_lt_one k) (goldenDigits_not_eventuallyPeriodic hk)
    (goldenDigits_frequently_linear hk)

/-- The coding is not the unique golden expansion of `ζ_k` (unconditional). -/
theorem goldenXi_not_isUnique {k : ℕ} (hk : 1 ≤ k) : ¬ IsUnique φ 1 (goldenDigits k) := by
  intro hu
  rcases isUnique_golden_iff.mp hu with h | h
  · exact goldenDigits_not_eventuallyPeriodic hk ⟨0, 1, one_pos, fun n _ => by rw [h, h]⟩
  · exact goldenDigits_not_eventuallyPeriodic hk ⟨0, 1, one_pos, fun n _ => by rw [h, h]⟩

/-- `ℤ[φ]` is algebraic: `a + b φ` is a root of `X² - (2a+b) X + (a² + ab - b²)`. -/
theorem isAlgebraic_of_inZPhi {x : ℝ} (h : InZPhi x) : IsAlgebraic ℚ x := by
  obtain ⟨a, b, rfl⟩ := h
  refine ⟨X ^ 2 - C ((2 * a + b : ℤ) : ℚ) * X + C ((a ^ 2 + a * b - b ^ 2 : ℤ) : ℚ), ?_, ?_⟩
  · have hmon : (X ^ 2 - C ((2 * a + b : ℤ) : ℚ) * X +
        C ((a ^ 2 + a * b - b ^ 2 : ℤ) : ℚ)).Monic := by monicity!
    exact hmon.ne_zero
  · simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_intCast]
    push_cast
    linear_combination (b : ℝ) ^ 2 * phi_sq

/-- Given Corollary 1, `ζ_k` has continuum many golden expansions. -/
theorem goldenXi_expansions_not_countable (hAB : ABCorollary1) {k : ℕ} (hk : 1 ≤ k) :
    ¬ (Expansions (goldenXi k)).Countable :=
  not_countable_of_not_inZPhi (value_nonneg one_lt_phi _) (value_le_phi (goldenDigits_bounded k))
    fun hz => goldenXi_transcendental hAB hk (isAlgebraic_of_inZPhi hz)

end Psc.FamilyGoldenCoding
