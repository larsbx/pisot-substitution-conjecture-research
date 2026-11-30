import PscVerif.BetaFamilyAllK
import PscVerif.BetaMetallicSchmidt
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Algebraic.Integral

/-!
# `ξ_{k,m}` is transcendental, conditional on KLOSW Lemma 8 and Theorem 9

Kebiš–Luca–Ouaknine–Scoones–Worrell (arXiv:2405.05279 v2) prove two results that this repository
does not formalise:

* **Lemma 8**: a fixed point of a primitive morphism with a finite closed set of balanced pairs
  satisfying the coincidence condition is eventually periodic or *echoing* (Definition 4);
* **Theorem 9**: for an echoing `u` over `{0, …, b - 1}` and algebraic `β` with `|β| > 1`,
  `Σ_{n ≥ 0} u_n β^{-n}` lies in `ℚ(β)` or is transcendental.

Here they are typed hypotheses (`Lemma8`, `Theorem9`), and the rest is compiled:

* `xi_transcendental_of`: for **any** predicate `E` for which both hold, `ξ_{k,m}` is
  transcendental for `k ≥ 1`, `m ≥ 4`, given a return-closed certificate (`ReturnCertificate`);
* `xi_transcendental`: the same with `E` the definition of echoing (`Echoing`).

**The return hypothesis.** As literally stated, Lemma 8 would apply to the set of the three
coincidences, which is trivially closed; that would make every primitive fixed point eventually
periodic or echoing. Its proof uses more: every pair `(x y_i, y_i x)`, for every return word
`y_i` of the prefix `x`, factors into `Γ`. `ReturnCertificate` states what the proof uses, for
`x = 0`: `Γ` is closed, lifted, balanced and coincident, and contains the factors of `(0 y, y 0)`
for every return word `y`; generation from a seed is not used and not required. The
certificates of `PscVerif.BetaFamilyAllK` start from the first return word only and miss the
return words `111` and `1^k 2` (and `11` for `k = 1`); `PscVerif.BetaFamilyReturnCertificate`
adds the missing pairs and proves `∃ G, ReturnCertificate k G` for every `k ≥ 1`.

`Lemma8` is stated only for `φ = σ_k²`, `u = w` and `x = 0`. This is an instance of the general
lemma, since `σ_k²` is primitive and `σ_k²(0)` begins with `0`; the instance is a weaker
hypothesis than the general lemma. `Theorem9` is stated for real `β` only, which is also weaker
than the published statement.

Source decision: `docs/beta-klosw-conditional-2026-11-30.md`.
-/

set_option autoImplicit false

namespace Psc.BetaFamilyConditional

open Polynomial
open Psc.BetaFamilyFixedWord (word EventuallyPeriodic word_not_eventuallyPeriodic shifted)
open Psc.BetaFamilyBalancedPairs (W Certificate split Closed children img bal Reach)
open Psc.BetaMetallicUnique (Base)

/-! ## Definitions -/

/-- **KLOSW Definition 4.** `u` is echoing if for every `ε > 0` there are shifts `r n < s n` and
intervals `I_{n,j+1} = [lo n j, hi n j]`, with `I_{n,0} = {0} < I_{n,1} < I_{n,2} < ⋯`, such that
(1) every mismatch `u (i + s n) ≠ u (i + r n)` lies in some `I_{n,j+1}`;
(2) the first `δ + 1` intervals have density at most `ε`, for all sufficiently large `δ` and `n`;
(3) `s` is strictly increasing, `s n - r n ≫ s n`, and consecutive intervals are `≫ s n` apart,
uniformly in `j`.
"For all sufficiently large `δ` and `n`" is read literally: there are `δ₀` and `N₀`. -/
def Echoing {b : ℕ} (u : ℕ → Fin b) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (r s : ℕ → ℕ) (lo hi : ℕ → ℕ → ℕ),
    (∀ n, r n < s n) ∧
    (∀ n j, 1 ≤ lo n j ∧ lo n j ≤ hi n j ∧ hi n j < lo n (j + 1)) ∧
    (∀ n i, u (i + s n) ≠ u (i + r n) → ∃ j, lo n j ≤ i ∧ i ≤ hi n j) ∧
    (∃ δ₀ N₀ : ℕ, ∀ δ, δ₀ ≤ δ → ∀ n, N₀ ≤ n →
      (∑ j ∈ Finset.range (δ + 1), ((hi n j + 1 - lo n j : ℕ) : ℝ)) ≤ ε * hi n δ) ∧
    StrictMono s ∧
    (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n, N ≤ n → c * s n ≤ ((s n - r n : ℕ) : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      c * s n ≤ lo n 0 ∧ ∀ j, c * s n ≤ ((lo n (j + 1) - hi n j : ℕ) : ℝ))

/-- **Control: `Echoing` is not empty.** A purely periodic word is echoing (`r n = 0`,
`s n = p (n + 1)`, singleton intervals at the multiples of `s n`). So the hypothesis `Lemma8`
is not refuted by an empty definition. -/
theorem echoing_of_periodic {b : ℕ} (u : ℕ → Fin b) {p : ℕ} (hp : 0 < p)
    (h : ∀ i, u (i + p) = u i) : Echoing u := by
  have hmul : ∀ c i, u (i + p * c) = u i := by
    intro c
    induction c with
    | zero => simp
    | succ c ih => intro i; rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨fun _ => 0, fun n => p * (n + 1), fun n j => (j + 1) * (p * (n + 1)),
    fun n j => (j + 1) * (p * (n + 1)), fun n => by positivity, fun n j => ⟨?_, le_rfl, ?_⟩,
    fun n i hi => absurd (by simpa using hmul (n + 1) i) hi, ⟨0, N, fun δ _ n hn => ?_⟩,
    fun a b hab => by simp only; gcongr, ⟨1, one_pos, 0, fun n _ => by simp⟩,
    ⟨1, one_pos, 0, fun n _ => ⟨by simp, fun j => ?_⟩⟩⟩
  · have : 1 ≤ p * (n + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  · have : 0 < p * (n + 1) := by positivity
    nlinarith
  · have hs : (1 : ℝ) ≤ ε * (p * (n + 1) : ℕ) := by
      have h1 : (1 : ℝ) / ε < n + 1 := by
        calc (1 : ℝ) / ε < N := hN
          _ ≤ n + 1 := by exact_mod_cast Nat.le_succ_of_le hn
      have h2 : ((n + 1 : ℕ) : ℝ) ≤ (p * (n + 1) : ℕ) := by
        exact_mod_cast Nat.le_mul_of_pos_left _ hp
      rw [div_lt_iff₀ hε] at h1
      push_cast at h2 ⊢
      nlinarith
    simp only [Nat.add_sub_cancel_left, Nat.cast_one, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    push_cast at hs ⊢
    nlinarith
  · have : (j + 1 + 1) * (p * (n + 1)) - (j + 1) * (p * (n + 1)) = p * (n + 1) := by
      rw [← Nat.sub_mul]; simp
    rw [this]; simp

/-- `y` is a return word of `0` in `w`: `y` has no `0` and `0 y 0` occurs in `w`. -/
def IsReturn (k : ℕ) (y : W) : Prop :=
  0 ∉ y ∧ ∃ i, ∀ j < y.length + 2, (word k (i + j) : ℕ) = ([0] ++ y ++ [0]).getD j 0

/-- The hypotheses the proof of KLOSW Lemma 8 uses, for `Γ = G` and `x = 0`: `G` is closed under
the lifted `σ_k²`, the lift decomposes images, every pair is balanced and reaches a coincidence,
and `G` contains the factors of `(0 y, y 0)` for every return word `y` of `0`. -/
structure ReturnCertificate (k : ℕ) (G : List (W × W)) : Prop where
  closed : Closed k G
  lifted : ∀ p ∈ G, ((children k p).map Prod.fst).flatten = img k p.1 ∧
    ((children k p).map Prod.snd).flatten = img k p.2
  balanced : ∀ p ∈ G, bal p.1 p.2 = true
  coincidence : ∀ p ∈ G, Reach k p
  returns : ∀ y, IsReturn k y → ∀ c ∈ split ([0] ++ y, y ++ [0]), c ∈ G

/-- **KLOSW Lemma 8**, in the form its proof uses, for `φ = σ_k²`, `u = w`, `x = 0`. -/
def Lemma8 (E : (b : ℕ) → (ℕ → Fin b) → Prop) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ G, ReturnCertificate k G → EventuallyPeriodic (word k) ∨ E 3 (word k)

/-- **KLOSW Theorem 9**, for real `β`. -/
def Theorem9 (E : (b : ℕ) → (ℕ → Fin b) → Prop) : Prop :=
  ∀ (b : ℕ) (u : ℕ → Fin b), E b u → ∀ β : ℝ, IsAlgebraic ℚ β → 1 < |β| →
    (∑' n, ((u n : ℕ) : ℝ) * β⁻¹ ^ n) ∈ IntermediateField.adjoin ℚ {β} ∨
      Transcendental ℚ (∑' n, ((u n : ℕ) : ℝ) * β⁻¹ ^ n)

/-! ## The metallic base -/

variable {m : ℕ}

theorem isAlgebraic_r (B : Base m) : IsAlgebraic ℚ B.r := by
  refine ⟨X ^ 2 + C (m : ℚ) * X - 1, fun h => ?_, ?_⟩
  · have := congrArg (coeff · 2) h
    simp [coeff_one] at this
  · simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one,
      eq_ratCast, Rat.cast_natCast]
    linear_combination B.carry

theorem isAlgebraic_beta (B : Base m) : IsAlgebraic ℚ B.beta := (isAlgebraic_r B).inv

/-- `ℚ(β)` is `ℚ + ℚβ`. -/
theorem exists_of_mem_adjoin (B : Base m) {x : ℝ} (hx : x ∈ IntermediateField.adjoin ℚ {B.beta}) :
    ∃ c d : ℚ, x = c + d * B.beta := by
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (isAlgebraic_beta B),
    Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, rfl⟩ := hx
  set q : ℚ[X] := X ^ 2 - (C (m : ℚ) * X + 1) with hqdef
  have hq : q.Monic := monic_X_pow_sub (by compute_degree!)
  have hq2 : q.degree = 2 := by rw [hqdef]; compute_degree!
  have hqβ : aeval B.beta q = 0 := by
    have h := (Psc.BetaFamilyXi.pisot_facts B).2.1
    simp only [hqdef, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one,
      eq_ratCast, Rat.cast_natCast, Psc.BetaMetallicUnique.Base.beta]
    linear_combination h
  have hdeg : (p %ₘ q).degree ≤ 1 := by
    have h := degree_modByMonic_lt p hq
    rw [hq2] at h
    exact Order.le_of_lt_succ h
  refine ⟨(p %ₘ q).coeff 0, (p %ₘ q).coeff 1, ?_⟩
  change aeval B.beta p = _
  have key : aeval B.beta p = aeval B.beta (p %ₘ q) := by
    conv_lhs => rw [← modByMonic_add_div p q]
    rw [map_add, map_mul, hqβ, zero_mul, add_zero]
  rw [key]
  generalize p %ₘ q = r at hdeg ⊢
  conv_lhs => rw [eq_X_add_C_of_degree_le_one hdeg]
  simp only [map_add, map_mul, aeval_C, aeval_X, eq_ratCast]
  ring

/-! ## `ξ` against the series of Theorem 9 -/

/-- The series of Theorem 9 for `w` at `β = 1 / r`. -/
noncomputable def alpha (k : ℕ) (B : Base m) : ℝ := ∑' n, ((word k n : ℕ) : ℝ) * B.r ^ n

theorem summable_word (k : ℕ) (B : Base m) :
    Summable fun n => ((word k n : ℕ) : ℝ) * B.r ^ n := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_pos B.r_pos n).le)
    (fun n => ?_)
    ((summable_geometric_of_lt_one B.r_pos.le B.r_lt_one).mul_left 2)
  have : ((word k n : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ (word k n).2
  exact mul_le_mul_of_nonneg_right this (pow_pos B.r_pos n).le

/-- `ξ = r α + r / (1 - r)`. -/
theorem xi_eq (k : ℕ) (hm : 4 ≤ m) (B : Base m) :
    Psc.BetaFamilyXi.xi k hm B = B.r * alpha k B + B.r / (1 - B.r) := by
  have hg := summable_geometric_of_lt_one B.r_pos.le B.r_lt_one
  have hsum : ∑' n : ℕ, B.r ^ (n + 1) = B.r / (1 - B.r) := by
    simp only [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one B.r_pos.le B.r_lt_one,
      div_eq_mul_inv]
  have hterm : (fun n => ((shifted k m (by omega) n : ℕ) : ℝ) * B.r ^ (n + 1)) =
      fun n => B.r * (((word k n : ℕ) : ℝ) * B.r ^ n) + B.r ^ (n + 1) := by
    funext n
    simp only [shifted, Nat.cast_add, Nat.cast_one]
    ring
  rw [Psc.BetaFamilyXi.xi, Psc.BetaMetallicUnique.Base.value, hterm,
    Summable.tsum_add ((summable_word k B).mul_left _) (hg.mul_left B.r |>.congr fun n => by ring),
    tsum_mul_left, hsum, alpha]

/-! ## The conditional theorem -/

/-- **Conditional transcendence.** For any predicate `E` satisfying the typed forms of KLOSW
Lemma 8 and Theorem 9, a return-closed certificate makes `ξ_{k,m}` transcendental. -/
theorem xi_transcendental_of (E : (b : ℕ) → (ℕ → Fin b) → Prop) (h8 : Lemma8 E)
    (h9 : Theorem9 E) (k m : ℕ) (hk : 1 ≤ k) (hm : 4 ≤ m) (B : Base m)
    (hG : ∃ G, ReturnCertificate k G) : Transcendental ℚ (Psc.BetaFamilyXi.xi k hm B) := by
  obtain ⟨G, hG⟩ := hG
  have hE : E 3 (word k) :=
    (h8 k hk G hG).resolve_left (word_not_eventuallyPeriodic k hk)
  have hβ : 1 < |B.beta| := by
    show 1 < |B.r⁻¹|
    rw [abs_of_pos (lt_trans one_pos (Psc.BetaFamilyXi.pisot_facts B).1)]
    exact (Psc.BetaFamilyXi.pisot_facts B).1
  have hr : B.beta⁻¹ = B.r := by simp [Psc.BetaMetallicUnique.Base.beta]
  have h := h9 3 (word k) hE B.beta (isAlgebraic_beta B) hβ
  simp only [hr] at h
  change alpha k B ∈ _ ∨ Transcendental ℚ (alpha k B) at h
  have hr1 : 1 - B.r ≠ 0 := sub_ne_zero.2 B.r_lt_one.ne'
  rcases h with hmem | htr
  · exfalso
    have hrmem : B.r ∈ IntermediateField.adjoin ℚ {B.beta} := by
      have : B.r = B.beta - (m : ℚ) := by
        rw [Psc.BetaMetallicUnique.Base.beta_eq]; push_cast; ring
      rw [this]
      exact sub_mem (IntermediateField.mem_adjoin_simple_self ℚ B.beta)
        (IntermediateField.algebraMap_mem _ _)
    have hxi : Psc.BetaFamilyXi.xi k hm B ∈ IntermediateField.adjoin ℚ {B.beta} := by
      rw [xi_eq]
      exact add_mem (mul_mem hrmem hmem)
        (div_mem hrmem (sub_mem (one_mem _) hrmem))
    obtain ⟨c, d, hcd⟩ := exists_of_mem_adjoin B hxi
    refine Psc.BetaMetallicUnique.xi_not_mem k m hk hm B
      ⟨c.num * d.den, d.num * c.den, c.den * d.den, by positivity, ?_⟩
    rw [hcd, Rat.cast_def c, Rat.cast_def d]
    push_cast
    field_simp
  · intro halg
    apply htr
    have hra := isAlgebraic_r B
    have h1 : IsAlgebraic ℚ (1 - B.r) := by
      simpa [sub_eq_add_neg] using isAlgebraic_one.add hra.neg
    have : alpha k B =
        (Psc.BetaFamilyXi.xi k hm B + -(B.r * (1 - B.r)⁻¹)) * B.r⁻¹ := by
      rw [xi_eq]
      field_simp [B.r_pos.ne']
      ring
    rw [this]
    exact (halg.add (hra.mul h1.inv).neg).mul hra.inv

/-- **Conditional transcendence, with Definition 4.** If KLOSW Lemma 8 and Theorem 9 hold for
echoing words, then `ξ_{k,m}` is transcendental for `k ≥ 1`, `m ≥ 4`, given a return-closed
certificate. -/
theorem xi_transcendental (h8 : Lemma8 fun _ u => Echoing u)
    (h9 : Theorem9 fun _ u => Echoing u) (k m : ℕ) (hk : 1 ≤ k) (hm : 4 ≤ m) (B : Base m)
    (hG : ∃ G, ReturnCertificate k G) : Transcendental ℚ (Psc.BetaFamilyXi.xi k hm B) :=
  xi_transcendental_of _ h8 h9 k m hk hm B hG

end Psc.BetaFamilyConditional
