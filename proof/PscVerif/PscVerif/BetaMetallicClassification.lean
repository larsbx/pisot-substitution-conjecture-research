import PscVerif.BetaMetallic
import PscVerif.BetaRepresentation

/-!
# Classification of uniquely represented streams in the metallic bases

For `m ≥ 1`, base `β_m` (`β² = m β + 1`) and digits `{0,…,m}`, with
`B = {1,…,m-1}`:

* `isUnique_iff_classified`: a stream is the only `{0,…,m}` stream with its value
  iff it is `0^∞`, `m^∞`, `0^r B^ℕ` or `m^r B^ℕ` (`r ≥ 0`);
* `isUnique_golden_iff`: at `m = 1` (`β = φ`, `B = ∅`) only `0^∞` and `1^∞`;
* `zeroPrefixed_of_isUnique_of_lt_one`: on `[0, 1)` only `0^∞` and `0^r B^ℕ` occur;
* `univoque_one`, `univoque_two_countable`, `univoque_not_countable`: the set of
  uniquely representable `x ∈ [0, 1)` is `{0}` at `m = 1`, countable at `m = 2`,
  and receives an injection from `ℕ → Bool` (so is uncountable) for `m ≥ 3`.

The derivation is the one recorded in the research route: by the criterion
(`isUnique_iff_tails`, with `m/(β-1) - 1 = β⁻¹`) a positive digit is never followed
by `0`, and by reflection a digit below `m` is never followed by `m`; so endpoint
digits form an initial constant run. Sufficiency is `isUnique_of_low` and its
reflection. No novelty is claimed (de Vries–Komornik; Glendinning–Sidorov at `φ`).
Source decision: `docs/beta-numeration-research-route-2026-11-27.md`.
-/

set_option autoImplicit false

namespace Psc.BetaMetallic

open Psc.BetaNumeration

theorem beta_le_succ {m : ℕ} (hm : 1 ≤ m) : beta m ≤ m + 1 := by
  have h := beta_sub m hm
  have := rinv_lt_one (one_lt_beta hm)
  linarith

/-- The criterion at `β_m`: digits below `m` need tails below `1`, positive digits
need tails above `β⁻¹`. -/
theorem isUnique_iff_metallic {m : ℕ} (hm : 1 ≤ m) {d : ℕ → ℕ} :
    IsUnique (beta m) m d ↔ Bounded m d ∧
      (∀ n, d n < m → value (beta m) (shift d (n + 1)) < 1) ∧
      (∀ n, 0 < d n → (beta m)⁻¹ < value (beta m) (shift d (n + 1))) := by
  rw [isUnique_iff_tails (one_lt_beta hm) (beta_le_succ hm), top_sub_one hm]

/-- In a uniquely represented stream a positive digit is followed by a positive digit. -/
theorem pos_succ_of_isUnique {m : ℕ} (hm : 1 ≤ m) {d : ℕ → ℕ} (hu : IsUnique (beta m) m d)
    {n : ℕ} (hn : 0 < d n) : 0 < d (n + 1) := by
  obtain ⟨hd, hup, hdown⟩ := (isUnique_iff_metallic hm).mp hu
  have hβ := one_lt_beta hm
  by_contra h0
  have h0' : d (n + 1) = 0 := by omega
  have h1 := hdown n hn
  have h2 := hup (n + 1) (by omega)
  have h3 := mul_value_shift hβ hd (n + 1)
  rw [h0', Nat.cast_zero, zero_add] at h3
  have h4 := mul_lt_mul_of_pos_left h1 (by linarith : (0 : ℝ) < beta m)
  rw [mul_inv_cancel₀ (by linarith : (0 : ℝ) < beta m).ne'] at h4
  linarith

/-- In a uniquely represented stream a digit below `m` is followed by a digit below `m`. -/
theorem lt_succ_of_isUnique {m : ℕ} (hm : 1 ≤ m) {d : ℕ → ℕ} (hu : IsUnique (beta m) m d)
    {n : ℕ} (hn : d n < m) : d (n + 1) < m := by
  have h := pos_succ_of_isUnique hm (hu.reflect (one_lt_beta hm)) (n := n)
    (show 0 < reflect m d n by simp only [reflect]; omega)
  simp only [reflect] at h
  omega

theorem pos_from {m : ℕ} (hm : 1 ≤ m) {d : ℕ → ℕ} (hu : IsUnique (beta m) m d) {r : ℕ}
    (hr : 0 < d r) : ∀ i, r ≤ i → 0 < d i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact hr
  | succ i _ ih => exact pos_succ_of_isUnique hm hu ih

theorem lt_from {m : ℕ} (hm : 1 ≤ m) {d : ℕ → ℕ} (hu : IsUnique (beta m) m d) {r : ℕ}
    (hr : d r < m) : ∀ i, r ≤ i → d i < m := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact hr
  | succ i _ ih => exact lt_succ_of_isUnique hm hu ih

/-! ## The classification -/

/-- Digits in `B = {1,…,m-1}` from index `r` on. -/
def InteriorFrom (m r : ℕ) (d : ℕ → ℕ) : Prop := ∀ i, r ≤ i → 1 ≤ d i ∧ d i + 1 ≤ m

/-- `0^∞`, `m^∞`, `0^r B^ℕ` or `m^r B^ℕ`. -/
def Classified (m : ℕ) (d : ℕ → ℕ) : Prop :=
  (∀ n, d n = 0) ∨ (∀ n, d n = m) ∨
    ∃ r, InteriorFrom m r d ∧ ((∀ i < r, d i = 0) ∨ (∀ i < r, d i = m))

theorem classified_of_isUnique {m : ℕ} (hm : 1 ≤ m) {d : ℕ → ℕ} (hu : IsUnique (beta m) m d) :
    Classified m d := by
  have hd := hu.1
  by_cases hz : ∀ n, d n = 0
  · exact Or.inl hz
  push_neg at hz
  obtain ⟨r, hr, hmin⟩ : ∃ r, 0 < d r ∧ ∀ i < r, ¬ 0 < d i := by
    have hex : ∃ n, 0 < d n := let ⟨n, hn⟩ := hz; ⟨n, Nat.pos_of_ne_zero hn⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hbefore : ∀ i < r, d i = 0 := fun i hi => by have := hmin i hi; omega
  have hpos := pos_from hm hu hr
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · -- Every digit is positive: `m^∞` or `m^s B^ℕ`.
    subst hr0
    by_cases hM : ∀ n, d n = m
    · exact Or.inr (Or.inl hM)
    push_neg at hM
    obtain ⟨s, hs, hmin'⟩ : ∃ s, d s < m ∧ ∀ i < s, ¬ d i < m := by
      have hex : ∃ n, d n < m := let ⟨n, hn⟩ := hM; ⟨n, lt_of_le_of_ne (hd n) hn⟩
      exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
    have hlt := lt_from hm hu hs
    refine Or.inr (Or.inr ⟨s, fun i hi => ?_, Or.inr fun i hi => ?_⟩)
    · have := hpos i (Nat.zero_le _)
      have := hlt i hi
      omega
    have := hmin' i hi
    have := hd i
    omega
  · -- A zero precedes the first positive digit, so every later digit is below `m`.
    have h1 : d (r - 1) < m := by have := hbefore (r - 1) (by omega); omega
    have h2 := lt_succ_of_isUnique hm hu h1
    rw [Nat.sub_add_cancel hr0] at h2
    have hlt := lt_from hm hu h2
    refine Or.inr (Or.inr ⟨r, fun i hi => ?_, Or.inl hbefore⟩)
    have := hpos i hi
    have := hlt i hi
    omega

/-- `0^∞` and `0^r B^ℕ` are uniquely represented. -/
theorem isUnique_of_zeroPrefixed {m : ℕ} (hm : 1 ≤ m) {d : ℕ → ℕ}
    (hd : (∀ n, d n = 0) ∨ ∃ r, InteriorFrom m r d ∧ ∀ i < r, d i = 0) :
    IsUnique (beta m) m d := by
  rcases hd with hz | ⟨r, hint, hz⟩
  · exact isUnique_of_low hm (fun n => by rw [hz n]; exact Nat.zero_le _)
      (fun n hn => by rw [hz n] at hn; exact absurd hn (lt_irrefl 0))
  · refine isUnique_of_low hm (fun n => ?_) (fun n hn k => ?_)
    · rcases lt_or_ge n r with h | h
      · rw [hz n h]; exact Nat.zero_le _
      · have := hint n h; omega
    · have hnr : r ≤ n := by
        by_contra h
        rw [hz n (by omega)] at hn
        omega
      exact (hint _ (by omega)).1

theorem classified_reflect {m : ℕ} {d : ℕ → ℕ} (hd : Bounded m d)
    (h : (∀ n, d n = m) ∨ ∃ r, InteriorFrom m r d ∧ ∀ i < r, d i = m) :
    (∀ n, reflect m d n = 0) ∨ ∃ r, InteriorFrom m r (reflect m d) ∧ ∀ i < r, reflect m d i = 0 := by
  rcases h with hM | ⟨r, hint, hM⟩
  · exact Or.inl fun n => by simp only [reflect, hM n, Nat.sub_self]
  · refine Or.inr ⟨r, fun i hi => ?_, fun i hi => by simp only [reflect, hM i hi, Nat.sub_self]⟩
    have := hint i hi
    have := hd i
    simp only [reflect]
    omega

/-- **Classification** of uniquely represented streams at `β_m`. -/
theorem isUnique_iff_classified {m : ℕ} (hm : 1 ≤ m) {d : ℕ → ℕ} :
    IsUnique (beta m) m d ↔ Classified m d := by
  refine ⟨classified_of_isUnique hm, fun hc => ?_⟩
  rcases hc with hz | hM | ⟨r, hint, hz | hM⟩
  · exact isUnique_of_zeroPrefixed hm (Or.inl hz)
  · have hd : Bounded m d := fun n => (hM n).le
    have h := (isUnique_of_zeroPrefixed hm (classified_reflect hd (Or.inl hM))).reflect
      (one_lt_beta hm)
    rwa [reflect_reflect hd] at h
  · exact isUnique_of_zeroPrefixed hm (Or.inr ⟨r, hint, hz⟩)
  · have hd : Bounded m d := fun n => by
      rcases lt_or_ge n r with h | h
      · exact (hM n h).le
      · have := hint n h; omega
    have h := (isUnique_of_zeroPrefixed hm
      (classified_reflect hd (Or.inr ⟨r, hint, hM⟩))).reflect (one_lt_beta hm)
    rwa [reflect_reflect hd] at h

/-- At `m = 1` (`β = φ`) only the two constant streams are uniquely represented. -/
theorem isUnique_golden_iff {d : ℕ → ℕ} :
    IsUnique (beta 1) 1 d ↔ (∀ n, d n = 0) ∨ (∀ n, d n = 1) := by
  rw [isUnique_iff_classified le_rfl]
  constructor
  · rintro (h | h | ⟨r, hr, -⟩)
    · exact Or.inl h
    · exact Or.inr h
    · have := hr r le_rfl
      exfalso
      omega
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-! ## Uniquely representable numbers in `[0, 1)` -/

/-- A uniquely represented stream with value below `1` is `0^∞` or `0^r B^ℕ`. -/
theorem zeroPrefixed_of_isUnique_of_lt_one {m : ℕ} (hm : 1 ≤ m) {d : ℕ → ℕ}
    (hu : IsUnique (beta m) m d) (hlt : value (beta m) d < 1) :
    (∀ n, d n = 0) ∨ ∃ r, InteriorFrom m r d ∧ ∀ i < r, d i = 0 := by
  have hβ := one_lt_beta hm
  have hd := hu.1
  -- A leading `m` followed by positive digits has value above `1`.
  have big : d 0 = m → (∀ i, 1 ≤ d i) → False := by
    intro h0 hpos
    have hR := inv_lt_value_of_pos hm (hd.shift 1) (fun i => hpos (i + 1))
    have hstep := value_step hβ hd
    rw [h0] at hstep
    have hsub := beta_sub m hm
    have hinv : (beta m)⁻¹ * beta m = 1 := inv_mul_cancel₀ (by linarith)
    have : (beta m)⁻¹ * ((m : ℝ) + (beta m)⁻¹) < value (beta m) d := by
      rw [hstep]
      exact mul_lt_mul_of_pos_left (by linarith) (rinv_pos hβ)
    rw [show (m : ℝ) + (beta m)⁻¹ = beta m by linarith, hinv] at this
    linarith
  rcases classified_of_isUnique hm hu with hz | hM | ⟨r, hint, hz | hM⟩
  · exact Or.inl hz
  · exact (big (hM 0) fun i => by rw [hM i]; exact hm).elim
  · exact Or.inr ⟨r, hint, hz⟩
  · rcases Nat.eq_zero_or_pos r with hr | hr
    · exact Or.inr ⟨r, hint, fun i hi => by omega⟩
    · refine (big (hM 0 hr) fun i => ?_).elim
      rcases lt_or_ge i r with h | h
      · rw [hM i h]; exact hm
      · exact (hint i h).1

/-- The uniquely representable numbers in `[0, 1)`. -/
def univoque (m : ℕ) : Set ℝ :=
  {x | x < 1 ∧ ∃ d, IsUnique (beta m) m d ∧ value (beta m) d = x}

theorem univoque_one : univoque 1 = {0} := by
  ext x
  constructor
  · rintro ⟨hx, d, hu, rfl⟩
    rcases zeroPrefixed_of_isUnique_of_lt_one le_rfl hu hx with hz | ⟨r, hint, -⟩
    · have : d = fun _ => 0 := funext hz
      rw [this, value_zero]
      exact Set.mem_singleton _
    · have := hint r le_rfl
      exfalso
      omega
  · rintro rfl
    exact ⟨by norm_num, fun _ => 0,
      isUnique_of_zeroPrefixed le_rfl (Or.inl fun _ => rfl), value_zero _⟩

/-- At `m = 2` (`B = {1}`) the uniquely representable numbers in `[0, 1)` are
`0` and the values of `0^r 1^∞`: a countable set. -/
theorem univoque_two_countable : (univoque 2).Countable := by
  refine ((Set.countable_singleton 0).union
    (Set.countable_range fun r : ℕ => value (beta 2) fun i => if i < r then 0 else 1)).mono ?_
  rintro x ⟨hx, d, hu, rfl⟩
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
  rcases zeroPrefixed_of_isUnique_of_lt_one (by norm_num) hu hx with hz | ⟨r, hint, hz⟩
  · left
    have : d = fun _ => 0 := funext hz
    rw [this, value_zero]
  · right
    refine ⟨r, congrArg _ (funext fun i => ?_)⟩
    split_ifs with h
    · exact (hz i h).symm
    · have := hint i (by omega)
      omega

/-- The interior stream over `{1, 2}` coding `s`. -/
def pairDigits (s : ℕ → Bool) (n : ℕ) : ℕ := if s n then 2 else 1

/-- For `m ≥ 3` (`{1, 2} ⊆ B`) the interior streams over `{1, 2}` give an injection
from `ℕ → Bool` into the uniquely representable numbers in `[0, 1)`. -/
theorem univoque_injection {m : ℕ} (hm : 3 ≤ m) :
    ∃ f : (ℕ → Bool) → ℝ, Function.Injective f ∧ ∀ s, f s ∈ univoque m := by
  have hint : ∀ s n, 1 ≤ pairDigits s n ∧ pairDigits s n + 1 ≤ m := fun s n => by
    simp only [pairDigits]; split_ifs <;> omega
  refine ⟨fun s => value (beta m) (pairDigits s), fun s t hst => ?_, fun s =>
    ⟨(interior_value_mem (by omega) (hint s)).2, pairDigits s,
      isUnique_interior (by omega) (hint s), rfl⟩⟩
  have hu := isUnique_interior (by omega) (hint t)
  have heq := hu.2 (pairDigits s) (fun n => by have := hint s n; omega) hst
  funext n
  have h := congrFun heq n
  simp only [pairDigits] at h
  cases hs : s n <;> cases ht : t n <;> simp [hs, ht] at h ⊢

theorem univoque_not_countable {m : ℕ} (hm : 3 ≤ m) : ¬ (univoque m).Countable := by
  obtain ⟨f, hf, hs⟩ := univoque_injection hm
  exact not_countable_of_nat_bool f hf hs

end Psc.BetaMetallic
