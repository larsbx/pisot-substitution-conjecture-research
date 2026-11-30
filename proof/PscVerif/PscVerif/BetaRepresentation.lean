import PscVerif.BetaNumeration
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Set.Countable

/-!
# Representability, the necessity of the tail criterion, and reflection

For `1 < β ≤ m + 1` every point of `[0, m/(β-1)]` is the value of a `{0,…,m}`
stream (`exists_value_eq`), obtained by the greedy algorithm capped at `m`. The
value is identified without limits: the difference between the greedy orbit and the
tail values is multiplied by `β` at each step and stays bounded, so it vanishes
(`eq_zero_of_expanding`).

Representability turns the sufficient uniqueness criterion of
`PscVerif.BetaNumeration` into a characterization (`isUnique_iff_tails`): if a digit
below `m` had a tail value `≥ 1`, raising it and representing the lowered tail gives
a second expansion; symmetrically for a positive digit with a tail value
`≤ m/(β-1) - 1`. The reflection `d ↦ m - d` maps values `v ↦ m/(β-1) - v` and
preserves uniqueness (`IsUnique.reflect`).

`not_countable_of_nat_bool` is the diagonal argument used for the continuum
statements downstream.
Source decision: `docs/beta-numeration-research-route-2026-11-27.md`.
-/

set_option autoImplicit false

namespace Psc.BetaNumeration

/-! ## Expanding sequences and agreement -/

/-- A bounded sequence multiplied by `β > 1` at every step vanishes. -/
theorem eq_zero_of_expanding {β C : ℝ} (hβ : 1 < β) {G : ℕ → ℝ}
    (hG : ∀ n, G (n + 1) = β * G n) (hC : ∀ n, |G n| ≤ C) : G 0 = 0 := by
  have hpow : ∀ n, G n = β ^ n * G 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [hG, ih, pow_succ]; ring
  by_contra h0
  have hpos : 0 < |G 0| := abs_pos.mpr h0
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / |G 0|) hβ
  have h1 := hC n
  rw [hpow, abs_mul, abs_of_pos (pow_pos (by linarith) n)] at h1
  rw [div_lt_iff₀ hpos] at hn
  linarith

/-- The value of the zero stream. -/
@[simp] theorem value_zero (β : ℝ) : value β (fun _ => 0) = 0 := by
  simp [value]

section Agree

variable {β : ℝ} (hβ : 1 < β)
include hβ

/-- `β⁻¹ (dₙ + tail)`: the tail recursion read forwards. -/
theorem value_shift_step {m : ℕ} {d : ℕ → ℕ} (hd : Bounded m d) (n : ℕ) :
    value β (shift d n) = β⁻¹ * (d n + value β (shift d (n + 1))) := by
  rw [← mul_value_shift hβ hd n, ← mul_assoc, inv_mul_cancel₀ (by linarith : (0 : ℝ) < β).ne',
    one_mul]

/-- Streams agreeing before `n` with equal tails at `n` have equal values. -/
theorem value_eq_of_agree {m : ℕ} {d e : ℕ → ℕ} (hd : Bounded m d) (he : Bounded m e)
    {n : ℕ} (hagree : ∀ i < n, d i = e i)
    (htail : value β (shift d n) = value β (shift e n)) : value β d = value β e := by
  have key : ∀ j, j ≤ n → value β (shift d (n - j)) = value β (shift e (n - j)) := by
    intro j
    induction j with
    | zero => intro _; simpa using htail
    | succ j ih =>
      intro hj
      have h := ih (by omega)
      rw [value_shift_step hβ hd, value_shift_step hβ he, hagree _ (by omega),
        show n - (j + 1) + 1 = n - j by omega, h]
  simpa using key n le_rfl

end Agree

/-! ## Prepending and splicing -/

/-- Prepend the digit `c`. -/
def cons (c : ℕ) (t : ℕ → ℕ) : ℕ → ℕ := fun i => if i = 0 then c else t (i - 1)

/-- Keep the first `n` digits of `d`, then continue with `t`. -/
def splice (d : ℕ → ℕ) (n : ℕ) (t : ℕ → ℕ) : ℕ → ℕ := fun i => if i < n then d i else t (i - n)

@[simp] theorem cons_zero (c : ℕ) (t : ℕ → ℕ) : cons c t 0 = c := rfl

@[simp] theorem cons_succ (c : ℕ) (t : ℕ → ℕ) (i : ℕ) : cons c t (i + 1) = t i := by
  simp [cons]

theorem shift_cons_one (c : ℕ) (t : ℕ → ℕ) : shift (cons c t) 1 = t := by
  funext k; simp [shift]

theorem shift_splice (d : ℕ → ℕ) (n : ℕ) (t : ℕ → ℕ) : shift (splice d n t) n = t := by
  funext k
  simp only [shift, splice, if_neg (show ¬ (k + n < n) by omega), Nat.add_sub_cancel]

theorem splice_of_lt (d : ℕ → ℕ) {n i : ℕ} (t : ℕ → ℕ) (h : i < n) : splice d n t i = d i := by
  simp [splice, h]

theorem splice_self (d : ℕ → ℕ) (n : ℕ) (t : ℕ → ℕ) : splice d n t n = t 0 := by
  simp [splice]

theorem Bounded.cons {m c : ℕ} {t : ℕ → ℕ} (ht : Bounded m t) (hc : c ≤ m) :
    Bounded m (cons c t) := by
  intro i; unfold Psc.BetaNumeration.cons; split_ifs
  · exact hc
  · exact ht _

theorem Bounded.splice {m n : ℕ} {d t : ℕ → ℕ} (hd : Bounded m d) (ht : Bounded m t) :
    Bounded m (splice d n t) := by
  intro i; unfold Psc.BetaNumeration.splice; split_ifs
  · exact hd _
  · exact ht _

section Splice

variable {β : ℝ} (hβ : 1 < β)
include hβ

theorem value_cons {m c : ℕ} {t : ℕ → ℕ} (ht : Bounded m t) (hc : c ≤ m) :
    value β (cons c t) = β⁻¹ * (c + value β t) := by
  rw [value_step hβ (ht.cons hc), shift_cons_one, cons_zero]

/-- Splicing in a tail of the same value keeps the value. -/
theorem value_splice {m n : ℕ} {d t : ℕ → ℕ} (hd : Bounded m d) (ht : Bounded m t)
    (h : value β t = value β (shift d n)) : value β (splice d n t) = value β d :=
  value_eq_of_agree hβ (hd.splice ht) hd (fun _ hi => splice_of_lt d t hi)
    (by rw [shift_splice, h])

end Splice

/-! ## Representability -/

/-- The greedy digit capped at `m`. -/
noncomputable def capDigit (β : ℝ) (m : ℕ) (y : ℝ) : ℕ := min m ⌊β * y⌋₊

/-- The capped greedy orbit of `x`. -/
noncomputable def capOrbit (β : ℝ) (m : ℕ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => β * capOrbit β m x n - capDigit β m (capOrbit β m x n)

/-- The capped greedy expansion of `x`. -/
noncomputable def capExpansion (β : ℝ) (m : ℕ) (x : ℝ) (n : ℕ) : ℕ :=
  capDigit β m (capOrbit β m x n)

theorem capOrbit_succ (β : ℝ) (m : ℕ) (x : ℝ) (n : ℕ) :
    capOrbit β m x (n + 1) = β * capOrbit β m x n - capDigit β m (capOrbit β m x n) := rfl

section Represent

variable {β : ℝ} {m : ℕ} (hβ : 1 < β) (hβm : β ≤ m + 1)
include hβ hβm

theorem one_le_top : 1 ≤ (m : ℝ) / (β - 1) := by
  rw [le_div_iff₀ (by linarith)]; linarith

theorem capOrbit_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ m / (β - 1)) (n : ℕ) :
    0 ≤ capOrbit β m x n ∧ capOrbit β m x n ≤ m / (β - 1) := by
  have hM := one_le_top hβ hβm
  have hβ1 : (0 : ℝ) < β - 1 := by linarith
  have htop : β * ((m : ℝ) / (β - 1)) - m = m / (β - 1) := by
    field_simp
    ring
  induction n with
  | zero => exact ⟨hx0, hx1⟩
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    rw [capOrbit_succ]
    have hby : 0 ≤ β * capOrbit β m x n := mul_nonneg (by linarith) h0
    unfold capDigit
    rcases le_total ⌊β * capOrbit β m x n⌋₊ m with hle | hle
    · rw [min_eq_right hle]
      have f1 := Nat.floor_le hby
      have f2 := Nat.lt_floor_add_one (β * capOrbit β m x n)
      constructor <;> linarith
    · rw [min_eq_left hle]
      have f1 : (m : ℝ) ≤ β * capOrbit β m x n := (Nat.le_floor_iff hby).mp hle
      have f2 : β * capOrbit β m x n ≤ β * ((m : ℝ) / (β - 1)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      constructor <;> linarith

/-- **Representability**: every point of `[0, m/(β-1)]` has a `{0,…,m}` expansion. -/
theorem exists_value_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ m / (β - 1)) :
    ∃ d, Bounded m d ∧ value β d = x := by
  have hd : Bounded m (capExpansion β m x) := fun n => min_le_left _ _
  refine ⟨capExpansion β m x, hd, ?_⟩
  have hG : capOrbit β m x 0 - value β (shift (capExpansion β m x) 0) = 0 :=
    eq_zero_of_expanding hβ
      (G := fun n => capOrbit β m x n - value β (shift (capExpansion β m x) n))
      (C := 2 * (m / (β - 1)))
      (fun n => by
        show capOrbit β m x (n + 1) - value β (shift (capExpansion β m x) (n + 1)) =
          β * (capOrbit β m x n - value β (shift (capExpansion β m x) n))
        have h := mul_value_shift hβ hd n
        have hdn : (capExpansion β m x n : ℝ) = capDigit β m (capOrbit β m x n) := rfl
        rw [hdn] at h
        rw [capOrbit_succ]
        linarith)
      (fun n => by
        show |capOrbit β m x n - value β (shift (capExpansion β m x) n)| ≤ 2 * (m / (β - 1))
        have h1 := capOrbit_mem hβ hβm hx0 hx1 n
        have h2 := value_nonneg hβ (shift (capExpansion β m x) n)
        have h3 := value_le_of_le hβ (hd.shift n)
        rw [abs_le]
        constructor <;> linarith)
  have h0 : capOrbit β m x 0 = x := rfl
  rw [shift_zero, h0] at hG
  linarith

/-! ## Necessity of the tail criterion -/

/-- **Necessity**: a uniquely represented stream satisfies both tail inequalities. -/
theorem tails_of_isUnique {d : ℕ → ℕ} (hu : IsUnique β m d) (n : ℕ) :
    (d n < m → value β (shift d (n + 1)) < 1) ∧
      (0 < d n → (m : ℝ) / (β - 1) - 1 < value β (shift d (n + 1))) := by
  obtain ⟨hd, huniq⟩ := hu
  have hR0 : 0 ≤ value β (shift d (n + 1)) := value_nonneg hβ _
  have hRM : value β (shift d (n + 1)) ≤ m / (β - 1) := value_le_of_le hβ (hd.shift _)
  -- Changing digit `n` to `c` and the tail to `t` keeps the value when the sums agree.
  have swap : ∀ (c : ℕ) (t : ℕ → ℕ), c ≤ m → Bounded m t →
      (c : ℝ) + value β t = d n + value β (shift d (n + 1)) → c = d n := by
    intro c t hc ht hsum
    have hval : value β (splice d n (cons c t)) = value β d := by
      apply value_splice hβ hd (ht.cons hc)
      rw [value_cons hβ ht hc, value_shift_step hβ hd, hsum]
    have heq := huniq _ (hd.splice (ht.cons hc)) hval
    have h2 : splice d n (cons c t) n = c := by rw [splice_self, cons_zero]
    rw [heq] at h2
    exact h2.symm
  constructor
  · intro hlt
    by_contra hge
    push_neg at hge
    obtain ⟨t, ht, hv⟩ :=
      exists_value_eq hβ hβm (x := value β (shift d (n + 1)) - 1) (by linarith) (by linarith)
    have := swap (d n + 1) t (by omega) ht (by push_cast; linarith)
    omega
  · intro hpos
    by_contra hle
    push_neg at hle
    obtain ⟨t, ht, hv⟩ :=
      exists_value_eq hβ hβm (x := value β (shift d (n + 1)) + 1) (by linarith) (by linarith)
    have := swap (d n - 1) t (by have := hd n; omega) ht (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)
    omega

/-- **Uniqueness criterion**, both directions. -/
theorem isUnique_iff_tails {d : ℕ → ℕ} :
    IsUnique β m d ↔ Bounded m d ∧
      (∀ n, d n < m → value β (shift d (n + 1)) < 1) ∧
      (∀ n, 0 < d n → (m : ℝ) / (β - 1) - 1 < value β (shift d (n + 1))) :=
  ⟨fun hu => ⟨hu.1, fun n => (tails_of_isUnique hβ hβm hu n).1,
      fun n => (tails_of_isUnique hβ hβm hu n).2⟩,
    fun ⟨hd, hup, hdown⟩ => isUnique_of_tails hβ hd hup hdown⟩

end Represent

/-! ## Reflection -/

/-- The reflected stream `m - d`. -/
def reflect (m : ℕ) (d : ℕ → ℕ) : ℕ → ℕ := fun n => m - d n

theorem bounded_reflect (m : ℕ) (d : ℕ → ℕ) : Bounded m (reflect m d) := fun _ => Nat.sub_le _ _

theorem reflect_reflect {m : ℕ} {d : ℕ → ℕ} (hd : Bounded m d) : reflect m (reflect m d) = d := by
  funext n
  have := hd n
  simp only [reflect]
  omega

section Reflect

variable {β : ℝ} (hβ : 1 < β)
include hβ

theorem value_reflect {m : ℕ} {d : ℕ → ℕ} (hd : Bounded m d) :
    value β (reflect m d) = m / (β - 1) - value β d := by
  have h1 : HasSum (fun n : ℕ => (m : ℝ) * β⁻¹ ^ (n + 1)) (m / (β - 1)) := by
    rw [← tsum_const_rpow hβ]
    exact ((summable_rpow hβ).mul_left _).hasSum
  calc value β (reflect m d)
      = ∑' n, ((m : ℝ) * β⁻¹ ^ (n + 1) - (d n : ℝ) * β⁻¹ ^ (n + 1)) := by
        unfold value
        exact tsum_congr fun n => by
          simp only [reflect]
          rw [Nat.cast_sub (hd n)]
          ring
    _ = m / (β - 1) - value β d := (h1.sub (summable_value hβ hd).hasSum).tsum_eq

/-- Reflection preserves uniqueness. -/
theorem IsUnique.reflect {m : ℕ} {d : ℕ → ℕ} (hu : IsUnique β m d) :
    IsUnique β m (reflect m d) := by
  obtain ⟨hd, h⟩ := hu
  refine ⟨bounded_reflect m d, fun e he hv => ?_⟩
  have hre : Psc.BetaNumeration.reflect m e = d := h _ (bounded_reflect m e) (by
    rw [value_reflect hβ he, hv, value_reflect hβ hd]
    ring)
  rw [← hre, reflect_reflect he]

end Reflect

/-! ## Diagonal argument -/

/-- `ℕ → Bool` is not countable (Cantor's diagonal argument). -/
theorem not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg fun k => !(g k k)
  have := congrFun hn n
  cases h' : g n n <;> simp [h'] at this

/-- A set receiving an injection from `ℕ → Bool` is not countable. -/
theorem not_countable_of_nat_bool {α : Type*} {s : Set α} (f : (ℕ → Bool) → α)
    (hf : Function.Injective f) (hs : ∀ t, f t ∈ s) : ¬ s.Countable := by
  intro hc
  haveI := hc.to_subtype
  have hinj : Function.Injective fun t : ℕ → Bool => (⟨f t, hs t⟩ : s) :=
    fun a b hab => hf (congrArg Subtype.val hab)
  exact not_countable_nat_bool hinj.countable

end Psc.BetaNumeration
