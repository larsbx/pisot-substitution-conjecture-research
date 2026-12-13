import BestPeresRankBinding

/-! Exact power-basis arithmetic and literal row correspondence.
An isolating interval must contain the actual Perron root; interval endpoints
alone do not identify that root. -/
namespace Psc.BestPeresFieldBinding

open Psc.BestPeresReverse Psc.OccurrenceTransport Psc.OccurrenceMass
open PscVerif.PhysicalMass PscVerif.OccurrenceMassCounts
open scoped BigOperators

structure Cubic where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  deriving DecidableEq

def eval (β : ℝ) (a : Cubic) : ℝ :=
  a.a0 + a.a1 * β + a.a2 * β^2

def mulBeta (c : Cubic) (a : Cubic) : Cubic :=
  ⟨-c.a0*a.a2, a.a0-c.a1*a.a2, a.a1-c.a2*a.a2⟩

theorem eval_mulBeta (β : ℝ) (c a : Cubic)
    (hroot : β^3 + c.a2*β^2 + c.a1*β + c.a0 = 0) :
    eval β (mulBeta c a) = β * eval β a := by
  simp only [eval, mulBeta, Int.cast_mul, Int.cast_neg, Int.cast_sub]
  linear_combination -(a.a2 : ℝ) * hroot

/-- Rational interval sign certificate. Coefficients may have either sign.
The claimed lower bound is a sum of independently certified term bounds. -/
theorem eval_lower (β lo hi : ℝ) (a : Cubic)
    (hlo : 0 ≤ lo) (hl : lo ≤ β) (hh : β ≤ hi)
    (h1l : 0 ≤ a.a1 → 0 ≤ (a.a1 : ℝ) * lo + a.a0 +
        (if 0 ≤ a.a2 then (a.a2 : ℝ)*lo^2 else (a.a2 : ℝ)*hi^2))
    (h1h : a.a1 < 0 → 0 ≤ (a.a1 : ℝ) * hi + a.a0 +
        (if 0 ≤ a.a2 then (a.a2 : ℝ)*lo^2 else (a.a2 : ℝ)*hi^2)) :
    0 ≤ eval β a := by
  have hb : 0 ≤ β := hlo.trans hl
  have hhi : 0 ≤ hi := hb.trans hh
  have hslo : lo^2 ≤ β^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (add_nonneg hlo hb)]
  have hshi : β^2 ≤ hi^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hh) (add_nonneg hb hhi)]
  by_cases h1 : 0 ≤ a.a1 <;> by_cases h2 : 0 ≤ a.a2
  · have h := h1l h1
    simp only [if_pos h2] at h
    have e1 := mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ a.a1 by exact_mod_cast h1)
    have e2 := mul_le_mul_of_nonneg_left hslo (show (0:ℝ) ≤ a.a2 by exact_mod_cast h2)
    unfold eval
    linarith
  · have h := h1l h1
    simp only [if_neg h2] at h
    have e1 := mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ a.a1 by exact_mod_cast h1)
    have e2 := mul_le_mul_of_nonpos_left hshi (show (a.a2:ℝ) ≤ 0 by exact_mod_cast (le_of_lt (lt_of_not_ge h2)))
    unfold eval
    linarith
  · have h := h1h (lt_of_not_ge h1)
    simp only [if_pos h2] at h
    have e1 := mul_le_mul_of_nonpos_left hh (show (a.a1:ℝ) ≤ 0 by exact_mod_cast (le_of_lt (lt_of_not_ge h1)))
    have e2 := mul_le_mul_of_nonneg_left hslo (show (0:ℝ) ≤ a.a2 by exact_mod_cast h2)
    unfold eval
    linarith
  · have h := h1h (lt_of_not_ge h1)
    simp only [if_neg h2] at h
    have e1 := mul_le_mul_of_nonpos_left hh (show (a.a1:ℝ) ≤ 0 by exact_mod_cast (le_of_lt (lt_of_not_ge h1)))
    have e2 := mul_le_mul_of_nonpos_left hshi (show (a.a2:ℝ) ≤ 0 by exact_mod_cast (le_of_lt (lt_of_not_ge h2)))
    unfold eval
    linarith

/-- A checked exact row is identified with the canonical native count by
membership equivalence on *positions*, not by equal target labels alone. -/
theorem row_count (s : Fin 3 → Word) (S : Finset Packet)
    (p q : PacketState S)
    (r : Finset (Psc.OccurrenceMassStrict.Positions s p.val))
    (hr : ∀ e, e ∈ r ↔ digitPacket s p.val e.1 e.2 = q.val) :
    Psc.OccurrenceMassStrict.forwardCounts s S p q = (r.card : ℝ) := by
  classical
  unfold Psc.OccurrenceMassStrict.forwardCounts rowCount
  congr 1
  apply congrArg Finset.card
  ext e
  simp [hr]

/-- Exact normalization of the unnormalized integer multiplicity action. -/
theorem unnormalized_evolve (s : Fin 3 → Word) (S : Finset Packet)
    (β : ℝ) (hβ : 0 < β) (h : PacketState S → ℝ) :
    ∀ n (p : PacketState S),
      evolve (Psc.OccurrenceMassStrict.forwardCounts s S) h n p =
        β^n * evolve (normalizedCounts s S β) h n p := by
  intro n
  induction n with
  | zero => intro p; simp [evolve]
  | succ n ih =>
    intro p
    rw [evolve_succ, evolve_succ]
    have he : evolve (Psc.OccurrenceMassStrict.forwardCounts s S) h n =
        fun j => β^n * evolve (normalizedCounts s S β) h n j := funext (ih)
    rw [he, action_scale, normalized_action, pow_succ]
    field_simp [ne_of_gt hβ] <;> ring

/-- A cross-multiplied certificate is exactly the normalized block bound. -/
theorem block_of_cross_product (s : Fin 3 → Word) (S : Finset Packet)
    (β : ℝ) (hβ : 0 < β) (h : PacketState S → ℝ)
    (D : ℕ) (num den : ℝ) (hd : 0 < den)
    (hc : ∀ p, den * evolve (Psc.OccurrenceMassStrict.forwardCounts s S) h D p ≤
      num * β^D * h p) :
    ∀ p, evolve (normalizedCounts s S β) h D p ≤ (num / den) * h p := by
  intro p
  have hp := hc p
  rw [unnormalized_evolve s S β hβ h] at hp
  have hpow : 0 < β^D := pow_pos hβ D
  have hn : den * evolve (normalizedCounts s S β) h D p ≤ num * h p := by
    have hcross :
        (den * evolve (normalizedCounts s S β) h D p) * β^D ≤ (num * h p) * β^D := by
      calc
        _ = den * (β^D * evolve (normalizedCounts s S β) h D p) := by ring
        _ ≤ num * β^D * h p := hp
        _ = _ := by ring
    exact le_of_mul_le_mul_right hcross hpow
  calc
    evolve (normalizedCounts s S β) h D p ≤ (num * h p) / den :=
      (le_div_iff₀ hd).2 (by simpa only [mul_comm] using hn)
    _ = (num / den) * h p := by ring

/-- Reflection of each exact coefficient vector into the finite row recurrence.
The row certificate supplies integer coefficients, not floating evaluations. -/
def add (a b : Cubic) : Cubic :=
  ⟨a.a0+b.a0, a.a1+b.a1, a.a2+b.a2⟩

def scale (k : ℤ) (a : Cubic) : Cubic :=
  ⟨k*a.a0, k*a.a1, k*a.a2⟩

theorem eval_add (β : ℝ) (a b : Cubic) :
    eval β (add a b) = eval β a + eval β b := by
  simp only [eval, add, Int.cast_add]
  ring

theorem eval_scale (β : ℝ) (k : ℤ) (a : Cubic) :
    eval β (scale k a) = k * eval β a := by
  simp only [eval, scale, Int.cast_mul]
  ring

def coeffSum {ι : Type*} (r : Finset ι) (f : ι → Cubic) : Cubic :=
  ⟨∑ i ∈ r, (f i).a0, ∑ i ∈ r, (f i).a1, ∑ i ∈ r, (f i).a2⟩

theorem eval_sum {ι : Type*} (β : ℝ) (r : Finset ι) (f : ι → Cubic) :
    eval β (coeffSum r f) = ∑ i ∈ r, eval β (f i) := by
  simp only [eval, coeffSum, Int.cast_sum, Finset.sum_mul, Finset.sum_add_distrib]

def coeffEvolve {ι : Type*} [Fintype ι] (N : ι → ι → ℤ)
    (h : ι → Cubic) : ℕ → ι → Cubic
  | 0 => h
  | n+1 => fun i => coeffSum Finset.univ (fun j => scale (N i j) (coeffEvolve N h n j))

theorem eval_coeffEvolve {ι : Type*} [Fintype ι] (β : ℝ)
    (N : ι → ι → ℤ) (h : ι → Cubic) :
    ∀ n i, eval β (coeffEvolve N h n i) =
      evolve (fun i j => (N i j : ℝ)) (fun i => eval β (h i)) n i := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    simp only [coeffEvolve, eval_sum, eval_scale, ih, evolve, action]

def betaPower (c : Cubic) : ℕ → Cubic → Cubic
  | 0, a => a
  | n+1, a => mulBeta c (betaPower c n a)

theorem eval_betaPower (β : ℝ) (c : Cubic)
    (hroot : β^3 + c.a2*β^2 + c.a1*β + c.a0 = 0) :
    ∀ n a, eval β (betaPower c n a) = β^n * eval β a := by
  intro n
  induction n with
  | zero => intro a; simp [betaPower]
  | succ n ih =>
    intro a
    rw [betaPower, eval_mulBeta β c _ hroot, ih, pow_succ]
    ring

/-- Algebraic coefficient comparison suffices for the concrete rational
block. Unlike the initial adapter, the native real block is derived,
not passed as an independent premise. -/
theorem coefficient_block (s : Fin 3 → Word) (S : Finset Packet)
    (ℓ : Fin 3 → ℝ) (β : ℝ) (hβ : 0 < β) (c : Cubic)
    (hroot : β^3 + c.a2*β^2 + c.a1*β + c.a0 = 0)
    (N : PacketState S → PacketState S → ℤ)
    (hN : ∀ i j, (N i j : ℝ) = Psc.OccurrenceMassStrict.forwardCounts s S i j)
    (h : PacketState S → Cubic)
    (hh : ∀ i, eval β (h i) = packetMass ℓ i.val)
    (D : ℕ) (num den : ℤ) (hd : 0 < den)
    (hc : ∀ i, 0 ≤ eval β (add (scale num (betaPower c D (h i)))
       (scale (-den) (coeffEvolve N h D i)))) :
    ∀ i, evolve (normalizedCounts s S β) (fun j => packetMass ℓ j.val) D i ≤
      ((num : ℝ) / den) * packetMass ℓ i.val := by
  apply block_of_cross_product s S β hβ _ D (num : ℝ) (den : ℝ)
    (by exact_mod_cast hd)
  intro i
  have H := hc i
  simp only [eval_add, eval_scale, eval_betaPower β c hroot, eval_coeffEvolve,
    Int.cast_neg, hh, hN] at H
  linarith

#print axioms Psc.BestPeresFieldBinding.eval_mulBeta
#print axioms Psc.BestPeresFieldBinding.eval_lower
#print axioms Psc.BestPeresFieldBinding.row_count
#print axioms Psc.BestPeresFieldBinding.unnormalized_evolve
#print axioms Psc.BestPeresFieldBinding.block_of_cross_product
#print axioms Psc.BestPeresFieldBinding.eval_add
#print axioms Psc.BestPeresFieldBinding.eval_scale
#print axioms Psc.BestPeresFieldBinding.eval_sum
#print axioms Psc.BestPeresFieldBinding.eval_coeffEvolve
#print axioms Psc.BestPeresFieldBinding.eval_betaPower
#print axioms Psc.BestPeresFieldBinding.coefficient_block
end Psc.BestPeresFieldBinding
