import PacketLengthBound

namespace Psc.RenewalPacketReflection
/-- Exact quadratic power-basis sign enclosure, independent of root isolation.
The caller must establish the root equation and enclosure of the actual root. -/
def lower (a b c : ℤ) (lo hi : ℚ) : ℚ :=
  a + b * (if 0 ≤ b then lo else hi) +
    c * (if 0 ≤ c then lo^2 else hi^2)

theorem lower_sound (a b c : ℤ) (lo hi : ℚ) (x : ℝ)
    (h0 : 0 ≤ lo) (hl : (lo : ℝ) ≤ x) (hh : x ≤ (hi : ℝ)) :
    (lower a b c lo hi : ℝ) ≤ a + b*x + c*x^2 := by
  have h0r : (0 : ℝ) ≤ lo := by exact_mod_cast h0
  have hx := h0r.trans hl
  have hs : (lo : ℝ)^2 ≤ x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (add_nonneg hx h0r)]
  have ht : x^2 ≤ (hi : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hh) (add_nonneg hx (hx.trans hh))]
  have hlin : (b : ℝ) * (if 0 ≤ b then (lo : ℝ) else (hi : ℝ)) ≤ b*x := by
    split <;> rename_i h
    · exact mul_le_mul_of_nonneg_left hl (by exact_mod_cast h)
    · exact mul_le_mul_of_nonpos_left hh (by exact_mod_cast (le_of_lt (lt_of_not_ge h)))
  have hquad : (c : ℝ) * (if 0 ≤ c then (lo : ℝ)^2 else (hi : ℝ)^2) ≤ c*x^2 := by
    split <;> rename_i h
    · exact mul_le_mul_of_nonneg_left hs (by exact_mod_cast h)
    · exact mul_le_mul_of_nonpos_left ht (by exact_mod_cast (le_of_lt (lt_of_not_ge h)))
  unfold lower
  push_cast
  by_cases hb : 0 ≤ b <;> by_cases hc : 0 ≤ c <;>
    simp only [hb, hc, ite_true, ite_false] at hlin hquad ⊢ <;> push_cast <;> linarith

def sign (a b c : ℤ) (lo hi : ℚ) : Option Int :=
  if a = 0 ∧ b = 0 ∧ c = 0 then some 0
  else if 0 < lower a b c lo hi then some 1
  else if 0 < lower (-a) (-b) (-c) lo hi then some (-1)
  else none

theorem sign_sound (a b c : ℤ) (lo hi : ℚ) (x : ℝ)
    (h0 : 0 ≤ lo) (hl : (lo : ℝ) ≤ x) (hh : x ≤ (hi : ℝ))
    (z : Int) (h : sign a b c lo hi = some z) :
    (z = 0 ∧ (a : ℝ) + b*x + c*x^2 = 0) ∨
    (z = 1 ∧ 0 < (a : ℝ) + b*x + c*x^2) ∨
    (z = -1 ∧ (a : ℝ) + b*x + c*x^2 < 0) := by
  unfold sign at h
  split at h
  · rename_i hz
    obtain ⟨rfl,rfl,rfl⟩ := hz
    simp at h
    subst z
    exact Or.inl ⟨rfl, by norm_num⟩
  · split at h
    · rename_i hp
      simp at h
      subst z
      exact Or.inr (Or.inl ⟨rfl, lt_of_lt_of_le (by exact_mod_cast hp)
        (lower_sound a b c lo hi x h0 hl hh)⟩)
    · split at h
      · rename_i hn
        simp at h
        subst z
        have ht := lt_of_lt_of_le (show (0 : ℝ) < (lower (-a) (-b) (-c) lo hi : ℝ) by exact_mod_cast hn)
          (lower_sound (-a) (-b) (-c) lo hi x h0 hl hh)
        push_cast at ht
        exact Or.inr (Or.inr ⟨rfl, by linarith⟩)
      · simp at h

#print axioms sign_sound
#print axioms lower_sound
end Psc.RenewalPacketReflection
