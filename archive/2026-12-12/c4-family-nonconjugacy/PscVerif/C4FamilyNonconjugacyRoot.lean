import PscVerif.C4ParameterFamilyPisot
import PscVerif.C4ParameterFamilyGreedy

/-! The common expanding root is produced from the literal incidence, rather
than being an additional hypothesis of the family nonconjugacy endpoints. -/
set_option autoImplicit false
namespace Psc.C4FamilyNonconjugacyRoot

open Psc.ParameterFamilyPisot

/-- Actual incidence has an expanding real root, with the literal cubic. -/
theorem exists_expanding_root (k : ℕ) (hk : 1 ≤ k) :
    ∃ b : ℝ, 2 < b ∧ b ^ 3 - (k : ℝ) * b ^ 2 - 2 * b - 2 = 0 := by
  obtain ⟨b, hb, hp, _⟩ := pisot k hk
  refine ⟨b, hb, ?_⟩
  rw [charpoly_eq, aeval_polynomial] at hp
  exact_mod_cast hp

/-- The Perron root chosen from the literal incidence. -/
noncomputable def commonRoot (k : ℕ) (hk : 1 ≤ k) : ℝ :=
  Classical.choose (exists_expanding_root k hk)

theorem commonRoot_gt_two (k : ℕ) (hk : 1 ≤ k) : 2 < commonRoot k hk :=
  (Classical.choose_spec (exists_expanding_root k hk)).1

theorem commonRoot_eq (k : ℕ) (hk : 1 ≤ k) :
    commonRoot k hk ^ 3 - (k : ℝ) * commonRoot k hk ^ 2 - 2 * commonRoot k hk - 2 = 0 :=
  (Classical.choose_spec (exists_expanding_root k hk)).2

/-- The expanding root is unique; the same ordered family cannot be compared
at a different expanding root of its cubic. -/
theorem expanding_root_unique (k : ℕ) (hk : 1 ≤ k) {b c : ℝ}
    (hb : 2 < b) (hc : 2 < c)
    (hp : b ^ 3 - (k : ℝ) * b ^ 2 - 2 * b - 2 = 0)
    (hq : c ^ 3 - (k : ℝ) * c ^ 2 - 2 * c - 2 = 0) : b = c := by
  obtain ⟨r, hr, hrt, hother⟩ := pisot k hk
  have ha (x : ℝ) (hx : 2 < x)
      (he : x ^ 3 - (k : ℝ) * x ^ 2 - 2 * x - 2 = 0) : x = r := by
    have hxroot : Polynomial.aeval (x : ℂ) (incidenceQ k).charpoly = 0 := by
      rw [charpoly_eq, aeval_polynomial]
      exact_mod_cast he
    by_contra hn
    have hne : (x : ℂ) ≠ (r : ℂ) := by exact_mod_cast hn
    have hh := hother (x : ℂ) hxroot hne
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < x)] at hh
    linarith
  exact (ha b hb hp).trans (ha c hc hq).symm

end Psc.C4FamilyNonconjugacyRoot
