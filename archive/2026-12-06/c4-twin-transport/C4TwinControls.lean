import C4LiftObstruction

namespace Psc.C4TwinControls
open Function Psc.CoincidenceRank

/-- Triangle exclusion alone does not give unique partners: the centre of
a three-vertex path has two neighbours. -/
def pathRel (a b : Fin 3) : Prop :=
  (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)

theorem path_no_triangle (a b c : Fin 3) (hab : pathRel a b)
    (hac : pathRel a c) : ¬ pathRel b c := by
  unfold pathRel at *
  aesop

theorem path_not_unique : ¬ UniquePartner pathRel := by
  intro h
  have he := (h 0).unique (y₁ := 1) (y₂ := 2)
    (by unfold pathRel; decide : pathRel 0 1) (by unfold pathRel; decide : pathRel 0 2)
  exact (by decide : (1 : Fin 3) ≠ 2) he

/-- Dropping connectedness allows the half-integral difference. This
discrete two-point model has an involution and continuous real function. -/
def flip (b : Bool) : Bool := !b
noncomputable def phase (b : Bool) : ℝ := if b then 1/2 else 0

theorem disconnected_half_lift :
    Involutive flip ∧ (∀ b, ∃ n : ℤ, phase (flip b) - phase b = (n : ℝ) + 1/2) := by
  constructor
  · intro b
    cases b <;> rfl
  · intro b
    cases b
    · exact ⟨0, by norm_num [phase,flip]⟩
    · exact ⟨-1, by norm_num [phase,flip]⟩

end Psc.C4TwinControls
