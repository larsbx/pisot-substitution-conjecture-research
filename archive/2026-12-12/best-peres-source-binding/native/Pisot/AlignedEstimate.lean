import Pisot.Words
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace Pisot

/-- The inequality projection of the pinned source's TransposedEstimate.
Constants are fixed before distinct letters and inflation depth. -/
def AlignedEstimate : Prop := ∀ {d : ℕ} [NeZero d] (σ : Subst d) (ρ : ℝ),
    IrredPisot σ ρ → ∀ h : Fin d → ℝ, Lengths σ ρ h →
    ∃ C ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ a b : Fin d, a ≠ b → ∀ k : ℕ,
      2 * aligned σ h a b k ≤ C * ρ ^ ((1-ε)*(k:ℝ))

end Pisot
