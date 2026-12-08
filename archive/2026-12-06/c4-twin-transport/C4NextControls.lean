import C4HullRankWall
import C4TwinControls

namespace Psc.C4NextControls
open Set Psc.C4StackPathBinding Psc.C4EigenphaseSaturation

/-- Density by itself does not fill a missing interior point. -/
theorem dense_punctured_not_all :
    Dense (({0}:Set ℝ)ᶜ) ∧ (({0}:Set ℝ)ᶜ) ≠ univ := by
  refine ⟨dense_compl_singleton 0,?_⟩
  intro h
  have hz : (0:ℝ) ∈ ({0}:Set ℝ)ᶜ := h ▸ mem_univ 0
  simp at hz

/-- The cutoff must distinguish literal words, not just abelian counts
or degree-two observations. A false same-stack path certificate is refused. -/
theorem distinct_word_certificate_refused :
    ¬ Nonempty (IntervalCertificate [0,1,1,0] [1,0,0,1]) := by
  rintro ⟨c⟩
  exact (by decide : ([0,1,1,0]:List (Fin 3)) ≠ [1,0,0,1]) c.word_eq

/-- Multiplying the anti-phase by two erases the half-turn. Thus the
root-saturation step cannot be replaced by direct even multiplication. -/
theorem even_multiple_erases_half : (2:ℕ) • ((1/2:ℝ) : Circle) = 0 := by
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
  apply (AddCircle.coe_eq_zero_iff (p:=(1:ℝ))).mpr
  refine ⟨1,?_⟩
  norm_num

end Psc.C4NextControls
