import Pisot.Sec7_MainTheorem
import Pisot.AlignedEstimate

namespace Pisot

theorem alignedEstimate_of_transposed (H : TransposedEstimate) : AlignedEstimate := by
  intro d inst σ ρ hp h hl
  obtain ⟨C, ε, he, he1, hbound⟩ := H σ ρ hp h hl
  refine ⟨C, ε, he, he1, fun a b hab k => ?_⟩
  obtain ⟨heq, hle⟩ := hbound a b hab k
  exact heq.le.trans hle

theorem alignedEstimate_from_pinned : AlignedEstimate :=
  alignedEstimate_of_transposed transposedLetters

end Pisot

#print axioms Pisot.alignedEstimate_of_transposed
#print axioms Pisot.alignedEstimate_from_pinned
