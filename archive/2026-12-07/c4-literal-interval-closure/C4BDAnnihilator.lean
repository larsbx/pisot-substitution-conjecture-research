/- The actual BD stage annihilator, before passing to the stack. -/
import C4SpectralAlgebra
import PscVerif.BargeDiamondRelative

set_option autoImplicit false
namespace Psc.C4BDAnnihilator
open Function Polynomial Module Psc.BDCohomology Psc.GraphCohomology Psc.C4SpectrumCore

section BD

variable {α : Type*} [Fintype α] [DecidableEq α] (D : Data α)

/-- The tile-extension kernel is exact before taking cohomology. -/
theorem tile_flap_exact : LinearMap.range (tileExt D) = LinearMap.ker (flapRes D) := by
  ext c
  constructor
  · rintro ⟨v,rfl⟩
    rfl
  · intro hc
    refine ⟨fun a => c (.inl a),?_⟩
    funext e
    rcases e with a|p
    · rfl
    · have hp := congrFun (LinearMap.mem_ker.mp hc) p
      exact hp.symm

/-- The full finite Barge–Diamond cochain operator is annihilated by
the literal incidence characteristic polynomial times a peripheral factor. -/
theorem bd_cochain_ann :
    ∃ m k : ℕ, 0<k ∧
      aeval (bdMap₁ D) ((incT D).charpoly * peripheral m k) = 0 := by
  obtain ⟨m,k,hk,hp⟩ := finite_function_ann (flapF D)
  refine ⟨m,k,hk,?_⟩
  apply ann_exact (A:=incT D) (B:=bdMap₁ D) (C:=pullFunction (flapF D))
    (tileExt D) (flapRes D)
  · intro x
    exact (LinearMap.congr_fun (bdMap₁_tileExt D) x).symm
  · intro x
    exact LinearMap.congr_fun (flapRes_bdMap₁ D) x
  · exact tile_flap_exact D
  · exact LinearMap.aeval_self_charpoly (incT D)
  · exact hp

/-- Passing to the actual graph cohomology quotient does not create roots. -/
theorem bd_stage_ann :
    ∃ m k : ℕ, 0<k ∧
      aeval (bdH1Map D) ((incT D).charpoly * peripheral m k) = 0 := by
  obtain ⟨m,k,hk,hp⟩ := bd_cochain_ann D
  refine ⟨m,k,hk,?_⟩
  apply ann_of_surj (LinearMap.range (coboundary (bdSrc D) (bdTgt D))).mkQ
  · intro x; rfl
  · exact Submodule.Quotient.mk_surjective _
  · exact hp

end BD
end Psc.C4BDAnnihilator
