/- Rational Čech H¹ is a homeomorphism invariant for the exact finite-cover
   module used in the archived H4 correspondence. -/
import H4CechDegreeOne

set_option autoImplicit false

namespace Psc.H4Cech

open Function Module Cover

universe u v w z

variable {X : Type u} {Y : Type v}
  [TopologicalSpace X] [TopologicalSpace Y]

/-- Čech pullback along an actual homeomorphism is an isomorphism. -/
noncomputable def homeomorphEquiv (e : X ≃ₜ Y) : CechH1 Y ≃ₗ[ℚ] CechH1 X where
  toLinearMap := pullCech (e : X → Y) e.continuous
  invFun := pullCech (e.symm : Y → X) e.symm.continuous
  left_inv x := by
    have he : (e : X → Y) ∘ (e.symm : Y → X) = id :=
      funext e.apply_symm_apply
    have hc : (pullCech (e.symm : Y → X) e.symm.continuous).comp
        (pullCech (e : X → Y) e.continuous) = LinearMap.id := by
      rw [pullCech_comp, pullCech_congr _ continuous_id he, pullCech_identity]
    exact LinearMap.congr_fun hc x
  right_inv x := by
    have he : (e.symm : Y → X) ∘ (e : X → Y) = id :=
      funext e.symm_apply_apply
    have hc : (pullCech (e : X → Y) e.continuous).comp
        (pullCech (e.symm : Y → X) e.symm.continuous) = LinearMap.id := by
      rw [pullCech_comp, pullCech_congr _ continuous_id he, pullCech_identity]
    exact LinearMap.congr_fun hc x

theorem finrank_eq_of_homeomorph (e : X ≃ₜ Y) :
    finrank ℚ (CechH1 X) = finrank ℚ (CechH1 Y) :=
  (homeomorphEquiv e).finrank_eq.symm

/-- A rank discrepancy excludes a homeomorphism of the underlying spaces;
    no assumption about flow, shift, or inflation intertwining is needed. -/
theorem no_homeomorph_of_finrank_ne
    (h : finrank ℚ (CechH1 X) ≠ finrank ℚ (CechH1 Y)) :
    ¬ Nonempty (X ≃ₜ Y) := by
  rintro ⟨e⟩
  exact h (finrank_eq_of_homeomorph e)

variable {A : Type w} {B : Type z}
  [AddCommMonoid A] [Module ℚ A] [AddCommMonoid B] [Module ℚ B]

/-- The model's rank obstruction transports only through actual module
    isomorphisms with the finite-cover Čech H¹ of the intended spaces. -/
theorem no_homeomorph_of_model_finrank_ne
    (a : A ≃ₗ[ℚ] CechH1 X) (b : B ≃ₗ[ℚ] CechH1 Y)
    (h : finrank ℚ A ≠ finrank ℚ B) :
    ¬ Nonempty (X ≃ₜ Y) := by
  rintro ⟨e⟩
  exact h ((a.trans (homeomorphEquiv e).symm).trans b.symm).finrank_eq

end Psc.H4Cech
