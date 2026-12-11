/- Coordinate-level support; no carrier semisimplicity assumption. -/
import C4UnitTensor
import C4SwapOddCofactor

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Psc.C4UnitCoordinateSupport
open Function Matrix Polynomial Module
open Psc.C4TensorSpectrum Psc.C4UnitTensor Psc.C4SpectrumCore

noncomputable def toComplex (d : ℕ) : (TensorIndex d → ℚ) →ₗ[ℚ] (TensorIndex d → ℂ) where
  toFun v i := algebraMap ℚ ℂ (v i)
  map_add' u v := by funext i; exact map_add _ _ _
  map_smul' a v := by
    funext i
    change algebraMap ℚ ℂ (a * v i) = a • algebraMap ℚ ℂ (v i)
    rw [map_mul,Algebra.smul_def]

noncomputable def coords (V : Matrix (Fin 3) (Fin 3) ℂ) (d : ℕ) :
    (TensorIndex d→ℚ) →ₗ[ℚ] (TensorIndex d→ℂ) :=
  ((tensorPower V⁻¹ d).toLin'.restrictScalars ℚ).comp (toComplex d)

theorem coords_injective (V : Matrix (Fin 3) (Fin 3) ℂ) (hV : IsUnit V.det) (d : ℕ) :
    Injective (coords V d) := by
  intro u v h
  have h' := congrArg (fun x => tensorPower V d *ᵥ x) h
  change tensorPower V d *ᵥ (tensorPower V⁻¹ d *ᵥ toComplex d u) =
    tensorPower V d *ᵥ (tensorPower V⁻¹ d *ᵥ toComplex d v) at h'
  rw [mulVec_mulVec,mulVec_mulVec,← tensor_mul,Matrix.mul_nonsing_inv _ hV,tensor_one,
    one_mulVec,one_mulVec] at h'
  funext i
  exact (algebraMap ℚ ℂ).injective (congrFun h' i)

def diagOp {d : ℕ} (w : TensorIndex d → ℂ) : Module.End ℚ (TensorIndex d → ℂ) where
  toFun x i := w i * x i
  map_add' x y := by funext i; exact mul_add _ _ _
  map_smul' a x := by
    funext i
    change w i * (a • x i) = a • (w i*x i)
    simp only [Algebra.smul_def]
    ring

theorem coords_intertwine (M : Matrix (Fin 3) (Fin 3) ℚ)
    (x : Fin 3→ℂ) (V : Matrix (Fin 3) (Fin 3) ℂ) (hV : IsUnit V.det)
    (hdiag : M.map (algebraMap ℚ ℂ)=V*diagonal x*V⁻¹) (d : ℕ)
    (u : TensorIndex d→ℚ) :
    coords V d ((tensorPower M d).toLin' u) = diagOp (weight x d) (coords V d u) := by
  have he : V⁻¹ * M.map (algebraMap ℚ ℂ) = diagonal x * V⁻¹ := by
    rw [hdiag,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hV,one_mul]
  have ht := congrArg (fun A=>tensorPower A d) he
  simp only [tensor_mul,tensor_diagonal] at ht
  have hc : toComplex d ((tensorPower M d).toLin' u) =
      tensorPower (M.map (algebraMap ℚ ℂ)) d *ᵥ toComplex d u := by
    change (fun i => algebraMap ℚ ℂ ((tensorPower M d *ᵥ u) i)) = _
    rw [← tensor_map]
    funext i
    exact RingHom.map_mulVec (algebraMap ℚ ℂ) (tensorPower M d) u i
  change tensorPower V⁻¹ d *ᵥ toComplex d ((tensorPower M d).toLin' u) = _
  rw [hc,mulVec_mulVec,ht,← mulVec_mulVec]
  funext i
  change ((diagonal (weight x d)) *ᵥ (tensorPower V⁻¹ d *ᵥ toComplex d u)) i =
    weight x d i * (tensorPower V⁻¹ d *ᵥ toComplex d u) i
  rw [Matrix.mulVec_diagonal]

theorem diagOp_pow {d : ℕ} (w : TensorIndex d→ℂ) (n : ℕ) (z : TensorIndex d→ℂ)
    (i : TensorIndex d) : (((diagOp w)^n) z) i = w i^n*z i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    change w i * ((((diagOp w)^n) z) i) = _
    rw [ih,pow_succ']
    ring

theorem diagOp_eval {d : ℕ} (w : TensorIndex d→ℂ) (p : ℚ[X]) (z : TensorIndex d→ℂ)
    (i : TensorIndex d) :
    (aeval (diagOp w) p z) i = aeval (w i) p * z i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,LinearMap.add_apply,Pi.add_apply,hp,hq,add_mul]
  | monomial n a =>
    rw [aeval_monomial,aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
      LinearMap.smul_apply,Pi.smul_apply,diagOp_pow]
    change (algebraMap ℚ ℂ a) * (w i^n*z i) = _
    ring

theorem coordinate_root (M : Matrix (Fin 3) (Fin 3) ℚ)
    (x : Fin 3→ℂ) (V : Matrix (Fin 3) (Fin 3) ℂ) (hV : IsUnit V.det)
    (hdiag : M.map (algebraMap ℚ ℂ)=V*diagonal x*V⁻¹) (d : ℕ)
    (p : ℚ[X]) (u : TensorIndex d→ℚ)
    (hann : aeval ((tensorPower M d).toLin') p u = 0) (i : TensorIndex d)
    (hne : coords V d u i ≠ 0) : aeval (weight x d i) p = 0 := by
  have h := eval_intertwine_apply (coords V d) (coords_intertwine M x V hV hdiag d) p u
  rw [hann,map_zero] at h
  have hi := congrFun h.symm i
  change (aeval (diagOp (weight x d)) p (coords V d u)) i=0 at hi
  rw [diagOp_eval] at hi
  exact (mul_eq_zero.mp hi).resolve_right hne

theorem intertwiner_coordinate_root {E : Type*} [AddCommGroup E] [Module ℚ E]
    [FiniteDimensional ℚ E] (B : Module.End ℚ E) (M : Matrix (Fin 3) (Fin 3) ℚ)
    (x : Fin 3→ℂ) (V : Matrix (Fin 3) (Fin 3) ℂ) (hV : IsUnit V.det)
    (hdiag : M.map (algebraMap ℚ ℂ)=V*diagonal x*V⁻¹) (d : ℕ)
    (Q : E→ₗ[ℚ](TensorIndex d→ℚ))
    (hQ : ∀ v,Q (B v)=(tensorPower M d).toLin' (Q v))
    (v : E) (i : TensorIndex d) (hne : coords V d (Q v) i ≠ 0) :
    aeval (weight x d i) B.charpoly=0 := by
  apply coordinate_root M x V hV hdiag d B.charpoly (Q v) _ i hne
  rw [← eval_intertwine_apply Q hQ,LinearMap.aeval_self_charpoly,LinearMap.zero_apply,map_zero]

theorem nonzero_coordinate {E : Type*} [AddCommGroup E] [Module ℚ E]
    (V : Matrix (Fin 3) (Fin 3) ℂ) (hV : IsUnit V.det)
    (d : ℕ) (Q : E→ₗ[ℚ](TensorIndex d→ℚ)) (hne : Q≠0) :
    ∃ v i,coords V d (Q v) i ≠ 0 := by
  by_contra! h
  apply hne
  apply LinearMap.ext
  intro v
  apply coords_injective V hV d
  rw [LinearMap.zero_apply,map_zero]
  funext i
  exact h v i

end Psc.C4UnitCoordinateSupport
