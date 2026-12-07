import C4TensorSpectrum
set_option autoImplicit false
namespace Psc.C4SpectrumControls
open Psc.C4SpectrumCore Psc.C4TensorSpectrum Polynomial

/-- A vertex with a transient predecessor supplies a genuine zero channel.
The periodic factor by itself cannot annihilate its pullback. -/
theorem transient_not_fixed :
    aeval (pullFunction (fun _ : Bool => false)) (X-1 : ℚ[X]) ≠ 0 := by
  intro h
  rw [map_sub,aeval_X,map_one] at h
  have he := LinearMap.congr_fun h (fun b : Bool=>if b then (1:ℚ) else 0)
  have hv := congrFun he true
  change (0:ℚ)-1=0 at hv
  norm_num at hv

/-- A nontrivial vertex cycle need not have only the eigenvalue 1. -/
theorem flip_not_fixed :
    aeval (pullFunction (! · : Bool → Bool)) (X-1 : ℚ[X]) ≠ 0 := by
  intro h
  rw [map_sub,aeval_X,map_one] at h
  have he := LinearMap.congr_fun h (fun b : Bool=>if b then (1:ℚ) else 0)
  have hv := congrFun he true
  change (0:ℚ)-1=0 at hv
  norm_num at hv

/-- For determinant +1, the raw degree-one eigenvalue already occurs
in degree four. This is a word in the *full* tensor index. -/
theorem plus_one_resonance {K : Type*} [CommRing K] (x : Fin 3→K)
    (h : x 0*x 1*x 2=1) (i : Fin 3) :
    weight x 4 (i,(0,(1,(2,()))))=x i := by
  change x i*(x 0*(x 1*(x 2*1)))=x i
  rw [mul_one,← mul_assoc (x 0),h,mul_one]

/-- For determinant -1, two determinant triples restore the same
degree-one eigenvalue in degree seven. -/
theorem minus_one_resonance {K : Type*} [CommRing K] (x : Fin 3→K)
    (h : x 0*x 1*x 2=(-1)) (i : Fin 3) :
    weight x 7 (i,(0,(1,(2,(0,(1,(2,())))))))=x i := by
  change x i*(x 0*(x 1*(x 2*(x 0*(x 1*(x 2*1))))))=x i
  rw [mul_one]
  calc
    _ = x i*((x 0*x 1*x 2)*(x 0*x 1*x 2)) := by simp [mul_assoc]
    _ = x i := by rw [h]; simp

end Psc.C4SpectrumControls
