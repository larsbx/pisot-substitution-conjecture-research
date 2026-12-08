import C4LiftObstruction
import C4StackPathBinding
import Mathlib.Topology.Separation.Connected
import Mathlib.Analysis.Normed.Group.AddCircle

namespace Psc.C4EigenphaseSaturation
open Function Set Uniformity
open scoped Uniformity
abbrev Circle := AddCircle (1 : ℝ)

/-- A continuous path in a finite torsion subgroup of the circle is constant. -/
theorem torsion_path_constant (m : ℕ) (hm : 0 < m) (f : ℝ → Circle)
    (hf : Continuous f) (ht : ∀ t, m • f t = 0) (t : ℝ) :
    f t = f 0 := by
  have hfin : (range f).Finite := (AddCircle.finite_torsion (1:ℝ) hm).subset
    (by rintro _ ⟨s,rfl⟩; exact ht s)
  have hc := isPreconnected_range hf
  by_contra hn
  exact (hc.infinite_of_nontrivial ⟨f t,mem_range_self t,f 0,mem_range_self 0,hn⟩) hfin

variable {X : Type*} [TopologicalSpace X]

/-- The eigenphase convention follows the actual translation action. -/
def Eigenphase (act : ℝ → X → X) (e : X → Circle) (η : ℝ) : Prop :=
  ∀ t x, e (act t x) = e x + ((η*t : ℝ) : Circle)

theorem coe_nsmul_div (m : ℕ) (hm : 0 < m) (x : ℝ) :
    m • ((x/(m:ℝ) : ℝ) : Circle) = (x : Circle) := by
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (by exact_mod_cast hm.ne' : (m:ℝ) ≠ 0)]

/-- The saturation step: if a positive integer multiple of a circle class
has an eigenphase representative up to a real lift, its root itself has
an eigenphase representative. This uses connected time, not a choice of
a discontinuous circle root. -/
theorem eigenphase_of_multiple (act : ℝ → X → X)
    (hzero : ∀ x, act 0 x = x) (hact : ∀ x, Continuous (fun t => act t x))
    (z e : X → Circle) (hz : Continuous z)
    (η : ℝ) (heig : Eigenphase act e η)
    (m : ℕ) (hm : 0 < m) (φ : X → ℝ) (hφ : Continuous φ)
    (hfac : ∀ x, m • z x = e x + (φ x : Circle)) :
    ∃ f : X → Circle, Continuous f ∧ Eigenphase act f (η/(m:ℝ)) ∧
      ∀ x, z x = f x + ((φ x/(m:ℝ) : ℝ) : Circle) := by
  let f : X → Circle := fun x => z x - ((φ x/(m:ℝ) : ℝ) : Circle)
  have hf : Continuous f := hz.sub ((AddCircle.continuous_mk' (1:ℝ)).comp
    (hφ.div_const _))
  have hmul (x : X) : m • f x = e x := by
    dsimp [f]
    rw [nsmul_sub,coe_nsmul_div m hm,hfac]
    abel
  refine ⟨f,hf,?_,fun x => by dsimp [f]; abel⟩
  intro t x
  let d : ℝ → Circle := fun s => f (act s x) - f x -
    ((η/(m:ℝ)*s : ℝ) : Circle)
  have hd : Continuous d := ((hf.comp (hact x)).sub continuous_const).sub
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_id))
  have ht (s : ℝ) : m • d s = 0 := by
    dsimp [d]
    rw [nsmul_sub,nsmul_sub,hmul,hmul,heig]
    have harg : η/(m:ℝ)*s = (η*s)/(m:ℝ) := by ring
    rw [harg,coe_nsmul_div m hm]
    abel
  have h := torsion_path_constant m hm d hd ht t
  have h0 : d 0 = 0 := by simp [d,hzero]
  rw [h0] at h
  dsimp [d] at h
  exact sub_eq_zero.mp (by calc
    f (act t x) - (f x + ((η/(m:ℝ)*t : ℝ) : Circle)) = d t := by dsimp [d]; abel
    _ = 0 := h)

/-- It suffices that every circle class has a positive multiple in the
eigenphase image. The stronger integral saturation statement is derived. -/
theorem no_anti_phase_of_multiple [PreconnectedSpace X] [Nonempty X]
    (act : ℝ → X → X) (hzero : ∀ x, act 0 x = x)
    (hact : ∀ x, Continuous (fun t => act t x))
    (ι : X → X) (hi : Involutive ι) (hc : Continuous ι)
    (hfixed : ∀ f : X → Circle, Continuous f → ∀ η, Eigenphase act f η →
      ∀ x, f (ι x) = f x)
    (z e : X → Circle) (hz : Continuous z)
    (hanti : ∀ x, z (ι x) = z x + ((1/2:ℝ) : Circle))
    (η : ℝ) (heig : Eigenphase act e η)
    (m : ℕ) (hm : 0 < m) (φ : X → ℝ) (hφ : Continuous φ)
    (hfac : ∀ x, m • z x = e x + (φ x : Circle)) : False := by
  obtain ⟨f,hf,he,hfactors⟩ := eigenphase_of_multiple act hzero hact z e hz η heig m hm φ hφ hfac
  exact Psc.C4LiftObstruction.no_circle_factorization ι hi hc f
    (hfixed f hf _ he) z id (fun x => φ x/(m:ℝ)) (hφ.div_const _) hanti hfactors

/-- Continuous eigenphases cannot distinguish regionally proximal pairs.
This proves the factor-constancy step once regional proximality of the
concrete realization fibre has been identified. -/
theorem eigenphase_eq_of_regionallyProximal {Y : Type*} [UniformSpace Y]
    (act : ℝ → Y → Y) (f : Y → Circle) (hf : UniformContinuous f)
    (η : ℝ) (heig : Eigenphase act f η) {x y : Y}
    (hrp : Psc.CoincidenceRank.RegionallyProximal act x y) : f x = f y := by
  by_contra hn
  have hpos : 0 < dist (f x) (f y) := dist_pos.mpr hn
  let ε := dist (f x) (f y) / 3
  have hε : 0 < ε := by positivity
  have he : {p : Circle × Circle | dist p.1 p.2 < ε} ∈ 𝓤 Circle :=
    Metric.dist_mem_uniformity hε
  obtain ⟨x',y',t,hx,hy,ht⟩ := hrp _ (hf he)
  change dist (f x) (f x') < ε at hx
  change dist (f y) (f y') < ε at hy
  change dist (f (act t x')) (f (act t y')) < ε at ht
  rw [heig,heig,dist_add_right] at ht
  have htri := dist_triangle (f x) (f x') (f y)
  have htri' := dist_triangle (f x') (f y') (f y)
  rw [dist_comm (f y') (f y)] at htri'
  dsimp [ε] at hx hy ht
  linarith

end Psc.C4EigenphaseSaturation
