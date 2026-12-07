import C4BufferedOrientation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace Psc.C4AntiPhase
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalTopology
open Psc.C4RankTwoAnchor Psc.C4StableUniqueness Psc.CoincidenceRank
open Psc.C4PhaseGeometry Psc.C4BufferedOrientation

/-- Two continuous odd real observables with no common zero give a
continuous half-turn phase. The normalization has no singularity. -/
theorem phase_of_odd_pair {X : Type*} [TopologicalSpace X] (ι : X → X)
    (f g : C(X,ℝ)) (hf : ∀ x, f (ι x) = -f x)
    (hg : ∀ x, g (ι x) = -g x)
    (hn : ∀ x, f x ≠ 0 ∨ g x ≠ 0) :
    ∃ z : C(X,AddCircle (1:ℝ)), ∀ x, z (ι x) = z x + ((1/2:ℝ):AddCircle (1:ℝ)) := by
  let w : X → ℂ := fun x => (f x : ℂ)+(g x : ℂ)*Complex.I
  have hw : Continuous w := (Complex.continuous_ofReal.comp f.continuous).add
    ((Complex.continuous_ofReal.comp g.continuous).mul continuous_const)
  have hne (x : X) : w x ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    simp [w,Complex.add_re,Complex.mul_re,Complex.mul_im] at hr hi
    exact (hn x).elim (fun h => h hr) (fun h => h hi)
  have hodd (x : X) : w (ι x) = -w x := by
    dsimp [w]
    rw [hf,hg]
    push_cast
    ring
  let u : X → Circle := fun x => ⟨w x/(‖w x‖:ℂ),by
    change w x/(‖w x‖:ℂ) ∈ Metric.sphere (0:ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hne x))]⟩
  have hu : Continuous u := (hw.div
    (Complex.continuous_ofReal.comp hw.norm) (fun x => by
      change (‖w x‖:ℂ) ≠ 0
      exact_mod_cast norm_ne_zero_iff.mpr (hne x))).subtype_mk _
  have huodd (x : X) : u (ι x) = -u x := by
    apply Circle.ext
    change w (ι x)/(‖w (ι x)‖:ℂ) = -(w x/(‖w x‖:ℂ))
    rw [hodd,norm_neg,neg_div]
  let E := AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero
  let z : C(X,AddCircle (1:ℝ)) := ⟨fun x => E.symm (u x),E.symm.continuous.comp hu⟩
  refine ⟨z,fun x => ?_⟩
  have hE (y : X) : AddCircle.toCircle (z y) = u y := by
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact E.apply_symm_apply (u y)
  have hhalf : AddCircle.toCircle ((1/2:ℝ):AddCircle (1:ℝ)) = -(1:Circle) := by
    apply Circle.ext
    rw [AddCircle.toCircle_apply_mk,Circle.coe_exp,Circle.coe_neg,Circle.coe_one]
    have he : 2*Real.pi/1*(1/2:ℝ) = Real.pi := by ring
    rw [he,Complex.exp_pi_mul_I]
  apply AddCircle.injective_toCircle one_ne_zero
  rw [AddCircle.toCircle_add,hE,hE,hhalf,huodd]
  simp

variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

/-- The anti-invariant phase is constructed on the literal ordinary
hull's stable partner. No quotient covering or H² vanishing premise is
required. Simultaneous vertices are allowed. -/
theorem exists_stable_antiphase (hβ : 1 < S.β)
    (h : UniquePartner (StableRel P hR)) :
    ∃ z : C(LocalHull S,AddCircle (1:ℝ)),
      ∀ T, z (partner h T) = z T + ((1/2:ℝ):AddCircle (1:ℝ)) := by
  obtain ⟨ε,hε,hsamples⟩ := buffered_samples P hR hβ h
  obtain ⟨f,hodd,hnz⟩ := exists_odd_observable P hR hβ h hε
  let g : C(LocalHull S,ℝ) := ⟨fun T => f (PeriodicPartnerLocalTopology.translate S (3*ε) T),
    f.continuous.comp ((continuous_translate S).comp (continuous_const.prodMk continuous_id))⟩
  apply phase_of_odd_pair (partner h) f g hodd
  · intro T
    change f (PeriodicPartnerLocalTopology.translate S (3*ε) (partner h T)) =
      -f (PeriodicPartnerLocalTopology.translate S (3*ε) T)
    rw [(stable_partner_fields P hR hβ h).2.2.2.2 (3*ε) T,hodd]
  · intro T
    rcases hsamples T with ht | ht
    · exact Or.inl (hnz T ht.1 ht.2)
    · exact Or.inr (hnz _ ht.1 ht.2)

end Psc.C4AntiPhase
