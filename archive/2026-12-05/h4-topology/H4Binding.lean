/- Stage comparison interface for the actual hull Čech direct limit.
   H4FiniteStage constructs the finite-stage iso and reduces its naturality
   to the literal cochain sums under compressed inflation. -/
import H4InflatedCells

set_option autoImplicit false

namespace Psc.H4Cech
open Function Set Topology Module Cover Psc.BDInverseLimit

section StationaryMaps
variable {M N : Type*} [AddCommMonoid M] [Module ℚ M] [AddCommMonoid N] [Module ℚ N]
variable (A : M →ₗ[ℚ] M) (B : N →ₗ[ℚ] N) (f : M →ₗ[ℚ] N)
variable (hf : ∀ x, f (A x) = B (f x))

include hf in
theorem intertwine_pow (n : ℕ) (x : M) : f ((A^n) x) = (B^n) (f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,hf,ih]

noncomputable def stationMap : StationaryLim A →ₗ[ℚ] StationaryLim B :=
  Module.DirectLimit.lift ℚ ℕ (fun _ => M) (stationaryStep A)
    (fun n => (Module.DirectLimit.of ℚ ℕ (fun _ => N) (stationaryStep B) n).comp f)
    (by intro i j hij x
        change Module.DirectLimit.of ℚ ℕ (fun _ => N) (stationaryStep B) j
          (f ((A^(j-i)) x)) = _
        rw [intertwine_pow A B f hf]
        exact Module.DirectLimit.of_f (hij := hij))

@[simp] theorem stationMap_of (n : ℕ) (x : M) :
    stationMap A B f hf (Module.DirectLimit.of ℚ ℕ (fun _ => M) (stationaryStep A) n x) =
      Module.DirectLimit.of ℚ ℕ (fun _ => N) (stationaryStep B) n (f x) :=
  Module.DirectLimit.lift_of _ _ _

theorem stationMap_intertwine (z : StationaryLim A) :
    stationMap A B f hf (stationMap A A A (fun _ => rfl) z) =
      stationMap B B B (fun _ => rfl) (stationMap A B f hf z) := by
  obtain ⟨n,x,rfl⟩ := Module.DirectLimit.exists_of z
  simp only [stationMap_of,hf]

theorem equiv_symm_intertwine (i : M ≃ₗ[ℚ] N) (h : ∀ x, i (A x) = B (i x)) (y : N) :
    i.symm (B y) = A (i.symm y) := by
  apply i.injective
  rw [i.apply_symm_apply,h,i.apply_symm_apply]

noncomputable def stationaryEquiv (i : M ≃ₗ[ℚ] N) (h : ∀ x, i (A x) = B (i x)) :
    StationaryLim A ≃ₗ[ℚ] StationaryLim B where
  toLinearMap := stationMap A B i.toLinearMap h
  invFun := stationMap B A i.symm.toLinearMap (equiv_symm_intertwine A B i h)
  left_inv z := by
    obtain ⟨n,x,rfl⟩ := Module.DirectLimit.exists_of z
    simp [stationMap_of]
  right_inv z := by
    obtain ⟨n,x,rfl⟩ := Module.DirectLimit.exists_of z
    simp [stationMap_of]

end StationaryMaps

section Shift
variable {X K : Type*} [TopologicalSpace X] [TopologicalSpace K] [CompactSpace X] [T2Space K]
variable (F : K → K) (e : X ≃ₜ X) (p : X → K)
variable (h : ∀ x, F (p x) = p (e x)) (hp : Continuous p) (hF : Continuous F)

include h in
theorem stage_equivariant (n : ℕ) (x : X) : stage e p n (e x) = F (stage e p n x) := by
  cases n with
  | zero => exact (h x).symm
  | succ n =>
    change p ((e.symm : X → X)^[n+1] (e x)) = F (stage e p (n+1) x)
    rw [iterate_succ_apply,e.symm_apply_apply,stage_succ F e p h]
    rfl

theorem stationaryToHull_equivariant (z : StationaryLim (BondPull F hF)) :
    stationaryToHull F e p h hp hF (stationMap (BondPull F hF) (BondPull F hF)
      (BondPull F hF) (fun _ => rfl) z) =
      pullCech e e.continuous (stationaryToHull F e p h hp hF z) := by
  obtain ⟨n,x,rfl⟩ := Module.DirectLimit.exists_of z
  rw [stationMap_of]
  change stationaryToHull F e p h hp hF (includeStage F hF n (BondPull F hF x)) =
    pullCech e e.continuous (stationaryToHull F e p h hp hF (includeStage F hF n x))
  rw [stationaryToHull_include,stationaryToHull_include]
  change stagePull e p hp n (BondPull F hF x) = pullCech e e.continuous (stagePull e p hp n x)
  unfold stagePull BondPull
  change ((pullCech (stage e p n) (stage_continuous e p hp n)).comp (pullCech F hF)) x =
    ((pullCech e e.continuous).comp (pullCech (stage e p n) (stage_continuous e p hp n))) x
  rw [pullCech_comp,pullCech_comp]
  have he : F ∘ stage e p n = stage e p n ∘ e :=
    funext fun x => (stage_equivariant F e p h n x).symm
  rw [pullCech_congr _ _ he]

end Shift
end Psc.H4Cech

namespace Psc.H4Binding
open Function Module Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerFixedPointHull
open Psc.PeriodicPartnerFixedPointParity Psc.GraphCohomology Psc.BDCohomology
open Psc.H4CollarHull Psc.H4Cech Psc.H4Cech.Cover

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable (S : LengthSubst α) {ε : ℝ} (hε : 0 < ε) (hβ : 1 < S.β)
variable (hR : Bijective (inflateH (S := S)))

local instance compactHull (S : LengthSubst α) : CompactSpace (LocalHull S) :=
  Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace

noncomputable abbrev collarPull := pullCech (bond S hε.le hβ.le) (bond_continuous S hε.le hβ.le)

/-- Fully constructed rational Čech cohomology of the ordinary hull as the
direct limit of the geometric approximants' Čech cohomology. -/
noncomputable def hullCechLimit : StationaryLim (collarPull S hε hβ) ≃ₗ[ℚ] CechH1 (LocalHull S) :=
  cechContinuity (bond S hε.le hβ.le) (inflateHomeomorph S hR) (project S ε)
    (bond_project S hε.le hβ.le) (project_continuous S ε) (project_surjective S ε)
    (bond_continuous S hε.le hβ.le) (hull_stages_separate S hε hβ hR)

/-- Only the *finite graph* comparison and its naturality remain at this
interface. In particular no premise mentions the hull's cohomology or a
dimension bound, and no `H4` axiom is introduced. -/
structure FiniteStageComparison where
  iso : Psc.GraphCohomology.H1 (bdSrc (ofSubst S)) (bdTgt (ofSubst S)) ≃ₗ[ℚ] CechH1 (Collar S ε)
  commute : ∀ x, iso (bdH1Map (ofSubst S) x) = collarPull S hε hβ (iso x)

/-- Exact H4 consumer once the finite-stage cellular comparison is supplied. -/
noncomputable def h4OfStageComparison (C : FiniteStageComparison S hε hβ) :
    BDH1 (ofSubst S) ≃ₗ[ℚ] CechH1 (LocalHull S) :=
  (stationaryEquiv (bdH1Map (ofSubst S)) (collarPull S hε hβ) C.iso C.commute).trans
    (hullCechLimit S hε hβ hR)

/-- The conditional binding transports the actual inflation pullback, not
just the dimension of the two vector spaces. -/
theorem h4OfStageComparison_equivariant (C : FiniteStageComparison S hε hβ)
    (z : BDH1 (ofSubst S)) :
    h4OfStageComparison S hε hβ hR C
      (stationMap (bdH1Map (ofSubst S)) (bdH1Map (ofSubst S))
        (bdH1Map (ofSubst S)) (fun _ => rfl) z) =
    pullCech (PeriodicPartnerLocalTopology.inflate S) (continuous_inflate S)
      (h4OfStageComparison S hε hβ hR C z) := by
  let A := bdH1Map (ofSubst S)
  let B := collarPull S hε hβ
  let F := bond S hε.le hβ.le
  let e := inflateHomeomorph S hR
  let comp := stationaryToHull F e (project S ε) (bond_project S hε.le hβ.le)
    (project_continuous S ε) (bond_continuous S hε.le hβ.le)
  change comp (stationMap A B C.iso.toLinearMap C.commute
    (stationMap A A A (fun _ => rfl) z)) =
    pullCech e e.continuous (comp (stationMap A B C.iso.toLinearMap C.commute z))
  exact (congrArg comp (stationMap_intertwine A B C.iso.toLinearMap C.commute z)).trans
    (stationaryToHull_equivariant F e (project S ε) (bond_project S hε.le hβ.le)
      (project_continuous S ε) (bond_continuous S hε.le hβ.le) _)

section Fin3
variable (S₃ : LengthSubst (Fin 3)) {ε₃ : ℝ} (hε₃ : 0 < ε₃) (hβ₃ : 1 < S₃.β)
variable (hR₃ : Bijective (inflateH (S := S₃)))

include hR₃ in
theorem cycle_iff_actual_cech (C : FiniteStageComparison S₃ hε₃ hβ₃)
    (hfull : ∃ k c, ∀ a, a ∈ S₃.iterWord k c)
    (hM : Injective (incT (ofSubst S₃)))
    (hER : Connected (erSrc S₃.lastLetter S₃.firstLetter (legalSeams S₃))
      (erTgt S₃.lastLetter S₃.firstLetter (legalSeams S₃))) :
    (periodicLetters S₃.lastLetter).card + (periodicLetters S₃.firstLetter).card ≤
      (eventualEdges S₃.lastLetter S₃.firstLetter (legalSeams S₃)).card ↔
      4 ≤ finrank ℚ (CechH1 (LocalHull S₃)) := by
  rw [← (h4OfStageComparison S₃ hε₃ hβ₃ hR₃ C).finrank_eq]
  exact ofSubst_cycle_iff' S₃ hfull hM hER

end Fin3
end Psc.H4Binding
