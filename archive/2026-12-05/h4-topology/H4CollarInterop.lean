/- Bind #694's literal-patch quotient and ramp calculus to the actual H4
   carrier and compression, retaining the same geometric bonding map. -/
import H4FiniteStage
import CollarProjectionDraft
import CellularPathDraft

set_option autoImplicit false

namespace Psc.H4CollarInterop
open Function Set Psc.PeriodicPartnerHull Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerHull.LengthSubst

variable {α : Type*} (S : LengthSubst α) (ε : ℝ)

/-- Equality of the literal open patch and open-collar agreement produce
the same quotient topology, with the identity on ordinary hull representatives. -/
def sameCollar : CollarProjectionDraft.K S ε ≃ₜ H4CollarHull.Collar S ε where
  toFun := Quotient.lift (H4CollarHull.project S ε) fun T U h =>
    H4CollarHull.project_eq_iff.mpr ((CollarProjectionDraft.collar_eq_iff S ε T.toHull U.toHull).mp h)
  invFun := Quotient.lift (CollarProjectionDraft.project S ε) fun T U h =>
    (CollarProjectionDraft.project_fiber S ε T U).mpr h
  left_inv q := by
    obtain ⟨T,rfl⟩ := CollarProjectionDraft.project_surjective S ε q
    rfl
  right_inv q := by
    obtain ⟨T,rfl⟩ := H4CollarHull.project_surjective S ε q
    rfl
  continuous_toFun := (H4CollarHull.project_continuous S ε).quotient_lift _
  continuous_invFun := (CollarProjectionDraft.project_continuous S ε).quotient_lift _

@[simp] theorem sameCollar_project (T : LocalHull S) :
    sameCollar S ε (CollarProjectionDraft.project S ε T) = H4CollarHull.project S ε T := rfl

theorem sameCollar_bond [Fintype α] [DecidableEq α] [Nonempty α]
    (hε : 0≤ε) (hβ : 1≤S.β) (q : CollarProjectionDraft.K S ε) :
    sameCollar S ε (CollarProjectionDraft.bond S ε hε hβ q) =
      H4CollarHull.bond S hε hβ (sameCollar S ε q) := by
  obtain ⟨T,rfl⟩ := CollarProjectionDraft.project_surjective S ε q
  rw [CollarProjectionDraft.bond_project,sameCollar_project,sameCollar_project,H4CollarHull.bond_project]

/-- The #694 child-core ramp is literally the normalized H4 compression. -/
theorem tileRamp_eq_compressed (δ : ℝ) (a : α) (t : ℝ) :
    CellularPathDraft.tileRamp δ (S.ℓ a) 0 t = H4CellularGeometry.compressedR S δ a t := by
  unfold CellularPathDraft.tileRamp CellularPathDraft.ramp H4CellularGeometry.compressedR H4CellularGeometry.clamp
  have hd : (0:ℝ)+S.ℓ a-δ-(0+δ)=S.ℓ a-2*δ := by ring
  rw [hd,zero_add]

/-- On the actual closed flap parameter interval the ramp is the original
normalized coordinate, including its two collar endpoints. -/
theorem flapRamp_eq_seam (hε : 0<ε) (r : H4CellularGeometry.I) :
    CellularPathDraft.flapRamp ε 0 (H4GraphRealization.seamParam ε (r:ℝ)) = (r:ℝ) := by
  unfold CellularPathDraft.flapRamp CellularPathDraft.ramp H4GraphRealization.seamParam
  have hne : 2*ε ≠ 0 := by positivity
  have he : (-ε+2*ε*(r:ℝ)-(0-ε))/(0+ε-(0-ε)) = (r:ℝ) := by
    have hd : 0+ε-(0-ε)=2*ε := by ring
    rw [hd]
    apply (div_eq_iff hne).mpr
    ring
  rw [he,min_eq_right r.2.2,max_eq_right r.2.1]

end Psc.H4CollarInterop
