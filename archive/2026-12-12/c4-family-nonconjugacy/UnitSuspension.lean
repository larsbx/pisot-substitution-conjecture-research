/- Unit suspensions as actual topological quotients of a closed strip.
   The kernel of the endpoint normalization identifies precisely (x,1)
   with (F x,0). No topology is put on a discontinuous half-open section. -/
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

namespace Psc.UnitSuspension

open Function Set Topology

universe u v

abbrev Height := ↥(Icc (0 : ℝ) 1)
def zeroHeight : Height := ⟨0, by simp⟩
def oneHeight : Height := ⟨1, by simp⟩

abbrev Band (X : Type u) := X × Height

variable {X : Type u} {Y : Type v}
variable [TopologicalSpace X] [TopologicalSpace Y]

/-- Normalized half-open representative; the two endpoint copies of each
    seam represent the same quotient point. -/
noncomputable def normalize (F : X ≃ₜ X) (p : Band X) : Band X :=
  if p.2.val = 1 then (F p.1, zeroHeight) else p

noncomputable def boundarySetoid (F : X ≃ₜ X) : Setoid (Band X) :=
  Setoid.ker (normalize F)

abbrev Suspension (F : X ≃ₜ X) := Quotient (boundarySetoid F)

noncomputable def mk (F : X ≃ₜ X) (p : Band X) : Suspension F := Quotient.mk (boundarySetoid F) p

theorem normalized_lt_one (F : X ≃ₜ X) (p : Band X) :
    (normalize F p).2.val < 1 := by
  by_cases h : p.2.val = 1
  · simp [normalize, h, zeroHeight]
  · simp only [normalize, h, ↓reduceIte]
    exact lt_of_le_of_ne p.2.2.2 h

/-- Exact boundary gluing, not identification of different interior times. -/
theorem glued_endpoints (F : X ≃ₜ X) (x : X) :
    mk F (x, oneHeight) = mk F (F x, zeroHeight) := by
  apply Quotient.sound
  change normalize F (x, oneHeight) = normalize F (F x, zeroHeight)
  simp [normalize, oneHeight, zeroHeight]

def bandMap (h : X ≃ₜ Y) (p : Band X) : Band Y := (h p.1, p.2)

variable {F : X ≃ₜ X} {G : Y ≃ₜ Y}

theorem bandMap_normalize (h : X ≃ₜ Y) (hc : ∀ x, h (F x) = G (h x))
    (p : Band X) :
    normalize G (bandMap h p) = bandMap h (normalize F p) := by
  by_cases ht : p.2.val = 1 <;> simp [normalize, bandMap, ht, hc]

/-- A conjugacy of base homeomorphisms induces a continuous quotient map. -/
noncomputable def suspensionMap (h : X ≃ₜ Y) (hc : ∀ x, h (F x) = G (h x)) :
    Suspension F → Suspension G :=
  Quotient.map (bandMap h) (by
    intro p q he
    change normalize F p = normalize F q at he
    change normalize G (bandMap h p) = normalize G (bandMap h q)
    rw [bandMap_normalize h hc, bandMap_normalize h hc, he])

theorem continuous_suspensionMap (h : X ≃ₜ Y) (hc : ∀ x, h (F x) = G (h x)) :
    Continuous (suspensionMap h hc) := by
  apply (isQuotientMap_quotient_mk' (s := boundarySetoid F)).continuous_iff.mpr
  change Continuous (fun p : Band X =>
    mk G (bandMap h p))
  exact (continuous_quotient_mk' (s := boundarySetoid G)).comp ((h.continuous.comp continuous_fst).prodMk continuous_snd)

/-- A conjugacy lifts to a homeomorphism of unit suspensions, even when
    the underlying alphabets or base spaces are different. -/
noncomputable def suspensionHomeomorph (h : X ≃ₜ Y) (hc : ∀ x, h (F x) = G (h x)) :
    Suspension F ≃ₜ Suspension G := by
  have hi : ∀ y, h.symm (G y) = F (h.symm y) := by
    intro y
    apply h.injective
    rw [h.apply_symm_apply, hc, h.apply_symm_apply]
  refine {
    toEquiv := {
      toFun := suspensionMap h hc
      invFun := suspensionMap h.symm hi
      left_inv := ?_
      right_inv := ?_ }
    continuous_toFun := continuous_suspensionMap h hc
    continuous_invFun := continuous_suspensionMap h.symm hi }
  · intro q
    refine Quotient.inductionOn q ?_
    intro p
    change mk F (h.symm (h p.1), p.2) = mk F p
    rw [h.symm_apply_apply]
  · intro q
    refine Quotient.inductionOn q ?_
    intro p
    change mk G (h (h.symm p.1), p.2) = mk G p
    rw [h.apply_symm_apply]

end Psc.UnitSuspension
