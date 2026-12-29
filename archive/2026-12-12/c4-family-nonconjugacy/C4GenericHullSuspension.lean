/- The normalized unit suspension of the actual tile-start return map is
   homeomorphic to the ordinary legal hull. The rescaling is fibrewise
   by the positive physical roof; both endpoint copies glue exactly. -/
import C4GenericSymbolicSection
import UnitSuspension

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Psc.GenericHullSuspension

open Function Set Topology
open Psc.PeriodicPartnerHull (LengthSubst)
open Psc.PeriodicPartnerLocalTopology (LocalHull ofExact translate)
open Psc.GenericSymbolicSection Psc.UnitSuspension

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  {S : LengthSubst α}

local notation "H" => nextHomeomorph (S := S)

/-- Positive-roof rescaling of the closed unit band into the actual hull. -/
noncomputable def scaled (p : Band (Transversal S)) : LocalHull S :=
  physical (p.1, p.2.val * roof p.1)

theorem continuous_scaled : Continuous (scaled (S := S)) :=
  continuous_physical.comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).mul
      (continuous_roof.comp continuous_fst)))

/-- Top of the physical tile is the origin of the next tile. -/
theorem scaled_normalize (p : Band (Transversal S)) :
    scaled (normalize H p) = scaled p := by
  by_cases h : p.2.val = 1
  · simp only [Psc.UnitSuspension.normalize, h, ↓reduceIte]
    change physical (H p.1, (0 : ℝ) * roof (H p.1)) =
      physical (p.1, p.2.val * roof p.1)
    rw [zero_mul, h, one_mul]
    change translate S 0 (ofExact S (next p.1).1) =
      translate S (roof p.1) (ofExact S p.1.1)
    rw [Psc.PeriodicPartnerLocalTopology.translate_zero]
    rfl
  · simp [Psc.UnitSuspension.normalize, h]

private theorem scaled_halfopen_injective (p q : Band (Transversal S))
    (hp : p.2.val < 1) (hq : q.2.val < 1) (he : scaled p = scaled q) : p = q := by
  have hP : (p.1, p.2.val * roof p.1) ∈ PhysicalStrip S :=
    ⟨mul_nonneg p.2.2.1 (roof_pos p.1).le,
      by simpa using mul_lt_mul_of_pos_right hp (roof_pos p.1)⟩
  have hQ : (q.1, q.2.val * roof q.1) ∈ PhysicalStrip S :=
    ⟨mul_nonneg q.2.2.1 (roof_pos q.1).le,
      by simpa using mul_lt_mul_of_pos_right hq (roof_pos q.1)⟩
  have h := physical_injOn hP hQ he
  have hb : p.1 = q.1 := congrArg (fun r : Transversal S × ℝ => r.1) h
  have ht : p.2.val * roof p.1 = q.2.val * roof q.1 := congrArg (fun r : Transversal S × ℝ => r.2) h
  rw [hb] at ht
  exact Prod.ext hb (Subtype.ext (mul_right_cancel₀ (roof_pos q.1).ne' ht))

theorem scaled_fibres (p q : Band (Transversal S)) :
    scaled p = scaled q ↔ normalize H p = normalize H q := by
  constructor
  · intro h
    apply scaled_halfopen_injective _ _ (normalized_lt_one H p) (normalized_lt_one H q)
    rwa [scaled_normalize, scaled_normalize]
  · intro h
    rw [← scaled_normalize p, ← scaled_normalize q, h]

theorem scaled_surjective : Surjective (scaled (S := S)) := by
  intro T
  obtain ⟨⟨B, s⟩, hs, hT⟩ := exists_physical T
  let u : Height := ⟨s / roof B, div_nonneg hs.1 (roof_pos B).le,
    (div_le_iff₀ (roof_pos B)).mpr (by simpa using hs.2.le)⟩
  refine ⟨(B, u), ?_⟩
  change physical (B, s / roof B * roof B) = T
  rwa [div_mul_cancel₀ _ (roof_pos B).ne']

/-- Well-defined continuous bijection from the actual glued suspension. -/
noncomputable def toLocalHull : Suspension H → LocalHull S :=
  Quotient.lift scaled (fun p q h => (scaled_fibres p q).mpr h)

theorem continuous_toLocalHull : Continuous (toLocalHull (S := S)) := by
  apply (isQuotientMap_quotient_mk' (s := boundarySetoid H)).continuous_iff.mpr
  exact continuous_scaled

theorem bijective_toLocalHull : Bijective (toLocalHull (S := S)) := by
  constructor
  · intro x y
    refine Quotient.inductionOn x ?_
    intro p
    refine Quotient.inductionOn y ?_
    intro q h
    apply Quotient.sound
    exact (scaled_fibres p q).mp h
  · intro T
    obtain ⟨p,hp⟩ := scaled_surjective T
    exact ⟨mk H p,hp⟩

/-- The unit roof and the positive physical tile roof have homeomorphic
    suspensions (not necessarily time-conjugate flows). -/
noncomputable def tileSuspensionHomeomorph : Suspension H ≃ₜ LocalHull S := by
  letI : CompactSpace Height := isCompact_iff_compactSpace.mp isCompact_Icc
  let e := Equiv.ofBijective (toLocalHull (S := S)) bijective_toLocalHull
  exact e.toHomeomorphOfContinuousClosed continuous_toLocalHull continuous_toLocalHull.isClosedMap

end Psc.GenericHullSuspension
