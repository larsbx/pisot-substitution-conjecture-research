import C4StrictCarrier
import PscVerif.PeriodicPartnerHullTheoremR

namespace Psc.C4TwinAssembly
open Function Set Matrix Polynomial
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerSelection Psc.PeriodicPartnerRealization
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerEvenTails
open Psc.CoincidenceRank Psc.C4RankTwoAnchor Psc.C4StableUniqueness
open Psc.C4ActualEigenphases Psc.C4CommonCutRecurrence Psc.C4StrictCarrier
open Psc.C4TwinAsymptotic Psc.StrictSystem
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

theorem vertex_disjoint_of_noStrict (hβ : 1 < S.β)
    (hi : Irreducible (incidenceQ S).charpoly) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)
    (h : UniquePartner (StableRel P hR))
    (hno : ∀ C, ¬ StrictSystem S.σ C) (T : LocalHull S)
    (ha : VertexAtOrigin EndsAt T.toHull) :
    ¬ VertexAtOrigin EndsAt (partner h T).toHull := by
  intro hb
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have hstart := start_after T.toHull.2.1 ha
  have hstart' := start_after (partner h T).toHull.2.1 hb
  change ∃ c, (c,0-S.ℓ a+S.ℓ a) ∈ T.toHull.1 at hstart
  change ∃ c, (c,0-S.ℓ b+S.ℓ b) ∈ (partner h T).toHull.1 at hstart'
  rw [sub_add_cancel] at hstart hstart'
  obtain ⟨C,hC⟩ := exists_strictSystem_of_shared_vertex P hR hβ hi hprim h
    ⟨T,hstart,hstart'⟩
  exact hno C hC

/-- The actual hull Twin interface, with the two remaining mathematical
inputs (stable uniqueness and strict-system exclusion) explicit. -/
noncomputable def twinOfUniqueNoStrict (hβ : 1 < S.β)
    (hi : Irreducible (incidenceQ S).charpoly) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)
    (h : UniquePartner (StableRel P hR))
    (hno : ∀ C, ¬ StrictSystem S.σ C) : Twin S where
  ι T := (partner h ⟨T⟩).toHull
  involutive T := congrArg LocalHull.toHull ((stable_partner_fields P hR hβ h).2.1 ⟨T⟩)
  free T he := (stable_partner_fields P hR hβ h).2.2.1 ⟨T⟩ (by
    cases hh : partner h (⟨T⟩ : LocalHull S) with
    | mk U =>
      rw [hh] at he
      change U = T at he
      exact congrArg LocalHull.mk he)
  commute T := congrArg LocalHull.toHull ((stable_partner_fields P hR hβ h).2.2.2.1 ⟨T⟩)
  right_asym := fun {T U} ha => partner_right_asymptotic P hR hβ h (A:=⟨T⟩) (B:=⟨U⟩) ha
  left_asym := fun {T U} ha => partner_left_asymptotic P hR hβ h (A:=⟨T⟩) (B:=⟨U⟩) ha
  vertex_disjoint T := vertex_disjoint_of_noStrict P hR hβ hi hprim h hno ⟨T⟩

end Psc.C4TwinAssembly
