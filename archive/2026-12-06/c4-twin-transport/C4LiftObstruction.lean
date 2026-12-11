import C4StableUniqueness
import Mathlib.Topology.Order.IntermediateValue

namespace Psc.C4LiftObstruction
open Function Set

/-- A continuous real lift cannot have half-integral difference along an
involution on a nonempty preconnected space. The continuous circle-class
factorization giving such a lift is a separate obligation. -/
theorem no_half_integer_lift {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [Nonempty X] (ι : X → X) (hi : Involutive ι) (hc : Continuous ι)
    (φ : X → ℝ) (hφ : Continuous φ)
    (hd : ∀ x, ∃ n : ℤ, φ (ι x) - φ x = (n : ℝ) + 1/2) : False := by
  let f : X → ℝ := fun x => φ (ι x) - φ x
  have hf : Continuous f := (hφ.comp hc).sub hφ
  have hn (x : X) : f x ≠ 0 := by
    obtain ⟨n, hn⟩ := hd x
    change f x = (n : ℝ) + 1/2 at hn
    intro he
    have hn' : (n : ℝ) = -1/2 := by linarith
    have hl : (-1 : ℝ) < (n : ℝ) := by linarith
    have hu : (n : ℝ) < 0 := by linarith
    have hl' : (-1 : ℤ) < n := by exact_mod_cast hl
    have hu' : n < 0 := by exact_mod_cast hu
    omega
  have hs (x : X) : f (ι x) = -f x := by
    dsimp [f]
    rw [hi x]
    ring
  obtain ⟨x⟩ := ‹Nonempty X›
  have hsign : ∃ a b : X, f a ≤ 0 ∧ 0 ≤ f b := by
    by_cases h : f x ≤ 0
    · exact ⟨x, ι x, h, by rw [hs]; linarith⟩
    · exact ⟨ι x, x, by rw [hs]; linarith, by linarith⟩
  obtain ⟨a,b,ha,hb⟩ := hsign
  obtain ⟨z, -, hz⟩ := isPreconnected_univ.intermediate_value
    (mem_univ a) (mem_univ b) hf.continuousOn (show (0 : ℝ) ∈ Icc (f a) (f b) from ⟨ha,hb⟩)
  exact hn z hz

/-- The anti-invariant phase cannot be a fibre-constant phase plus a
continuous real correction. No claim is made here that cohomology provides
the asserted factorization. -/
theorem no_circle_factorization {X Y : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] [Nonempty X] (ι : X → X)
    (hi : Involutive ι) (hc : Continuous ι)
    (π : X → Y) (hπ : ∀ x, π (ι x) = π x)
    (z : X → AddCircle (1 : ℝ)) (g : Y → AddCircle (1 : ℝ))
    (φ : X → ℝ) (hφ : Continuous φ)
    (hanti : ∀ x, z (ι x) = z x + ((1/2 : ℝ) : AddCircle (1 : ℝ)))
    (hfac : ∀ x, z x = g (π x) + (φ x : AddCircle (1 : ℝ))) : False := by
  apply no_half_integer_lift ι hi hc φ hφ
  intro x
  have h := hanti x
  rw [hfac (ι x), hfac x, hπ x, add_assoc] at h
  have h' : (φ (ι x) : AddCircle (1 : ℝ)) =
      (φ x : AddCircle (1 : ℝ)) + ((1/2 : ℝ) : AddCircle (1 : ℝ)) :=
    add_left_cancel h
  have hz : ((φ (ι x) - φ x - 1/2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_sub, h']
    abel
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hz
  refine ⟨n, ?_⟩
  rw [zsmul_eq_mul, mul_one] at hn
  linarith

open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalRealization
open Psc.CoincidenceRank Psc.C4ClosedFibre Psc.C4PartnerTransport

/-- The ordinary primitive hull itself has the connectedness required by the
lift obstruction, since a dense orbit is a continuous real image. -/
theorem hull_preconnected {S : LengthSubst (Fin 3)} (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a, t) ∈ S.supertile c e) (T : LocalHull S) :
    PreconnectedSpace (LocalHull S) :=
  (dense_translate hβ hprim T).preconnectedSpace
    ((continuous_translate S).comp (continuous_id.prodMk continuous_const))

/-- Literal ordinary-hull version: unique disjoint fibre partners and a
factorized anti-invariant phase are incompatible. -/
theorem no_hull_circle_factorization {S : LengthSubst (Fin 3)} (P : PisotData S)
    (hR : Bijective (inflateH (S := S))) (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a, t) ∈ S.supertile c e)
    (T : LocalHull S) (h : UniquePartner (Rel P hR))
    (z : LocalHull S → AddCircle (1 : ℝ))
    (g : Solenoid S → AddCircle (1 : ℝ))
    (φ : LocalHull S → ℝ) (hφ : Continuous φ)
    (hanti : ∀ x, z (partner h x) = z x + ((1/2 : ℝ) : AddCircle (1 : ℝ)))
    (hfac : ∀ x, z x = g (realizeLocal P hR x) + (φ x : AddCircle (1 : ℝ))) : False := by
  let : Nonempty (LocalHull S) := ⟨T⟩
  let : PreconnectedSpace (LocalHull S) := hull_preconnected hβ hprim T
  exact no_circle_factorization (partner h) (partner_involutive h (rel_symm P hR))
    (continuous_partner P hR hβ h) (realizeLocal P hR)
    (fun x => (partner_spec h x).1.symm) z g φ hφ hanti hfac

/-- The same contradiction for the constructed forward-stable twin, whose
continuity and involution fields were derived from the closed relation. -/
theorem no_stable_hull_circle_factorization {S : LengthSubst (Fin 3)} (P : PisotData S)
    (hR : Bijective (inflateH (S := S))) (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a, t) ∈ S.supertile c e)
    (T : LocalHull S) (h : UniquePartner (Psc.C4RankTwoAnchor.StableRel P hR))
    (z : LocalHull S → AddCircle (1 : ℝ))
    (g : Solenoid S → AddCircle (1 : ℝ))
    (φ : LocalHull S → ℝ) (hφ : Continuous φ)
    (hanti : ∀ x, z (partner h x) = z x + ((1/2 : ℝ) : AddCircle (1 : ℝ)))
    (hfac : ∀ x, z x = g (realizeLocal P hR x) + (φ x : AddCircle (1 : ℝ))) : False := by
  let : Nonempty (LocalHull S) := ⟨T⟩
  let : PreconnectedSpace (LocalHull S) := hull_preconnected hβ hprim T
  have hfields := Psc.C4StableUniqueness.stable_partner_fields P hR hβ h
  exact no_circle_factorization (partner h) hfields.2.1 hfields.1 (realizeLocal P hR)
    (fun x => ((partner_spec h x) 0).1.symm) z g φ hφ hanti hfac

end Psc.C4LiftObstruction
