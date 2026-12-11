import C4PhaseClassRank

namespace Psc.C4HullRankWall
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerLocalRealization Psc.PeriodicPartnerEventualCoincidence
open Psc.C4StackPathBinding Psc.C4IntervalWords
open Psc.C4RankTwoAnchor Psc.C4StableUniqueness Psc.CoincidenceRank
open Psc.C4EigenphaseSaturation Psc.C4PhaseClassRank
variable {S : LengthSubst (Fin 3)} (hR : Bijective (inflateH (S := S)))

/-- The assembled rank-two/dimension-three obstruction on the actual
ordinary hull, with the still-unconstructed source bindings named explicitly:
stack paths, regional proximality, anti-phase and the rational class map. -/
theorem rank_two_wall_of_sources (P : PisotData S) (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)
    (T : LocalHull S)
    (hcert : ∀ A B : S.Hull, realize P hR A = realize P hR B →
      Dense (eventual S A.1 B.1) → ∀ a b : ℝ, a < b →
      ∀ u v, Reads A a b u → Reads B a b v →
      Nonempty (IntervalCertificate u v))
    (hrp : ∀ A B : LocalHull S, StableRel P hR A B →
      @RegionallyProximal _ (hullUniformity S) (PeriodicPartnerLocalTopology.translate S) A B)
    (hphase : ∀ h : UniquePartner (StableRel P hR),
      ∃ z : C(LocalHull S,Circle), ∀ x, z (partner h x) = z x + ((1/2:ℝ) : Circle))
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (cls : C(LocalHull S,Circle) →+ V)
    (kernelLift : ∀ z : C(LocalHull S,Circle), cls z = 0 →
      ∃ φ : C(LocalHull S,ℝ), ∀ x, z x = (φ x : Circle))
    (hdim : Module.finrank ℚ V = 3)
    (ephase : Fin 3 → C(LocalHull S,Circle)) (η : Fin 3 → ℝ)
    (he : ∀ i, Eigenphase (PeriodicPartnerLocalTopology.translate S) (ephase i) (η i))
    (hind : LinearIndependent ℚ η) :
    ¬ @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 2 := by
  intro hrank
  let h := stable_unique_of_stack_paths hR P hβ hprim hrank hcert
  have hfields := stable_partner_fields P hR hβ h
  obtain ⟨z,hz⟩ := hphase h
  let : CompactSpace (LocalHull S) :=
    Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  let : Nonempty (LocalHull S) := ⟨T⟩
  let : PreconnectedSpace (LocalHull S) := Psc.C4LiftObstruction.hull_preconnected hβ hprim T
  have hfixed (f : LocalHull S → Circle) (hf : Continuous f) (ν : ℝ)
      (hν : Eigenphase (PeriodicPartnerLocalTopology.translate S) f ν) (x : LocalHull S) :
      f (partner h x) = f x := by
    let := hullUniformity S
    exact (eigenphase_eq_of_regionallyProximal _ f (CompactSpace.uniformContinuous_of_continuous hf) ν hν
      (hrp x (partner h x) (partner_spec h x))).symm
  exact no_anti_phase_of_rank_three
    (PeriodicPartnerLocalTopology.translate S) (fun x => translate_zero S x)
    (fun x => (continuous_translate S).comp (continuous_id.prodMk continuous_const))
    (partner h) hfields.2.1 hfields.1 hfixed cls kernelLift hdim ephase η he hind z hz

end Psc.C4HullRankWall
