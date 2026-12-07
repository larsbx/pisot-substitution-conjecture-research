import C4EigenphaseFibre

namespace Psc.C4EigenphaseWall
open Function Set Module
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerLocalRealization Psc.PeriodicPartnerEventualCoincidence
open Psc.C4StackPathBinding Psc.C4IntervalWords Psc.C4RankTwoAnchor Psc.CoincidenceRank
open Psc.C4ActualEigenphases Psc.C4AntiPhase Psc.C4StableUniqueness
open Psc.C4CircleClass Psc.C4CircleKernel Psc.H4Cech Psc.H4Cech.Cover
open Psc.C4EigenphaseSaturation Psc.C4PhaseClassRank Psc.C4EigenphaseFibre
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

/-- Dimension three alone rules out a continuous unique stable partner
on the actual hull. No additional maximal-factor or regional
proximality hypothesis is used. -/
theorem no_unique_stable_partner_dim_three (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e) (T : LocalHull S)
    (hi : Irreducible (incidenceQ S).charpoly)
    (hdim : finrank ℚ (CechH1 (LocalHull S)) = 3) :
    ¬ UniquePartner (StableRel P hR) := by
  intro h
  let : CompactSpace (LocalHull S) :=
    Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  let : Nonempty (LocalHull S) := ⟨T⟩
  let : PreconnectedSpace (LocalHull S) := Psc.C4LiftObstruction.hull_preconnected hβ hprim T
  let : AddCommGroup (CechH1 (LocalHull S)) := Module.addCommMonoidToAddCommGroup ℚ
  let : FiniteDimensional ℚ (CechH1 (LocalHull S)) := FiniteDimensional.of_finrank_eq_succ hdim
  have hfields := stable_partner_fields P hR hβ h
  obtain ⟨z,hz⟩ := exists_stable_antiphase P hR hβ h
  have hfixed (f : LocalHull S → C4EigenphaseSaturation.Circle) (hf : Continuous f) (ν : ℝ)
      (hν : Eigenphase (PeriodicPartnerLocalTopology.translate S) f ν) (x : LocalHull S) :
      f (partner h x) = f x :=
    phase_eq_of_fibre P hR hβ hi hprim f hf ν hν (partner h x) x (partner_spec h x 0).1.symm
  exact no_anti_phase_of_rank_three
    (PeriodicPartnerLocalTopology.translate S) (fun x => translate_zero S x)
    (fun x => (continuous_translate S).comp (continuous_id.prodMk continuous_const))
    (partner h) hfields.2.1 hfields.1 hfixed phaseClass phaseClass_kernelLift hdim
    (eigenphases P hR hβ) P.u (eigenphases_flow P hR hβ) (independent_frequencies P hi) z hz

/-- Only the actual word-path certificate remains as a source input for
the dimension-three rank-two obstruction. -/
theorem rank_two_wall_stack_only (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e) (T : LocalHull S)
    (hi : Irreducible (incidenceQ S).charpoly)
    (hdim : finrank ℚ (CechH1 (LocalHull S)) = 3)
    (hcert : ∀ A B : S.Hull, realize P hR A = realize P hR B →
      Dense (eventual S A.1 B.1) → ∀ a b : ℝ, a < b →
      ∀ u v, Reads A a b u → Reads B a b v →
      Nonempty (IntervalCertificate u v)) :
    ¬ @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 2 := by
  intro hrank
  exact no_unique_stable_partner_dim_three P hR hβ hprim T hi hdim
    (stable_unique_of_stack_paths hR P hβ hprim hrank hcert)

end Psc.C4EigenphaseWall
