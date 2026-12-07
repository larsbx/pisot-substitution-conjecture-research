import C4PhaseDetection
import PscVerif.CoincidenceRankFoundations
import PscVerif.PeriodicPartnerHullPatches

/-!
The analytical theorem on the actual ordinary substitution hull. Only the
current main literal hull sources are imported, not the historical C4 archive.
The minimality argument is the source-identical window-occurrence reduction
of C4PartnerTransport.dense_translate, so it does not import the fibre or
stack hypotheses merely to obtain dense translations.
-/
namespace Psc.C4LiteralHullDetection
open Function Set Filter Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.CoincidenceRank
open Psc.C4InvariantFlow

variable {S : LengthSubst (Fin 3)}

theorem dense_actual_translate (hβ : 1<S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e) (T : LocalHull S) :
    DenseRange (fun t : ℝ=>PeriodicPartnerLocalTopology.translate S t T) := by
  have hExact : DenseRange (fun t : ℝ=>LengthSubst.translate t T.toHull) := by
    intro U
    rw [mem_closure_iff_nhds]
    intro W hW
    obtain ⟨n,hn⟩ := (S.mem_nhds_iff_exists_agreement_subset U W).mp hW
    obtain ⟨t,ht⟩ := S.window_occurs hβ.le hprim T.toHull U n
    exact ⟨_,hn ht,mem_range_self t⟩
  have hOnto : Surjective (ofExact S) := fun U=>⟨U.toHull,by cases U; rfl⟩
  exact hOnto.denseRange.comp hExact (continuous_ofExact S)

/-- The same period-one phase convention and the same actual uniformity
used by C4PhaseDetectionBinding.EigenphaseDetectsRP. Unlike the former
interface, this theorem carries no phase-detection premise. -/
theorem literal_hull_detect (hβ : 1<S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e) (A B : LocalHull S)
    (h : ∀ (f : LocalHull S→AddCircle (1:ℝ)), Continuous f →
      ∀ η : ℝ, (∀ t z,f (PeriodicPartnerLocalTopology.translate S t z)=
        f z+(↑(η*t):AddCircle (1:ℝ))) → f A=f B) :
    @RegionallyProximal _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) A B := by
  let : CompactSpace (LocalHull S) :=
    Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  let := hullUniformity S
  let F : RealFlow (LocalHull S) :=
    ⟨PeriodicPartnerLocalTopology.translate S,
      PeriodicPartnerLocalTopology.translate_zero S,
      fun s t z=>(PeriodicPartnerLocalTopology.translate_translate S s t z).symm,
      PeriodicPartnerLocalTopology.continuous_translate S⟩
  have hm : F.Minimal := fun T=>dense_actual_translate hβ hprim T
  change Psc.C4RegionalKernel.RegionallyClose F.act A B
  apply Psc.C4PhaseDetection.detects F hm
  intro η f hc he
  exact h f hc η he

end Psc.C4LiteralHullDetection
