import C4MeyerExactBridge

namespace Psc.C4PhaseDetectionBinding
open Function Set Matrix
open scoped Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalRealization
open Psc.CoincidenceRank Psc.C4EigenphaseSaturation Psc.C4ActualEigenphases Psc.C4EigenphaseFibre
open Psc.C4RankTwoAnchor Psc.C4MeyerExactBridge Psc.C4CollarChainBound
open Psc.C4CollarChainQuotient Psc.C4StackInverseLimit Psc.C4StackRelation Psc.BDInverseLimit
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

/-- The standard topological-dynamics theorem needed here: for a minimal
compact Hausdorff real flow, continuous circle eigenphases detect the
regionally proximal relation. This interface deliberately separates the
published general theorem from its Lean formalization. -/
def EigenphaseDetectsRP (S : LengthSubst (Fin 3)) : Prop :=
  ∀ A B : LocalHull S,
    (∀ (f : LocalHull S → C4EigenphaseSaturation.Circle), Continuous f →
      ∀ η : ℝ, Eigenphase (PeriodicPartnerLocalTopology.translate S) f η → f A=f B) →
    @RegionallyProximal _ (hullUniformity S) (PeriodicPartnerLocalTopology.translate S) A B

theorem fibre_RP_of_detection (hβ : 1<S.β)
    (hi : Irreducible (incidenceQ S).charpoly) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)
    (hdetect : EigenphaseDetectsRP S) {A B : LocalHull S}
    (hf : realizeLocal P hR A=realizeLocal P hR B) :
    @RegionallyProximal _ (hullUniformity S) (PeriodicPartnerLocalTopology.translate S) A B := by
  apply hdetect A B
  intro f hc η he
  exact phase_eq_of_fibre P hR hβ hi hprim f hc η he A B hf

theorem coordinate_separates {z w : Torus (Fin 3)}
    (h : ∀ i, coordinate i z=coordinate i w) : z=w := by
  obtain ⟨v,rfl⟩ := Quotient.exists_rep z
  obtain ⟨u,rfl⟩ := Quotient.exists_rep w
  apply (QuotientAddGroup.eq_iff_sub_mem).mpr
  intro i
  have hi := h i
  change ((v i:ℝ):C4EigenphaseSaturation.Circle)=((u i:ℝ):C4EigenphaseSaturation.Circle) at hi
  have hz : ((v i-u i:ℝ):C4EigenphaseSaturation.Circle)=0 := by rw [AddCircle.coe_sub,hi,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
  exact ⟨n,by simpa using hn⟩

/-- Regional proximality implies equality of every compatible-history
torus coordinate; no MEF identification is used in this direction. -/
theorem fibre_of_RP (hβ : 1<S.β) {A B : LocalHull S}
    (hRP : @RegionallyProximal _ (hullUniformity S) (PeriodicPartnerLocalTopology.translate S) A B) :
    realizeLocal P hR A=realizeLocal P hR B := by
  let : CompactSpace (LocalHull S) := Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  let := hullUniformity S
  apply Subtype.ext
  funext n
  apply coordinate_separates
  intro i
  let f : LocalHull S → C4EigenphaseSaturation.Circle :=
    fun T => coordinate i ((realizeLocal P hR T).1 n)
  have hc : Continuous f := (continuous_coordinate i).comp ((continuous_apply n).comp
    (continuous_subtype_val.comp (Psc.PeriodicPartnerRealizationContinuity.continuous_realizeLocal P hR hβ)))
  have hUC : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hc
  have he : Eigenphase (PeriodicPartnerLocalTopology.translate S) f (P.u i/S.β^n) := by
    intro t T
    change coordinate i ((realizeLocal P hR (PeriodicPartnerLocalTopology.translate S t T)).1 n)=
      coordinate i ((realizeLocal P hR T).1 n)+(((P.u i/S.β^n)*t:ℝ):C4EigenphaseSaturation.Circle)
    rw [realizeLocal_translate P hR hβ]
    change coordinate i ((realizeLocal P hR T).1 n+(((t/S.β^n)•P.u:Fin 3→ℝ):Torus (Fin 3)))=_
    rw [map_add]
    congr 1
    change (((t/S.β^n)*P.u i:ℝ):C4EigenphaseSaturation.Circle)=_
    congr 1
    ring
  exact eigenphase_eq_of_regionallyProximal _ f hUC _ he hRP

theorem fibre_iff_RP_of_detection (hβ : 1<S.β)
    (hi : Irreducible (incidenceQ S).charpoly) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)
    (hdetect : EigenphaseDetectsRP S) (A B : LocalHull S) :
    realizeLocal P hR A=realizeLocal P hR B ↔
      @RegionallyProximal _ (hullUniformity S) (PeriodicPartnerLocalTopology.translate S) A B :=
  ⟨fibre_RP_of_detection P hR hβ hi hprim hdetect,fibre_of_RP P hR hβ⟩

/-- The sole remaining topological input to the no-small-shift theorem is
the source-standard phase detection theorem, not a new substitution
geometric or maximal-realization hypothesis. -/
theorem noSmallDenseShift_rankTwo_of_detection (hβ : 1<S.β)
    (hi : Irreducible (incidenceQ S).charpoly) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)
    (hrank : @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 2)
    (T : LocalHull S) (hdetect : EigenphaseDetectsRP S)
    {ε : ℝ} (hε : 0<ε) :
    NoSmallDenseShift S ε := by
  obtain ⟨A,B,hAB⟩ := stable_anchor_rank_two P hR hβ hrank T
  exact noSmallDenseShift_of_RP_stable P hR hβ hprim hAB
    (fibre_RP_of_detection P hR hβ hi hprim hdetect (hAB 0).1) hε

/-- The actual stack hull inverse-limit presentation follows at rank two
from phase detection. The local finite graph and graded spectral
transport are still separate obligations. -/
noncomputable def rankTwoStackHistory (hβ : 1<S.β)
    (hi : Irreducible (incidenceQ S).charpoly) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)
    (hrank : @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 2)
    (T : LocalHull S) (hdetect : EigenphaseDetectsRP S)
    {ε : ℝ} (hε : 0<ε) :
    StackHull P hR ≃ₜ InverseLimit (chainBond P hR hβ hε.le) :=
  stackHistoryHomeomorph P hR hβ hε
    (noSmallDenseShift_rankTwo_of_detection P hR hβ hi hprim hrank T hdetect (half_pos hε))

end Psc.C4PhaseDetectionBinding
