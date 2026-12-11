/- Actual rank-two nonunit assembly, after the December 8 strict fork.
   The previously separate detection and physical interval constructions
   must both be real proof bodies, not interface hypotheses. -/
import C4ActualPhysicalWitnesses
import C4ActualPhaseDetection
import C4LegalStrictRestriction
import C4EventualRangeProjections
import C4ActualRankWall
import H4Closure

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Psc.C4RankTwoNonunitAssembly

open Function Set Filter Polynomial Matrix Module
open Psc.BDCohomology Psc.H4Cech Psc.H4Cech.Cover
open Psc.C4PhaseClassRank Psc.C4CircleClass Psc.C4CircleKernel
open Psc.C4EventualRangeProjections
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerLocalRealization Psc.PeriodicPartnerEventualCoincidence
open Psc.PeriodicPartnerFixedPointHull Psc.PeriodicPartnerFixedPointParity
open Psc.CoincidenceRank Psc.StrictSystem
open Psc.C4CollaredSpectrum Psc.C4ActualEigenphases
open Psc.C4ActualPhaseDetection Psc.C4PhaseDetectionBinding
open Psc.C4CollarChainBound Psc.C4StackRelation
open Psc.C4ActualPhysicalWitnesses Psc.C4IntervalWords Psc.C4StackPathBinding
open Psc.C4RankTwoAnchor Psc.C4StableUniqueness Psc.C4StrictAssembly
open Psc.C4LegalStrictRestriction

variable (S : LengthSubst (Fin 3))
variable (data : PisotData S) (hR : Bijective (inflateH (S:=S)))

/-- The exact rank input is the ordinary-hull rank relative to the
actual complete base realization used by the previous assembly. -/
abbrev RankTwo : Prop :=
  @HasCoincidenceRank _ _ (hullUniformity S)
    (PeriodicPartnerLocalTopology.translate S) (realizeLocal data hR) 2

variable (hβ : 1<S.β)
variable {e : ℕ} (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)
variable (hi : Irreducible (wordMatrix S.σ).charpoly)
variable (hn : 1< |(wordMatrix S.σ).det|)

include hβ hprim hi in
/-- The actual realization/RP interface, with detection derived from
the genuine minimal literal hull. -/
theorem actual_fibre_iff_RP (A B : LocalHull S) :
    realizeLocal data hR A=realizeLocal data hR B ↔
      @RegionallyProximal _ (hullUniformity S)
        (PeriodicPartnerLocalTopology.translate S) A B :=
  Psc.C4ActualPhaseDetection.fibre_iff_RP data hR hβ hi hprim A B

include hβ hprim hi in
/-- The reference tiling required by no-small-shift is chosen from
the actual nonempty expanding hull. No distinguished-point premise. -/
theorem noSmall_rankTwo (hrank : RankTwo S data hR) :
    ∀ ε>0, NoSmallDenseShift S ε := by
  obtain ⟨T⟩ := S.hull_nonempty hβ
  intro ε hε
  exact Psc.C4ActualPhaseDetection.noSmallDenseShift_rankTwo
    data hR hβ hi hprim hrank ⟨T⟩ hε

include hβ hprim hi hn in
/-- The exact interval-certificate premise of the old full assembly
is an output of the rank-two no-small-shift and actual physical
construction. Both reads are of the same actual physical interval. -/
theorem interval_certificates_rankTwo (hrank : RankTwo S data hR) :
    ∀ T U : S.Hull, realize data hR T=realize data hR U →
      Dense (eventual S T.1 U.1) → ∀ a b : ℝ, a<b →
      ∀ u v, Reads T a b u → Reads U a b v →
      Nonempty (IntervalCertificate u v) := by
  have hno := noSmall_rankTwo S data hR hβ hprim hi hrank
  intro T U hf hd a b hab u v hu hv
  let X : LocalHull S := ⟨T⟩
  let Y : LocalHull S := ⟨U⟩
  have hs : StackRel data hR X Y := ⟨hf,hd⟩
  exact actual_interval_of_noSmall data hR hβ hprim hno hi hn hs hab hu hv

include hβ hprim hi hn in
/-- No separate interval, phase-detection, no-small-shift or stability
hypothesis remains in the actual rank-two uniqueness conclusion. -/
theorem stable_unique_rankTwo_nonunit (hrank : RankTwo S data hR) :
    UniquePartner (StableRel data hR) :=
  stable_unique_of_stack_paths hR data hβ hprim hrank
    (interval_certificates_rankTwo S data hR hβ hprim hi hn hrank)

include hβ hprim hi hn in
/-- Compose with the actual strict-system first-defect/fork theorem. -/
theorem no_strict_rankTwo_nonunit (hrank : RankTwo S data hR) :
    ∀ C, ¬StrictSystem S.σ C :=
  Psc.C4LegalStrictRestriction.no_strict_of_stable_unique S data hR hi hβ hn
    (stable_unique_rankTwo_nonunit S data hR hβ hprim hi hn hrank)

/-- The precise original full Twin consumer, now with both constructed
arguments. Retain the actual rank and recognition premises. -/
noncomputable def twin_rankTwo_nonunit (hrank : RankTwo S data hR) : Twin S :=
  twin_of_intervals_fork data hR hβ hi hprim hrank
    (interval_certificates_rankTwo S data hR hβ hprim hi hn hrank)
    (base_stable_fork S data hR hi hβ hn)

include hβ hprim hi hn in
/-- ER remains an independent input. The rank-two nonunit Twin is no
longer an assumption for the actual endpoint/parity conclusion. -/
theorem theoremR_rankTwo_nonunit (hrank : RankTwo S data hR)
    (hER : EventualRange S) :
    ¬ Injective S.lastLetter ∧ ¬ Injective S.firstLetter ∧
      (periodicLetters S.lastLetter).card=2 ∧ (periodicLetters S.firstLetter).card=2 ∧
      (periodicLetters S.lastLetter ×ˢ periodicLetters S.firstLetter) ⊆ legalSeams S ∧
      let M := S.incidence.map (Nat.castRingHom ℤ)
      (∀ n : ℕ, 0<n → Even ((S.incidence^n).trace)) ∧ Even M.det ∧
        (M.charpoly.map (Int.castRingHom F₂) = Polynomial.X^3 ∨
          M.charpoly.map (Int.castRingHom F₂) = Polynomial.X*(Polynomial.X+1)^2) :=
  theoremR hβ (twin_rankTwo_nonunit S data hR hβ hprim hi hn hrank) hER

include hβ hprim hi hn in
/-- Under actual primitivity the ER projection fields are proved,
so the only explicit eventual-range input here is its cycle inequality. -/
theorem theoremR_rankTwo_nonunit_of_cycle (hrank : RankTwo S data hR)
    (hcycle : (periodicLetters S.lastLetter).card +
      (periodicLetters S.firstLetter).card ≤
      (eventualEdges S.lastLetter S.firstLetter (legalSeams S)).card) :
    ¬ Injective S.lastLetter ∧ ¬ Injective S.firstLetter ∧
      (periodicLetters S.lastLetter).card=2 ∧ (periodicLetters S.firstLetter).card=2 ∧
      (periodicLetters S.lastLetter ×ˢ periodicLetters S.firstLetter) ⊆ legalSeams S ∧
      let M := S.incidence.map (Nat.castRingHom ℤ)
      (∀ n : ℕ, 0<n → Even ((S.incidence^n).trace)) ∧ Even M.det ∧
        (M.charpoly.map (Int.castRingHom F₂) = Polynomial.X^3 ∨
          M.charpoly.map (Int.castRingHom F₂) = Polynomial.X*(Polynomial.X+1)^2) :=
  theoremR_rankTwo_nonunit S data hR hβ hprim hi hn hrank
    (Psc.C4EventualRangeProjections.eventualRange_of_cycle S hβ hprim hcycle)

include hβ hprim hi hn in
/-- The odd-determinant obstruction at the exact cycle scope.
No claim that the cycle bound has been proved unconditionally. -/
theorem not_rankTwo_of_odd_det_of_cycle
    (hcycle : (periodicLetters S.lastLetter).card +
      (periodicLetters S.firstLetter).card ≤
      (eventualEdges S.lastLetter S.firstLetter (legalSeams S)).card)
    (hodd : Odd (S.incidence.map (Nat.castRingHom ℤ)).det) :
    ¬RankTwo S data hR := by
  intro hrank
  have h := theoremR_rankTwo_nonunit_of_cycle S data hR hβ hprim hi hn hrank hcycle
  exact (Int.not_even_iff_odd.mpr hodd) h.2.2.2.2.2.2.1

include data hR hβ hprim hi in
/-- The actual ordinary hull has at least three independent rational
circle classes. Use actual H4 to supply finite dimensionality and
the actual zero-class real-lift theorem to prove independence. -/
theorem actual_hull_dim_ge_three :
    3≤Module.finrank ℚ (CechH1 (LocalHull S)) := by
  obtain ⟨T⟩ := S.hull_nonempty hβ
  let : Nonempty (LocalHull S) := ⟨⟨T⟩⟩
  let : CompactSpace (LocalHull S) :=
    Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  let E := limEquiv (bdH1Map (ofSubst S))
  let : FiniteDimensional ℚ (BDH1 (ofSubst S)) :=
    FiniteDimensional.of_injective E.toLinearMap E.injective
  let H := Psc.H4Closure.h4 S hβ hprim hR
  let cls : C(LocalHull S,Psc.C4EigenphaseSaturation.Circle) →+ BDH1 (ofSubst S) :=
    H.symm.toLinearMap.toAddMonoidHom.comp
      (phaseClass (X:=LocalHull S))
  have hk (z : C(LocalHull S,Psc.C4EigenphaseSaturation.Circle)) (hz : cls z=0) :
      ∃ φ : C(LocalHull S,ℝ),∀ x,z x=(φ x:Psc.C4EigenphaseSaturation.Circle) := by
    apply phaseClass_kernelLift z
    apply H.symm.injective
    change H.symm (phaseClass z)=H.symm 0
    rw [map_zero]
    exact hz
  have hli : LinearIndependent ℚ (fun i : Fin 3=>cls (eigenphases data hR hβ i)) :=
    Psc.C4PhaseClassRank.eigenclasses_independent (V:=BDH1 (ofSubst S))
    (PeriodicPartnerLocalTopology.translate S) (translate_zero S)
    (fun x => (continuous_translate S).comp (continuous_id.prodMk continuous_const))
    cls hk
    (eigenphases data hR hβ) data.u (eigenphases_flow data hR hβ)
    (independent_frequencies data hi)
  have hlow := hli.fintype_card_le_finrank
  rw [Fintype.card_fin,H.finrank_eq] at hlow
  exact hlow

include hβ hprim hi hn in
/-- Supply both actual inputs of the earlier rank-three wall:
interval certificates and regional proximality of stable partners.
No independent rank-three exclusion is now assumed. -/
theorem rankTwo_dim_ne_three (hrank : RankTwo S data hR) :
    Module.finrank ℚ (CechH1 (LocalHull S))≠3 := by
  intro hd
  obtain ⟨T⟩ := S.hull_nonempty hβ
  apply (Psc.C4ActualRankWall.rank_two_wall_actual data hR hβ hprim ⟨T⟩ hi hd
    (interval_certificates_rankTwo S data hR hβ hprim hi hn hrank) ?_) hrank
  intro A B h
  apply (actual_fibre_iff_RP S data hR hβ hprim hi A B).mp
  simpa only [iterate_zero_apply] using (h 0).1

include hβ hprim hi hn in
/-- A genuine model-level bound: actual Cech dimension is at least
three and cannot equal three in the rank-two nonunit setting.
Transport the resulting bound through the actual H4 equivalence. -/
theorem rankTwo_model_dim_ge_four (hrank : RankTwo S data hR) :
    4≤Module.finrank ℚ (BDH1 (ofSubst S)) := by
  have hlow := actual_hull_dim_ge_three S data hR hβ hprim hi
  have hne := rankTwo_dim_ne_three S data hR hβ hprim hi hn hrank
  have hd : 4≤Module.finrank ℚ (CechH1 (LocalHull S)) := by omega
  rw [(Psc.H4Closure.h4 S hβ hprim hR).finrank_eq]
  exact hd

include hβ hprim hi hn in
/-- The actual ER input is constructed, including its cycle inequality.
Neither ER connectedness nor a dimension premise is needed here. -/
theorem rankTwo_eventualRange (hrank : RankTwo S data hR) :
    EventualRange S := by
  have hdet : (wordMatrix S.σ).det≠0 := by
    intro he
    rw [he,abs_zero] at hn
    norm_num at hn
  exact eventualRange_of_dimension_general S hβ hprim hdet
    (rankTwo_model_dim_ge_four S data hR hβ hprim hi hn hrank)

include hβ hprim hi hn in
/-- The actual nonunit rank-two endpoint/parity theorem, with both
the Twin and EventualRange inputs derived. Preserve the explicit
base geometric, rank and arithmetic hypotheses. -/
theorem theoremR_rankTwo_nonunit_actual (hrank : RankTwo S data hR) :
    ¬ Injective S.lastLetter ∧ ¬ Injective S.firstLetter ∧
      (periodicLetters S.lastLetter).card=2 ∧ (periodicLetters S.firstLetter).card=2 ∧
      (periodicLetters S.lastLetter ×ˢ periodicLetters S.firstLetter) ⊆ legalSeams S ∧
      let M := S.incidence.map (Nat.castRingHom ℤ)
      (∀ n : ℕ, 0<n → Even ((S.incidence^n).trace)) ∧ Even M.det ∧
        (M.charpoly.map (Int.castRingHom F₂) = Polynomial.X^3 ∨
          M.charpoly.map (Int.castRingHom F₂) = Polynomial.X*(Polynomial.X+1)^2) :=
  theoremR_rankTwo_nonunit S data hR hβ hprim hi hn hrank
    (rankTwo_eventualRange S data hR hβ hprim hi hn hrank)

include hβ hprim hi hn in
theorem not_rankTwo_of_odd_det
    (hodd : Odd (S.incidence.map (Nat.castRingHom ℤ)).det) :
    ¬RankTwo S data hR := by
  intro hrank
  have h := theoremR_rankTwo_nonunit_actual S data hR hβ hprim hi hn hrank
  exact (Int.not_even_iff_odd.mpr hodd) h.2.2.2.2.2.2.1

end Psc.C4RankTwoNonunitAssembly
