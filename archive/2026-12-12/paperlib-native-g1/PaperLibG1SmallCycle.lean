/-
Derived from the Apache-2.0-licensed PaperLib source:
  google-deepmind/formal-papers@c563da3cfb34c6d5f92a43ef54308b0029b3ff4e
  PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/
    NativePacketRank.lean, NativeHistoryRank.lean, GeneralConjecture.lean,
    Conjecture.lean.
Adaptation: factor the construction of the nonzero normalized-small closed
cycle out of its coincidence-rank contradiction. Preserve all actual
history, phase, observation, compactness and measure hypotheses. No
project-specific axiom, and no change to the upstream theorem.
-/
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeHistoryRank
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeIndependent
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeFiniteComparison

noncomputable section
namespace PaperLib.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Set Function Filter MeasureTheory TopologicalSpace
open PaperLib.Pisot.Geometry PaperLib.Pisot.Observation
open scoped Topology

/-- Small-cycle extraction requires positive regular fibre rank, but not
rank greater than one. The latter was used to find disjoint-parent
obstructions in the original contradiction, not to construct this cycle. -/
theorem psc_exists_small_cycle_from_regular_packets [Nat.AtLeastTwo PaperLib.Pisot.Native.AlphabetSize.card]
    {X G : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ) (hprim : IsPrimitive σ)
    (hP : IsIrreduciblePisot σ β) (hlen : IsPerronLength σ β ℓ)
    (d : NativeTorusLift σ β ℓ) (π : C(X, Suspension σ ℓ)) (φ : Flow ℝ X)
    (hπflow : ∀ t x, π (φ t x) = translate σ ℓ t (π x))
    (p : C(X, G)) (ρ : ℝ →+ G) (hρ : Continuous ρ) (hd : DenseRange ρ)
    (hequiv : ∀ t z, p (φ t z) = ρ t + p z)
    (hfiner : ∀ x y, p x = p y → d.phase (π x) = d.phase (π y))
    (F : C(X, X)) (A : C(G, G)) (hF : Bijective F) (hA : Injective A)
    (hs : Semiconj p F A) (hπ : Semiconj π F (nativeInflation σ β ℓ hprim.nonerasing hlen))
    (m : ProbabilityMeasure G) [Measure.IsAddHaarMeasure (m : Measure G)] (c : ℕ)
    (hpos : 0 < c)
    (hcard : ∀ᵐ g ∂(m : Measure G), (p ⁻¹' {g}).encard = c)
    (hdis : RegularRowsTileDisjoint p c π) :
    ∃ C : Chain, C ≠ 0 ∧ boundary C = 0 ∧
      Tendsto (fun n : ℕ ↦ PaperLib.Pisot.Strip.chainL1 ((edgeSubstitution σ)^[n] C) / β ^ n)
        atTop (𝓝 0) := by
  classical
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hdense : Dense {g : G | (p ⁻¹' {g}).encard = c} := (m : Measure G).dense_of_ae hcard
  obtain ⟨P,Q,hPQ,i,u,_,hneq⟩ := exists_projected_complete_packets_unequal_tile_multiplicity
    σ β hprim hP ℓ hlen.1 d π φ hπflow p ρ hρ hequiv hfiner hpos hdense 1 zero_lt_one
  let : CompactSpace (completePackets p c) :=
    isCompact_iff_compactSpace.mp (isClosed_closure (s := regularEnumerations p c)).isCompact
  let Y := samePhasePairs (packetPhase p c)
  let : CompactSpace Y := isCompact_iff_compactSpace.mp (isClosed_samePhasePairs (packetPhase p
      c)).isCompact
  let ψ : Flow ℝ G :=
    { toFun := fun t g ↦ ρ t+g
      cont' := (hρ.comp continuous_fst).add continuous_snd
      map_add' := fun t s g ↦ by simp [add_assoc]
      map_zero' := fun g ↦ by simp }
  have hψ (t : ℝ) : Semiconj p (φ t) (ψ t) := hequiv t
  let flow := samePhaseFlow (packetPhase p c) (completePacketFlow p c φ ψ hψ) ψ
    (packetPhase_semiconj p c φ ψ hψ)
  let L (w : Y) := π ∘ w.val.1.val.2
  let R (w : Y) := π ∘ w.val.2.val.2
  have hL (j : Fin c) : Continuous (fun w ↦ L w j) := by
    change Continuous (fun w : Y ↦ π (w.val.1.val.2 j))
    fun_prop
  have hR (j : Fin c) : Continuous (fun w ↦ R w j) := by
    change Continuous (fun w : Y ↦ π (w.val.2.val.2 j))
    fun_prop
  have hphase (w : Y) (T : Suspension σ ℓ) (hT : T ∈ range (L w) ∪ range (R w)) :
      ∃ x, π x=T ∧ p x=w.val.1.val.1 := by
    rcases hT with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact ⟨_,rfl,completePacket_row_phase w.val.1 j⟩
    · exact ⟨_,rfl,(completePacket_row_phase w.val.2 j).trans w.property.symm⟩
  have hcom (w : Y) (T : Suspension σ ℓ) (hT : T ∈ range (L w) ∪ range (R w))
      (U : Suspension σ ℓ) (hU : U ∈ range (L w) ∪ range (R w)) : d.phase T = d.phase U := by
    obtain ⟨x,rfl,hx⟩ := hphase w T hT
    obtain ⟨y,rfl,hy⟩ := hphase w U hU
    exact hfiner _ _ (hx.trans hy.symm)
  obtain ⟨δ,hδ,hsep⟩ := projected_regular_row_separation d hlen.1 π p hfiner hdis
  obtain ⟨B,hB,hnull,hdet⟩ := exists_closed_null_native_packet_event flow d hlen.1 L R hL hR hcom
    (fun μ hμ ↦ invariant_ae_permuted_projected_rows p c π φ ψ hψ hd (fun _ _ ↦ rfl)
      m hcard hδ hsep μ hμ)
  let w : Y := ⟨(P,Q),hPQ⟩
  let pair := projectedPacketImageIterate p c F A hF hA hs w
  have hi (n : ℕ) (j : Fin c) := projectedPacketImageIterate_rows p c F A hF hA hs π
    (nativeInflation σ β ℓ hprim.nonerasing hlen) hπ w n j
  obtain ⟨C,hne,hcl,hsmall⟩ := exists_small_cycle_of_observed_packet_pair flow hB hnull σ β ℓ hprim
    hP hlen d hpos (L w) (R w)
    (fun j ↦ hcom w _ (Or.inl (mem_range_self _)) _ (Or.inl (mem_range_self j)))
    (fun j ↦ hcom w _ (Or.inl (mem_range_self _)) _ (Or.inr (mem_range_self j)))
    u i hneq L R pair (fun t y j ↦ hπflow t (y.val.1.val.2 j))
    (fun t y j ↦ hπflow t (y.val.2.val.2 j)) (fun n j ↦ (hi n j).1) (fun n j ↦ (hi n j).2) hdet
  exact ⟨C,hne,hcl,hsmall⟩

namespace NativeTorusLift

variable {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}
  {hp : IsPrimitive σ} {hl : IsPerronLength σ β ℓ}

theorem psc_small_cycle_of_history [Nat.AtLeastTwo PaperLib.Pisot.Native.AlphabetSize.card]
    (d : NativeTorusLift σ β ℓ)
    [MeasurableSpace d.historyGroup] [BorelSpace d.historyGroup]
    (hP : IsIrreduciblePisot σ β)
    (o : NativeHistory hp hl) :
    ∃ C : Chain, C ≠ 0 ∧ boundary C = 0 ∧
      Tendsto (fun n : ℕ ↦ PaperLib.Pisot.Strip.chainL1 ((edgeSubstitution σ)^[n] C) / β ^ n)
        atTop (𝓝 0) := by
  let : MeasurableSpace (NativeHistory hp hl) := borel _
  let : BorelSpace (NativeHistory hp hl) := ⟨rfl⟩
  let hb := (zero_lt_one.trans hP.2.1).ne'
  let p := d.historyFactor hb o
  let u : C(NativeHistory hp hl,Suspension σ ℓ) :=
    ⟨fun x => x.val 0,NativeHistory.continuous_level 0⟩
  let φ := NativeHistory.flow hp hl hb
  let F : C(NativeHistory hp hl,NativeHistory hp hl) :=
    ⟨NativeHistory.inflation hp hl,(NativeHistory.inflation hp hl).continuous⟩
  let A : C(d.historyGroup,d.historyGroup) :=
    ⟨d.affineInflation hb o,(d.affineInflation hb o).continuous⟩
  have hfiner (x y : NativeHistory hp hl) (h : p x=p y) :
      d.phase (u x)=d.phase (u y) := (d.historyFactor_eq_iff hb o x y).mp h 0
  obtain ⟨c,hc,hcard,hgood⟩ := d.exists_dense_disjoint_history_fibres hP.2.1 o
  have hdis : RegularRowsTileDisjoint p c u := by
    intro w hw j k hjk
    exact ((d.regularEnumerations_subset_disjointPacketSet p u c hfiner hgood hw).2 j k hjk).2
  exact psc_exists_small_cycle_from_regular_packets σ β ℓ hp hP hl d u φ
    (fun t x => by change translate σ ℓ (t/β^0) (x.val 0) = _; simp [u])
    p d.historyRotation d.continuous_historyRotation d.denseRange_historyRotation
    (d.historyFactor_flow hb o) hfiner F A
    (NativeHistory.inflation hp hl).bijective (d.affineInflation hb o).injective
    (d.historyFactor_inflation hb o) (fun x => rfl)
    d.historyHaar c hc hcard hdis

end NativeTorusLift

/-- Actual Pisot incidence supplies uniform closed-cycle norm comparison. -/
theorem psc_native_cycle_comparison [Nat.AtLeastTwo AlphabetSize.card]
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hP : IsIrreduciblePisot σ β) (hℓ : IsPerronLength σ β ℓ) :
    CycleNormComparison σ := by
  intro C D hne hC hD
  have hsize : Fintype.card Letter - 1 + 1 = Fintype.card Letter := by
    have hcard : 0 < Fintype.card Letter := Fintype.card_pos
    omega
  exact native_cycle_comparison_from_finite_independence σ β ℓ hP hℓ
    (Fintype.card Letter - 1) hsize C D hC hD
    (native_initial_iterates_fraction_independent σ β ℓ hP hℓ C hne)

/-- The actual dense history realization supplies the small closed cycle
for every nontrivial finite-alphabet irreducible Pisot substitution. -/
theorem psc_native_small_cycle [Nat.AtLeastTwo AlphabetSize.card]
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hp : IsPrimitive σ) (hP : IsIrreduciblePisot σ β)
    (hl : IsPerronLength σ β ℓ) :
    ∃ C : Chain, C ≠ 0 ∧ boundary C = 0 ∧
      Tendsto (fun n : ℕ ↦ PaperLib.Pisot.Strip.chainL1 ((edgeSubstitution σ)^[n] C) / β ^ n)
        atTop (𝓝 0) := by
  obtain ⟨d⟩ := exists_native_torus_lift σ β ℓ hp hP hl
  let : MeasurableSpace d.historyGroup := borel _
  let : BorelSpace d.historyGroup := ⟨rfl⟩
  obtain ⟨o⟩ := NativeHistory.nonempty hp hl (zero_lt_one.trans hP.2.1).ne'
  exact d.psc_small_cycle_of_history hP o

/-- All positive, population-positioned parent overlaps acquire a common
literal positioned descendant. Neither legality of seeds nor unit
determinant is an additional hypothesis. -/
theorem psc_all_positive_parent_descendants [Nat.AtLeastTwo AlphabetSize.card]
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hp : IsPrimitive σ) (hP : IsIrreduciblePisot σ β)
    (hl : IsPerronLength σ β ℓ)
    (i j : Letter) (z : Population) (hoverlap : PositiveParentOverlap ℓ i j z) :
    ∃ (n : ℕ) (e : PositionedLetter), e ∈ occurrences 0 (iterWord σ n [i]) ∧
      e ∈ occurrences ((pushPopulation σ)^[n] z) (iterWord σ n [j]) := by
  obtain ⟨C, hne, hC, hsmall⟩ := psc_native_small_cycle σ β ℓ hp hP hl
  exact exists_common_descendant_of_small_cycle σ β ℓ hP hl
    (psc_native_cycle_comparison σ β ℓ hP hl) C hne hC hsmall i j z hoverlap

end PaperLib.Pisot.Native

#print axioms PaperLib.Pisot.Native.psc_exists_small_cycle_from_regular_packets
#print axioms PaperLib.Pisot.Native.NativeTorusLift.psc_small_cycle_of_history
#print axioms PaperLib.Pisot.Native.psc_native_cycle_comparison
#print axioms PaperLib.Pisot.Native.psc_native_small_cycle
#print axioms PaperLib.Pisot.Native.psc_all_positive_parent_descendants
