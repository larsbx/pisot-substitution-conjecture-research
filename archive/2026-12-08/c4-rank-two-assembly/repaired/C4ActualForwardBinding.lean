/- Source specialization of the finite/hull interval theorem to the
actual forward chain quotient. Full geometric replay is a separate gate. -/
import C4HullIntervalTheorem
import C4RawCutBinding
import C4IntervalWords

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Psc.C4ActualForwardBinding
open Function Set Module Matrix
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.PeriodicPartnerEvenTails Psc.PeriodicPartnerFixedPointHull
open Psc.C4RawCutBinding Psc.C4StackBindingEndpoint
open Psc.C4ActualBondPaths Psc.C4ActualFlowPaths Psc.C4AffineGraph
open Psc.C4AffineCollarCharts Psc.C4StackRelation Psc.C4StackInverseLimit
open Psc.C4CollarStackLink Psc.C4CollarChainQuotient Psc.C4OrientedTrace
open Psc.C4ActualLegalCollars Psc.C4CollaredSpectrum Psc.C4DegreeOneBinding
open Psc.C4HullIntervalTheorem Psc.C4GraphSpectralTransfer
open Psc.H4Cech Psc.H4OpenStars Psc.BDCohomology Psc.GraphCohomology
open Psc.C4IntervalWords Psc.C4StackPathBinding Psc.C4ActualEigenphases

/-- Both stationary actions act on the actual stage inclusions by
the same finite operator. -/
theorem shift_stationMap {U : Type*} [AddCommGroup U] [Module ℚ U]
    (B : End ℚ U) :
    Psc.C4GraphSpectralTransfer.shift B=stationMap B B B (fun _=>rfl) := by
  apply LinearMap.ext
  intro z
  obtain ⟨n,x,rfl⟩ := Module.DirectLimit.exists_of z
  change Psc.C4GraphSpectralTransfer.shift B (stage B n x) =
    stationMap B B B (fun _=>rfl)
      (Module.DirectLimit.of ℚ ℕ (fun _=>U) (stationaryStep B) n x)
  rw [shift_stage,stationMap_of]
  rfl

variable {S : LengthSubst (Fin 3)} {P : PisotData S}
  {hR : Bijective (inflateH (S:=S))} {hβ : 1<S.β}
  {k : ℕ} {hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c k}
variable (A : RawCutBinding P hR hβ hprim)

noncomputable local instance : Fintype A.base.graph.V := A.base.graph.vertexFintype
noncomputable local instance : Fintype A.base.graph.E := A.base.graph.edgeFintype
noncomputable local instance : DecidableEq A.base.graph.E := Classical.decEq _

noncomputable abbrev actualFlow := flow P hR A.base.ε

/-- Actual inflation transports the translated chain projection at
the corresponding expanded real coordinate. -/
theorem actual_flow_bond (T : LocalHull S) (x : ℝ) :
    actualFlow A (PeriodicPartnerLocalTopology.inflate S T) (S.β*x)=
      chainBond P hR hβ A.base.positive.le (actualFlow A T x) := by
  change chainProject P hR A.base.ε
    (PeriodicPartnerLocalTopology.translate S (S.β*x) (PeriodicPartnerLocalTopology.inflate S T))=
    chainBond P hR hβ A.base.positive.le
      (chainProject P hR A.base.ε (PeriodicPartnerLocalTopology.translate S x T))
  rw [chainProject_bond P hR hβ A.base.positive.le]
  apply congrArg (chainProject P hR A.base.ε)
  exact (LocalHull.ext (inflateH_translate x T.toHull)).symm

/-- No abstract stack map is chosen: the actual forward graph,
actual stationary injection and physical whole-tile traces supply it.
The remaining input is the literal whole-tile/rational-coordinate
construction of the earlier raw-cut candidate. -/
noncomputable def forwardBinding
    (q : ↥(LegalTriple S)→List A.base.graph.E)
    (hq : ∀ (c : ↥(LegalTriple S)) (T : LocalHull S) (a : ℝ),
      Occurs S c.val T.toHull.1 a →
      ∃ v w : A.base.graph.V,
        Trace A.base.graph.source A.base.graph.target Subtype.val A.base.graph.cell
          (actualFlow A T) a (a+S.ℓ (middle c.val)) v w (q c))
    (v : A.base.graph.E→Fin 3→ℚ)
    (hv : ∀ e,(((A.base.graph.pathMap A.base.small).word e).map v).sum=
      (wordMatrix S.σ)*ᵥ(v e))
    (hw : ∀ c,((q c).map v).sum=letterVec (middle c.val)) :
    Psc.C4HullIntervalTheorem.Binding (K:=ChainCollar P hR A.base.ε) S (A.base.graph.pathMap A.base.small) := by
  refine {
    point := Subtype.val
    cell := A.base.graph.cell
    flow := actualFlow A
    left := fun _=>rfl
    right := fun _=>rfl
    point_inj := Subtype.val_injective
    interior := ?_
    midpoint := ?_
    q := q
    qTrace := hq
    bond := chainBond P hR hβ A.base.positive.le
    edgeBond := A.base.graph.bondTrace
    vertexBond := fun _=>rfl
    edgeParam := ?_
    edgeTrace := A.base.graph.pathMap_trace A.base.small
    flowBond := actual_flow_bond A
    vectors := v
    vectorBond := hv
    vectorWhole := hw
    bd := ofSubst S
    sameRaw := rfl
    toBD := A.base.toBD
    toBD_inj := A.base.toBD_injective
    toBD_bond := ?_ }
  · intro e u hu₀ hu₁ hmem
    obtain ⟨w,hw'⟩ := hmem
    apply interior_not_vertex _ A.base.graph.binding e ⟨hu₀,hu₁⟩
    change A.base.graph.cell e u ∈ _
    rw [← hw']
    exact w.property
  · intro e f hef
    apply Subtype.ext
    exact (representative_mid _ e).symm.trans (hef.trans (representative_mid _ f))
  · intro e u
    change chainBond P hR hβ A.base.positive.le
      (A.base.graph.cell e ⟨Psc.H4CellularGeometry.clamp (u:ℝ),_⟩)=_
    have he : Psc.H4CellularGeometry.clamp (u:ℝ)=(u:ℝ) := by
      simp [Psc.H4CellularGeometry.clamp,min_eq_right u.property.2,max_eq_right u.property.1]
    congr 2
    exact Subtype.ext he
  · intro x
    rw [shift_stationMap,shift_stationMap]
    exact A.base.toBD_equivariant x

/-- The actual stack equivalence gives pointwise equality of physical
chain-quotient flow, including transient flaps. -/
theorem actual_stack_flow {T U : LocalHull S} (h : StackRel P hR T U) (x : ℝ) :
    actualFlow A T x=actualFlow A U x := by
  let T' := PeriodicPartnerLocalTopology.translate S x T
  let U' := PeriodicPartnerLocalTopology.translate S x U
  have h' : StackRel P hR T' U' := stack_translate P hR hβ x h
  change chainProject P hR A.base.ε T'=chainProject P hR A.base.ε U'
  exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨T',U',h',rfl,rfl⟩)

/-- Positive literal reads have their actual two bounding tile witnesses.
Nothing is inferred merely from a Parikh vector. -/
theorem bound_read {T : LocalHull S} {a b : ℝ} {w : List (Fin 3)}
    (hab : a<b) (h : Reads T.toHull a b w) :
    BoundedRead S T a b w := by
  have hn : w≠[] := by
    intro he
    have hh := h.1
    rw [he] at hh
    simp at hh
    exact hab.ne hh
  refine ⟨h.1,h.2,?_,?_⟩
  · obtain ⟨c,u,he⟩ := List.exists_cons_of_ne_nil hn
    have hc : (c,a)∈T.toHull.1 := h.2 _ (by rw [he];simp [place])
    exact endsAt_of_startsAt_finite (T:=T.toHull) (b:=c) hc
  · have hl := h.2 _ (S.place_last hn a)
    obtain ⟨r,hr⟩ := start_after T.toHull.2.1 hl
    refine ⟨r,?_⟩
    change (r,a+(w.map S.ℓ).sum-S.ℓ (w.getLast hn)+S.ℓ (w.getLast hn))∈T.toHull.1 at hr
    rwa [sub_add_cancel,h.1] at hr

/-- The actual IntervalCertificate consumer, under the explicit
whole-tile and degree-one construction at this refined graph. -/
theorem actual_interval_certificate
    (q : ↥(LegalTriple S)→List A.base.graph.E)
    (hq : ∀ (c : ↥(LegalTriple S)) (T : LocalHull S) (a : ℝ),
      Occurs S c.val T.toHull.1 a →
      ∃ v w : A.base.graph.V,Trace A.base.graph.source A.base.graph.target
        Subtype.val A.base.graph.cell (actualFlow A T) a
        (a+S.ℓ (middle c.val)) v w (q c))
    (v : A.base.graph.E→Fin 3→ℚ)
    (hv : ∀ e,(((A.base.graph.pathMap A.base.small).word e).map v).sum=
      (wordMatrix S.σ)*ᵥ(v e))
    (hw : ∀ c,((q c).map v).sum=letterVec (middle c.val))
    (hi : Irreducible (wordMatrix S.σ).charpoly)
    (hn : 1< |(wordMatrix S.σ).det|)
    {T U : LocalHull S} (h : StackRel P hR T U)
    {a b : ℝ} (hab : a<b) {u w : List (Fin 3)}
    (hu : Reads T.toHull a b u) (hr : Reads U.toHull a b w) :
    Nonempty (IntervalCertificate u w) := by
  exact interval_certificate (forwardBinding A q hq v hv hw) hβ hi hn hab
    (bound_read hab hu) (bound_read hab hr) (fun x _=>actual_stack_flow A h x)

end Psc.C4ActualForwardBinding
