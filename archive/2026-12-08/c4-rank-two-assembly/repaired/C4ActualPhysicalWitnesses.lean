/- Bind the two constructions to the actual raw-cut forward graph.
This module deliberately has the full geometric import boundary;
an isolated algebra/trace success is not a receipt for this module. -/
import C4ActualForwardBinding
import C4PhysicalPathSelection
import C4LengthCoordinates
import C4PhaseDetectionBinding
import C4GridRefinement

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Psc.C4ActualPhysicalWitnesses
open Function Set Matrix Polynomial
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerFixedPointHull Psc.PeriodicPartnerRealizationFinite
open Psc.PeriodicPartnerEventualCoincidence Psc.PeriodicPartnerLocalRealization
open Psc.CoincidenceRank
open Psc.C4ActualForwardBinding Psc.C4RawCutBinding Psc.C4StackBindingEndpoint
open Psc.C4ActualFlowPaths Psc.C4ActualBondPaths Psc.C4ActualAffineGraph
open Psc.C4AffineGraph Psc.C4CollarChainQuotient Psc.C4StackInverseLimit
open Psc.C4CollarChainBound Psc.C4StackRelation Psc.C4OrientedTrace
open Psc.C4PhysicalPathSelection Psc.C4LengthCoordinates
open Psc.C4ActualLegalCollars Psc.C4CollaredSpectrum Psc.C4DegreeOneBinding
open Psc.C4LengthGrid Psc.C4IntervalWords Psc.C4StackPathBinding
open Psc.C4GridRefinement Psc.C4GridSegments Psc.C4FiniteCutOrbit
open Psc.C4AffineCollarCharts Psc.C4AffineSegments Psc.C4AffineSubdivision Psc.C4AffinePieces
open Psc.C4ForwardRefinement
open Psc.C4PhaseDetectionBinding Psc.C4ActualEigenphases Psc.C4RankTwoAnchor
open Psc.H4CollarHull Psc.BDCohomology

variable {S : LengthSubst (Fin 3)} {P : PisotData S}
  {hR : Bijective (inflateH (S:=S))} {hβ : 1<S.β}
  {k : ℕ} {hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c k}
variable (A : RawCutBinding P hR hβ hprim)

/-- The ordinary collar agreement is enough for equality in the actual
chain quotient. There is no assumption that every stack-equivalent
pair agrees as ordinary patches. -/
theorem flow_congr_of_agree (T U : LocalHull S) (a b : ℝ)
    (h : Agree A.base.ε (PeriodicPartnerLocalTopology.translate S a T).toHull
       (PeriodicPartnerLocalTopology.translate S b U).toHull) :
    actualFlow A T a=actualFlow A U b :=
  congrArg (Quotient.mk (chainSetoid P hR A.base.ε)) (project_eq_iff.mpr h)

/-- The two seams of an actual three-tile occurrence are legal raw
seams, and the raw-cut refinement contains both of their origins. -/
theorem collar_vertices (c : ↥(LegalTriple S)) (T : LocalHull S) (a : ℝ)
    (h : Occurs S c.val T.toHull.1 a) :
    actualFlow A T a∈range (Subtype.val : A.base.graph.V→ChainCollar P hR A.base.ε) ∧
    actualFlow A T (a+S.ℓ (middle c.val))∈
      range (Subtype.val : A.base.graph.V→ChainCollar P hR A.base.ε) := by
  let b := a+S.ℓ (middle c.val)
  obtain ⟨hleft,hright⟩ := raw_seams_legal S h
  have hmid : (middle c.val,b-S.ℓ (middle c.val))∈T.toHull.1 := by
    convert h.2.1 using 2 <;> dsimp [b] <;> ring
  let l : ↥(ofSubst S).L := ⟨(c.val.1,middle c.val),hleft⟩
  let r : ↥(ofSubst S).L := ⟨(middle c.val,c.val.2.2),hright⟩
  have hu : (0:ℝ)∈Icc (-A.base.ε) A.base.ε := by
    constructor <;> linarith [A.base.positive]
  have hl := flow_seam P hR A.base.ε hβ hprim A.base.positive A.base.small
    T l (c:=a) h.1 h.2.1 hu
  have hr := flow_seam P hR A.base.ε hβ hprim A.base.positive A.base.small
    T r (c:=b) hmid h.2.2 hu
  rw [add_zero] at hl hr
  constructor
  · exact ⟨⟨quotientMark P hR A.base.ε hβ hprim (.inr l,0),A.rawVertices l⟩,hl.symm⟩
  · exact ⟨⟨quotientMark P hR A.base.ε hβ hprim (.inr r,0),A.rawVertices r⟩,hr.symm⟩

/-- Literal whole-tile traces now follow from the already constructed
actual edge traversal and the two raw seam vertices. -/
theorem whole_paths :
    ∃ q : ↥(LegalTriple S)→List A.base.graph.E,
      (∀ (c : ↥(LegalTriple S)) (T : LocalHull S) (a : ℝ),
        Occurs S c.val T.toHull.1 a →
        ∃ v w : A.base.graph.V,Trace A.base.graph.source A.base.graph.target
          Subtype.val A.base.graph.cell (actualFlow A T) a
          (a+S.ℓ (middle c.val)) v w (q c)) ∧
      ∀ c,((q c).map (edgeLength P hR A.base.ε hβ hprim)).sum=S.ℓ (middle c.val) := by
  apply Psc.C4PhysicalPathSelection.select S (actualFlow A) (edgeLength P hR A.base.ε hβ hprim)
    (ε:=A.base.ε) (fun a=>by linarith [A.base.positive,A.base.small a])
    (flow_congr_of_agree A) (collar_vertices A)
  intro T a b v w hab hv hw
  exact flow_path P hR A.base.ε hβ hprim A.base.positive A.base.small
    A.base.graph.binding T hab v w hv hw

/-- Explicit integral coordinates of each divided lattice length, using
the exact source-bound grid witness rather than a numerical fit. -/
theorem grid_witness (e : A.base.graph.E) :
    GridWitness S A.denominator (edgeLength P hR A.base.ε hβ hprim e) :=
  (actual_grid_iff S).mp (A.edgeGrid e)

/-- Both path and degree-one vector premises of the exact interval
theorem are constructed at the *same* forward subdivision. -/
theorem physical_witnesses (hi : Irreducible (wordMatrix S.σ).charpoly) :
    ∃ (q : ↥(LegalTriple S)→List A.base.graph.E) (v : A.base.graph.E→Fin 3→ℚ),
      (∀ (c : ↥(LegalTriple S)) (T : LocalHull S) (a : ℝ),
        Occurs S c.val T.toHull.1 a →
        ∃ x y : A.base.graph.V,Trace A.base.graph.source A.base.graph.target
          Subtype.val A.base.graph.cell (actualFlow A T) a
          (a+S.ℓ (middle c.val)) x y (q c)) ∧
      (∀ e,(((A.base.graph.pathMap A.base.small).word e).map v).sum=
        (wordMatrix S.σ)*ᵥ(v e)) ∧
      (∀ c,((q c).map v).sum=letterVec (middle c.val)) := by
  obtain ⟨q,hq,hlen⟩ := whole_paths A
  obtain ⟨v,_,hbond,hwhole⟩ := construct_vectors S
    (edgeLength P hR A.base.ε hβ hprim) (A.base.graph.pathMap A.base.small).word
    q (fun c=>middle c.val) hi A.denomPos (grid_witness A)
    (A.base.graph.pathMap_length A.base.small) hlen
  exact ⟨q,v,hq,hbond,hwhole⟩

variable (P hR hβ hprim)

/-- The actual specialization of the grid-refinement theorem. Retain
the earlier exact grid/finite-orbit geometric premises and construct
the full refined graph in one application; do not claim the entire
geometry replay has been completed by the isolated refinement audit. -/
theorem rawCutBinding_from_refinement (hno : ∀ ε>0, NoSmallDenseShift S ε) :
    Nonempty (RawCutBinding P hR hβ hprim) := by
  classical
  obtain ⟨d,ε,hd,hε,hg,hsmall⟩ := exists_grid_collar S
  have hn := hno (ε/2) (half_pos hε)
  obtain ⟨F,B,hFg⟩ := actual_grid_binding P hR ε hβ hprim hg hε hsmall hn
  let q := quotientMark P hR ε hβ hprim
  let f := chainBond P hR hβ hε.le
  let Z : Set (ChainCollar P hR ε) := range (fun p : ↥(ofSubst S).L=>q (.inr p,0))
  let Q₀ := (vertices (l:=lo ε) (r:=hi ε) (F:=F) q ∪
    edges (l:=lo ε) (r:=hi ε) (F:=F) q)∪ Z
  have hseed : ∀ y∈Q₀,∃ x : Mark S×ℝ, domain (lo ε) (hi ε) x ∧
      x.2∈grid S (2*d) ∧ q x=y := by
    intro y hy
    rcases hy with (⟨x,hx,rfl⟩|⟨p,rfl⟩)|⟨p,rfl⟩
    · exact ⟨x,cuts_valid _ _ _ B.presentation hx,double_mem (cuts_grid ε hg hFg hx),rfl⟩
    · let x := Piece.point (lo ε) (hi ε) F p (1/2)
      have ha := cuts_grid ε hg hFg p.property.2.1
      have hb := cuts_grid ε hg hFg p.property.2.2.1
      change Piece.start _ _ _ p∈grid S d at ha
      change Piece.finish _ _ _ p∈grid S d at hb
      have hm : x.2∈grid S (2*d) := by
        change Piece.start _ _ _ p+(Piece.finish _ _ _ p-Piece.start _ _ _ p)*(1/2)∈_
        convert half_mem (add_mem ha hb) using 1 <;> ring
      exact ⟨x,Piece.point_valid _ _ _ B.presentation p (by norm_num),hm,rfl⟩
    · exact ⟨(.inr p,0),⟨by change -ε≤0; linarith,by change 0≤ε; linarith⟩,zero_mem _,rfl⟩
  obtain ⟨F',B',hraw,hforward,hloop,hwidth,_⟩ := refine_with_grid B (grid S (2*d))
    f Z (finite_range _) (fun A hA=>double_mem (hFg A hA).1)
    (fun y hy=>by
      obtain ⟨⟨m,t⟩,_,ht,rfl⟩ := hseed y hy
      exact marked_orbit_finite P hR hβ hprim hε hsmall (by omega) m ht)
    (fun y hy n=>by
      obtain ⟨⟨m,t⟩,_,ht,hmy⟩ := hseed y hy
      obtain ⟨z,hz,hgz,hqz⟩ := orbit_grid_rep P hR hβ hprim ε hε hsmall m ht n
      refine ⟨z,hz,hgz,?_⟩
      change q z = f^[n] (q (m,t)) at hqz
      simpa only [hmy] using hqz)
  let G : ForwardGraph P hR ε hβ hprim hε := ⟨F',B',hforward,hloop⟩
  let A : ActualStackBinding P hR hβ hprim := ⟨ε,hε,hsmall,hn,G⟩
  refine ⟨⟨A,2*d,by omega,?_,?_⟩⟩
  · intro p
    exact hraw (mem_range_self p)
  · intro e
    exact hwidth e

include hβ hprim in
/-- Full actual interval certificate construction with no externally
supplied path or degree-one vectors. The no-small-dense-shift input
and the full raw-cut and stationary-injection replays remain explicit. -/
theorem actual_interval_of_noSmall (hno : ∀ ε>0,NoSmallDenseShift S ε)
    (hi : Irreducible (wordMatrix S.σ).charpoly)
    (hn : 1< |(wordMatrix S.σ).det|)
    {T U : LocalHull S} (h : StackRel P hR T U)
    {a b : ℝ} (hab : a<b) {u w : List (Fin 3)}
    (hu : Reads T.toHull a b u) (hw : Reads U.toHull a b w) :
    Nonempty (IntervalCertificate u w) := by
  obtain ⟨A⟩ := rawCutBinding_from_refinement P hR hβ hprim hno
  obtain ⟨q,v,hq,hbond,hwhole⟩ := physical_witnesses A hi
  exact actual_interval_certificate A q hq v hbond hwhole hi hn h hab hu hw

include hβ hprim in
/-- The named phase-detection interface supplies the no-small-shift
input at rank two. The prior independent general theorem and its
actual hull specialization remain a separate source-replay gate. -/
theorem stable_unique_of_construction
    (hi : Irreducible (wordMatrix S.σ).charpoly)
    (hn : 1< |(wordMatrix S.σ).det|)
    (hrank : @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 2)
    (T₀ : LocalHull S) (hdetect : EigenphaseDetectsRP S) :
    UniquePartner (StableRel P hR) := by
  have hi' : Irreducible (incidenceQ S).charpoly := hi
  have hno : ∀ ε>0,NoSmallDenseShift S ε := fun _ hε=>
    noSmallDenseShift_rankTwo_of_detection P hR hβ hi' hprim hrank T₀ hdetect hε
  apply stable_unique_of_stack_paths hR P hβ hprim hrank
  intro T U hf hd a b hab u v hu hv
  let X : LocalHull S := ⟨T⟩
  let Y : LocalHull S := ⟨U⟩
  have h : StackRel P hR X Y := ⟨hf,hd⟩
  exact actual_interval_of_noSmall P hR hβ hprim hno hi hn h hab hu hv

end Psc.C4ActualPhysicalWitnesses
