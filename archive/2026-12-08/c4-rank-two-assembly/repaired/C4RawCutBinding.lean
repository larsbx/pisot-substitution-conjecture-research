/- Strengthen the actual stack subdivision by every raw seam origin,
   preserving a common rational-length grid at every newly inserted cut. -/
import C4StackBondingClosure
import C4CommonCutWords

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Psc.C4RawCutBinding
open Function Set Matrix
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerRealizationFinite
open Psc.PeriodicPartnerLocalRealization Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerFixedPointHull
open Psc.C4LengthGrid Psc.C4MeyerExactBridge Psc.C4FiniteCutOrbit
open Psc.C4AffineCollarCharts Psc.C4AffineSegments Psc.C4AffinePieces
open Psc.C4AffineSubdivision Psc.C4AffineGraph Psc.C4ActualAffineGraph
open Psc.C4GridSegments Psc.C4ForwardRefinement
open Psc.PeriodicPartnerProximal Psc.C4AffineChains Psc.C4ChainFibreBinding
open Psc.C4StackInverseLimit Psc.C4CollarChainQuotient Psc.C4CollarChainBound
open Psc.H4CollarHull Psc.H4GraphRealization Psc.BDCohomology
open Psc.C4ActualBondPaths Psc.C4ActualFlowPaths Psc.C4StackBindingEndpoint

variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S:=S))) (hβ : 1<S.β)
variable {e : ℕ} (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)

theorem grid_pow {d : ℕ} {x : ℝ} (hx : x∈grid S d) (n : ℕ) :
    S.β^n*x∈grid S d := by
  obtain ⟨v,hv,h⟩ := hx
  refine ⟨(mat S)^n *ᵥ v,pow_mulVec_mem_lattice S hv n,?_⟩
  rw [dot_pow,h]
  ring

include P hR hβ in
/-- The same-denominator grid is preserved by the actual origin
coordinates in the finite cut-orbit proof. Unlike finite-orbit size,
this statement needs no numerical bound on the orbit. -/
theorem origin_orbit_grid (T : S.Hull) (hT : ∃ a,(a,0)∈T.1)
    {d : ℕ} {t : ℝ} (ht : t∈grid S d) (n : ℕ) :
    (origin (LengthSubst.translate (S.β^n*t) (inflateH^[n] T))).2∈grid S d := by
  obtain ⟨K,hK⟩ := exists_realVec_bound P hR
  let A := inflateH^[n] T
  let b := S.β^n*t
  let z := tileAt A b
  have hz := tileAt_spec A b
  obtain ⟨a,ha⟩ := start_survives T hT n
  obtain ⟨v,hv,hvℓ,_⟩ := start_displacement_lattice P hR hβ K hK ha hz.1
  have hstart : z.2∈grid S 1 := ⟨v,hv,by simpa using hvℓ⟩
  have horg : origin (LengthSubst.translate b A)=(z.1,z.2-b) := by
    apply tileAt_eq
    · change (z.1,z.2-b+b)∈A.1
      convert hz.1 using 2 <;> ring
    · change z.2-b≤0 ∧ 0<z.2-b+S.ℓ z.1
      exact ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩
  change (origin (LengthSubst.translate b A)).2∈grid S d
  rw [horg]
  exact sub_mem (grid_scale (d:=d) hstart) (grid_pow ht n)

variable (ε : ℝ) (hε : 0<ε) (hsmall : ∀ a,2*ε<S.ℓ a)

include hsmall in
/-- Every forward image of a valid grid point has a valid marked
representative in the same grid. Equality is the actual chain quotient. -/
theorem orbit_grid_rep {d : ℕ} (m : Mark S) {t : ℝ} (ht : t∈grid S d)
    (n : ℕ) :
    ∃ x : Mark S×ℝ, domain (lo ε) (hi ε) x ∧ x.2∈grid S d ∧
      quotientMark P hR ε hβ hprim x =
      (chainBond P hR hβ hε.le)^[n] (quotientMark P hR ε hβ hprim (m,t)) := by
  let A := (markAnchor hβ hprim m).toHull
  let T : LocalHull S := ⟨LengthSubst.translate (S.β^n*t) (inflateH^[n] A)⟩
  have hn : (chainBond P hR hβ hε.le)^[n] (quotientMark P hR ε hβ hprim (m,t)) =
      chainProject P hR ε T := by
    change (chainBond P hR hβ hε.le)^[n] (chainProject P hR ε
      ⟨LengthSubst.translate t A⟩)=_
    rw [iterate_chainProject,inflateH_iterate_translate]
  obtain ⟨⟨k,u⟩,hu,he⟩ := mark_cover ε hβ hprim hε hsmall (project S ε T)
  have ho := origin_eq_of_positive_agree hε (project_eq_iff.mp he)
  obtain ⟨c,hc,hcu⟩ := markOrigin_offset ε hβ hprim hε hsmall k hu
  have hor := origin_orbit_grid P hR hβ A (mark_start hβ hprim m) ht n
  change (origin T.toHull).2∈grid S d at hor
  rw [ho] at hcu
  have hc' : c∈grid S d := grid_scale (correction_mem (S:=S) hc)
  have hg := neg_mem (add_mem hor hc')
  have heq : -((origin T.toHull).2+c)=u := by linarith
  rw [heq] at hg
  refine ⟨(k,u),hu,hg,?_⟩
  rw [hn]
  exact congrArg (Quotient.mk (chainSetoid P hR ε)) he

/-- A source-bound stack graph retaining both the refined geometry
and the rational-length witnesses needed for degree one. -/
structure RawCutBinding where
  base : ActualStackBinding P hR hβ hprim
  denominator : ℕ
  denomPos : 0<denominator
  rawVertices : ∀ p : ↥(ofSubst S).L,
    quotientMark P hR base.ε hβ hprim (.inr p,0)∈
      vertices (l:=lo base.ε) (r:=hi base.ε) (F:=base.graph.F)
        (quotientMark P hR base.ε hβ hprim)
  edgeGrid : ∀ f : base.graph.E,
    edgeLength P hR base.ε hβ hprim f∈grid S denominator

/-- Extend the checked forward subdivision with the raw seam origins.
All preimages are inserted, and the original affine relation remains
unchanged. Edge lengths stay in one fixed divided lattice module. -/
theorem rawCutBinding_exists (hno : ∀ ε>0, NoSmallDenseShift S ε) :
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
  let Q := orbitClosure Q₀ f
  have hQ₀ : Q₀.Finite := ((vertices_finite q B).union (edges_finite q B)).union (finite_range _)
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
  have hQ : Q.Finite := by
    apply orbitClosure_finite hQ₀
    intro y hy
    obtain ⟨⟨m,t⟩,_,ht,rfl⟩ := hseed y hy
    exact marked_orbit_finite P hR hβ hprim hε hsmall (by omega) m ht
  have hv : vertices (l:=lo ε) (r:=hi ε) (F:=F) q⊆Q :=
    (subset_union_left.trans subset_union_left).trans (subset_orbitClosure Q₀ f)
  have he : edges (l:=lo ε) (r:=hi ε) (F:=F) q⊆Q :=
    (subset_union_right.trans subset_union_left).trans (subset_orbitClosure Q₀ f)
  let X := extraCuts (lo ε) (hi ε) q Q
  have hX : ∀ x∈X,x.2∈grid S (2*d) := by
    rintro x ⟨hx,hqx⟩
    obtain ⟨y,hy,n,hyn⟩ := mem_iUnion₂.mp hqx
    obtain ⟨⟨m,t⟩,_,ht,hmy⟩ := hseed y hy
    obtain ⟨z,hz,hgz,hqz⟩ := orbit_grid_rep P hR hβ hprim ε hε hsmall m ht n
    change q z = f^[n] (q (m,t)) at hqz
    change f^[n] y = q x at hyn
    rw [hmy,hyn] at hqz
    have hr := (B.exact z x).mpr ⟨hz,hx,hqz⟩
    obtain ⟨A,hA,hr⟩ := hr
    rw [hr.2.2.2]
    exact add_mem hgz (double_mem (hFg A hA).1)
  let G : ForwardGraph P hR ε hβ hprim hε :=
    ⟨augment F X,augmentedBinding B (extraCuts_finite B hQ) (fun _ hx=>hx.1),
      by rw [augmented_vertices B hv]; exact orbitClosure_forward Q₀ f,
      augmented_no_loop B hv he⟩
  let A : ActualStackBinding P hR hβ hprim := ⟨ε,hε,hsmall,hn,G⟩
  refine ⟨⟨A,2*d,by omega,?_,?_⟩⟩
  · intro p
    change q (.inr p,0)∈vertices (l:=lo ε) (r:=hi ε) (F:=augment F X) q
    rw [augmented_vertices B hv]
    exact subset_orbitClosure Q₀ f (Or.inr (mem_range_self p))
  · intro edge
    let p := representative q edge
    have ha := p.property.2.1
    have hb := p.property.2.2.1
    change _∈cuts (lo ε) (hi ε) (augment F X) at ha hb
    rw [augmented_cuts B hv] at ha hb
    exact sub_mem (hX _ hb) (hX _ ha)

end Psc.C4RawCutBinding
