/- A reusable exact forward subdivision by extra quotient points.
This factors the finite affine part of the actual raw-cut construction:
the source only needs to establish the grid and finite orbit witnesses. -/
import C4StackBondingClosure

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Psc.C4GridRefinement
open Function Set Topology
open Psc.C4AffineSegments Psc.C4AffineSubdivision Psc.C4AffinePieces
open Psc.C4AffineGraph Psc.C4ForwardRefinement

variable {M K : Type*} [Finite M] [TopologicalSpace K]
variable {l r : M→ℝ} {F : Set (Segment M)} {q : M×ℝ→K}
variable (B : Binding (l:=l) (r:=r) (F:=F) q)
variable (G : AddSubgroup ℝ)
include B

/-- One divided-length representative of a quotient point is enough
only because every actual relation segment has a grid offset.
The conclusion covers every valid marked representative, not merely
the representative selected at each orbit step. -/
theorem all_pullback_grid {Q : Set K}
    (hoff : ∀ a∈F,a.offset∈G)
    (hrep : ∀ y∈Q,∃ x : M×ℝ,domain l r x ∧ x.2∈G ∧ q x=y) :
    ∀ x∈extraCuts l r q Q,x.2∈G := by
  rintro x ⟨hx,hqx⟩
  obtain ⟨z,hz,hzg,hqz⟩ := hrep (q x) hqx
  obtain ⟨A,hA,hzx⟩ := (B.exact z x).mpr ⟨hz,hx,hqz⟩
  rw [hzx.2.2.2]
  exact add_mem hzg (hoff A hA)

/-- Adjoin any finite set of extra quotient seed points and close all
old vertices, old edge midpoints and extra seeds under forward
inflation. Preserve the entire original equivalence relation.
Under the exact finite-orbit and fixed-grid premises, every edge of
the resulting loop-free graph has width in that same subgroup. -/
theorem refine_with_grid (f : K→K) (Z : Set K) (hZ : Z.Finite)
    (hoff : ∀ a∈F,a.offset∈G)
    (hfin : ∀ y∈(vertices (l:=l) (r:=r) (F:=F) q ∪
        edges (l:=l) (r:=r) (F:=F) q)∪Z,
      (range (fun n : ℕ=>f^[n] y)).Finite)
    (hgrid : ∀ y∈(vertices (l:=l) (r:=r) (F:=F) q ∪
        edges (l:=l) (r:=r) (F:=F) q)∪Z,∀ n : ℕ,
      ∃ x : M×ℝ,domain l r x ∧ x.2∈G ∧ q x=f^[n] y) :
    ∃ F' : Set (Segment M),
      Binding (l:=l) (r:=r) (F:=F') q ∧
      Z⊆vertices (l:=l) (r:=r) (F:=F') q ∧
      MapsTo f (vertices (l:=l) (r:=r) (F:=F') q)
        (vertices (l:=l) (r:=r) (F:=F') q) ∧
      (∀ e : Edge (l:=l) (r:=r) (F:=F') q,src q e≠tgt q e) ∧
      (∀ e : Edge (l:=l) (r:=r) (F:=F') q,
        Piece.length l r F' (representative q e)∈G) ∧
      (∀ x y,R F' x y ↔ R F x y) := by
  let Q₀ := (vertices (l:=l) (r:=r) (F:=F) q ∪
    edges (l:=l) (r:=r) (F:=F) q)∪Z
  let Q := orbitClosure Q₀ f
  have hQ₀ : Q₀.Finite := ((vertices_finite q B).union (edges_finite q B)).union hZ
  have hQ : Q.Finite := orbitClosure_finite hQ₀ hfin
  have hV : vertices (l:=l) (r:=r) (F:=F) q⊆Q :=
    (subset_union_left.trans subset_union_left).trans (subset_orbitClosure Q₀ f)
  have hM : edges (l:=l) (r:=r) (F:=F) q⊆Q :=
    (subset_union_right.trans subset_union_left).trans (subset_orbitClosure Q₀ f)
  have hZQ : Z⊆Q := subset_union_right.trans (subset_orbitClosure Q₀ f)
  let X := extraCuts l r q Q
  have hX : ∀ x∈X,x.2∈G := by
    apply all_pullback_grid B G hoff
    intro y hy
    obtain ⟨z,hz,n,rfl⟩ := mem_iUnion₂.mp hy
    exact hgrid z hz n
  have hvalid : X⊆{x | domain l r x} := fun _ hx=>hx.1
  refine ⟨augment F X,augmentedBinding B (extraCuts_finite B hQ) hvalid,
    ?_,?_,augmented_no_loop B hV hM,?_,augment_rel B hvalid⟩
  · rw [augmented_vertices B hV]
    exact hZQ
  · rw [augmented_vertices B hV]
    exact orbitClosure_forward Q₀ f
  · intro e
    let p := representative q e
    have ha := p.property.2.1
    have hb := p.property.2.2.1
    change _∈cuts l r (augment F X) at ha hb
    rw [augmented_cuts B hV] at ha hb
    exact sub_mem (hX _ hb) (hX _ ha)

end Psc.C4GridRefinement
