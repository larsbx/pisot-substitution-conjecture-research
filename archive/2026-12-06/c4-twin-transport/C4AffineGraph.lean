import C4AffinePieces

namespace Psc.C4AffineGraph
open Function Set Topology
open Psc.C4AffineSegments Psc.C4AffineSubdivision Psc.C4AffinePieces
variable {M K : Type*} [Finite M] [TopologicalSpace K]
variable {l r : M→ℝ} {F : Set (Segment M)}
variable (q : M×ℝ→K)

structure Binding (q : M×ℝ→K) : Prop where
  presentation : Presentation l r F
  finite : F.Finite
  exact : ∀ x y, R F x y ↔ domain l r x ∧ domain l r y ∧ q x=q y
  cover : ∀ k : K, ∃ x, domain l r x ∧ q x=k
  continuous_chart : ∀ m : M, Continuous (fun t : ℝ => q (m,t))

def vertices : Set K := q '' cuts l r F
def edges : Set K := range (fun p : Piece l r F => q (Piece.point l r F p (1/2)))

abbrev Vertex := ↥(vertices (l:=l) (r:=r) (F:=F) q)
abbrev Edge := ↥(edges (l:=l) (r:=r) (F:=F) q)

theorem vertices_finite (B : Binding (l:=l) (r:=r) (F:=F) q) :
    (vertices (l:=l) (r:=r) (F:=F) q).Finite :=
  (cuts_finite l r F B.finite).image q

theorem edges_finite (B : Binding (l:=l) (r:=r) (F:=F) q) :
    (edges (l:=l) (r:=r) (F:=F) q).Finite := by
  letI : Finite (Piece l r F) := Piece.finitePieces l r F B.finite
  exact finite_range _

noncomputable def representative (e : Edge (l:=l) (r:=r) (F:=F) q) : Piece l r F :=
  e.property.choose

theorem representative_mid (e : Edge (l:=l) (r:=r) (F:=F) q) :
    q (Piece.point l r F (representative q e) (1/2))=e.val :=
  e.property.choose_spec

noncomputable def src (e : Edge (l:=l) (r:=r) (F:=F) q) : Vertex (l:=l) (r:=r) (F:=F) q :=
  ⟨q (Piece.point l r F (representative q e) 0),
    ⟨_,by rw [Piece.point_zero]; exact (representative q e).property.2.1,rfl⟩⟩

noncomputable def tgt (e : Edge (l:=l) (r:=r) (F:=F) q) : Vertex (l:=l) (r:=r) (F:=F) q :=
  ⟨q (Piece.point l r F (representative q e) 1),
    ⟨_,by rw [Piece.point_one]; exact (representative q e).property.2.2.1,rfl⟩⟩

abbrev I := Icc (0:ℝ) 1
abbrev J := Ioo (0:ℝ) 1
abbrev Cells := Σ _ : Edge (l:=l) (r:=r) (F:=F) q,I

noncomputable def cellMap (c : Cells (l:=l) (r:=r) (F:=F) q) : K :=
  q (Piece.point l r F (representative q c.1) c.2)

/-- Any original piece has the same parametrized quotient path as
its selected midpoint representative, at both endpoints as well. -/
theorem representative_path (B : Binding (l:=l) (r:=r) (F:=F) q)
    (p : Piece l r F) (e : Edge (l:=l) (r:=r) (F:=F) q)
    (hm : q (Piece.point l r F p (1/2))=e.val)
    (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
    q (Piece.point l r F p u)=q (Piece.point l r F (representative q e) u) := by
  have hh := (B.exact _ _).mpr ⟨Piece.point_valid l r F B.presentation p (by norm_num),
    Piece.point_valid l r F B.presentation (representative q e) (by norm_num),
    hm.trans (representative_mid q e).symm⟩
  exact ((B.exact _ _).mp
    ((Piece.related_parameter l r F B.presentation p (representative q e)
      (by norm_num) (by norm_num) hh).2.2 u hu)).2.2

theorem cellMap_surjective (B : Binding (l:=l) (r:=r) (F:=F) q) :
    Surjective (cellMap (l:=l) (r:=r) (F:=F) q) := by
  intro k
  obtain ⟨x,hx,hq⟩ := B.cover k
  obtain ⟨p,u,hu,he⟩ := Piece.piece_cover l r F B.finite B.presentation x hx
  let e : Edge (l:=l) (r:=r) (F:=F) q := ⟨q (Piece.point l r F p (1/2)),mem_range_self p⟩
  refine ⟨⟨e,⟨u,hu⟩⟩,?_⟩
  change q (Piece.point l r F (representative q e) u)=k
  rw [← representative_path q B p e rfl u hu,he,hq]

theorem cellMap_continuous (B : Binding (l:=l) (r:=r) (F:=F) q) :
    Continuous (cellMap (l:=l) (r:=r) (F:=F) q) := by
  apply continuous_sigma
  intro e
  change Continuous (fun u : I => q (Piece.mark l r F (representative q e),
    Piece.start l r F (representative q e)+Piece.length l r F (representative q e)*(u:ℝ)))
  exact (B.continuous_chart _).comp (continuous_const.add
    (continuous_const.mul continuous_subtype_val))

theorem interior_not_vertex (B : Binding (l:=l) (r:=r) (F:=F) q)
    (e : Edge (l:=l) (r:=r) (F:=F) q) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    q (Piece.point l r F (representative q e) u)∉vertices (l:=l) (r:=r) (F:=F) q := by
  rintro ⟨x,hx,he⟩
  have hrel := (B.exact _ _).mpr ⟨cuts_valid l r F B.presentation hx,
    Piece.point_valid l r F B.presentation (representative q e) ⟨hu.1.le,hu.2.le⟩,he⟩
  exact Piece.point_notcut l r F (representative q e) hu
    ((cut_saturated l r F B.presentation hrel).mp hx)

theorem interiors_eq (B : Binding (l:=l) (r:=r) (F:=F) q)
    (e f : Edge (l:=l) (r:=r) (F:=F) q) {u v : ℝ}
    (hu : u∈Ioo (0:ℝ) 1) (hv : v∈Ioo (0:ℝ) 1)
    (he : q (Piece.point l r F (representative q e) u)=
          q (Piece.point l r F (representative q f) v)) :
    e=f ∧ u=v := by
  have hrel := (B.exact _ _).mpr ⟨Piece.point_valid l r F B.presentation (representative q e) ⟨hu.1.le,hu.2.le⟩,
    Piece.point_valid l r F B.presentation (representative q f) ⟨hv.1.le,hv.2.le⟩,he⟩
  obtain ⟨hparam,hlen,hall⟩ := Piece.related_parameter l r F B.presentation
    (representative q e) (representative q f) hu hv hrel
  have hm := ((B.exact _ _).mp (hall (1/2) (by norm_num))).2.2
  rw [representative_mid q e,representative_mid q f] at hm
  exact ⟨Subtype.ext hm,hparam⟩

abbrev Key := Vertex (l:=l) (r:=r) (F:=F) q ⊕ (Edge (l:=l) (r:=r) (F:=F) q×J)

noncomputable def key (c : Cells (l:=l) (r:=r) (F:=F) q) :
    Key (l:=l) (r:=r) (F:=F) q := by
  classical
  exact if h : (c.2:ℝ)=0 then .inl (src q c.1)
    else if h' : (c.2:ℝ)=1 then .inl (tgt q c.1)
    else .inr (c.1,⟨c.2,lt_of_le_of_ne c.2.2.1 (Ne.symm h),lt_of_le_of_ne c.2.2.2 h'⟩)

noncomputable def keyValue : Key (l:=l) (r:=r) (F:=F) q→K
  | .inl v => v.val
  | .inr (e,u) => q (Piece.point l r F (representative q e) u)

theorem keyValue_injective (B : Binding (l:=l) (r:=r) (F:=F) q) :
    Injective (keyValue (l:=l) (r:=r) (F:=F) q) := by
  rintro (v|⟨e,u⟩) (w|⟨f,v'⟩) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · change v.val=q (Piece.point l r F (representative q f) v') at h
    exact False.elim (interior_not_vertex q B f v'.property (h ▸ v.property))
  · change q (Piece.point l r F (representative q e) u)=w.val at h
    exact False.elim (interior_not_vertex q B e u.property (h.symm ▸ w.property))
  · obtain ⟨he,hp⟩ := interiors_eq q B e f u.property v'.property h
    exact congrArg Sum.inr (Prod.ext he (Subtype.ext hp))

theorem keyValue_key (c : Cells (l:=l) (r:=r) (F:=F) q) :
    keyValue q (key q c)=cellMap q c := by
  classical
  unfold key
  split_ifs with h0 h1
  · change q (Piece.point l r F (representative q c.1) 0)=q (Piece.point l r F (representative q c.1) c.2)
    rw [h0]
  · change q (Piece.point l r F (representative q c.1) 1)=q (Piece.point l r F (representative q c.1) c.2)
    rw [h1]
  · rfl

/-- The actual graph identification is exactly endpoint gluing and
equal coordinates of equal edge classes. Parallel edges remain distinct. -/
theorem exact_gluing (B : Binding (l:=l) (r:=r) (F:=F) q)
    (c d : Cells (l:=l) (r:=r) (F:=F) q) :
    cellMap q c=cellMap q d ↔ key q c=key q d := by
  rw [← keyValue_key q c,← keyValue_key q d]
  exact (keyValue_injective q B).eq_iff

theorem vertex_incident (B : Binding (l:=l) (r:=r) (F:=F) q)
    (v : Vertex (l:=l) (r:=r) (F:=F) q) :
    ∃ e : Edge (l:=l) (r:=r) (F:=F) q, src q e=v ∨ tgt q e=v := by
  obtain ⟨⟨m,t⟩,hx,hq⟩ := v.property
  obtain ⟨p,hp|hp⟩ := Piece.cut_incident l r F B.finite B.presentation hx
  · let e : Edge (l:=l) (r:=r) (F:=F) q := ⟨q (Piece.point l r F p (1/2)),mem_range_self p⟩
    refine ⟨e,Or.inl (Subtype.ext ?_)⟩
    change q (Piece.point l r F (representative q e) 0)=v.val
    rw [← representative_path q B p e rfl 0 (by simp),hp,hq]
  · let e : Edge (l:=l) (r:=r) (F:=F) q := ⟨q (Piece.point l r F p (1/2)),mem_range_self p⟩
    refine ⟨e,Or.inr (Subtype.ext ?_)⟩
    change q (Piece.point l r F (representative q e) 1)=v.val
    rw [← representative_path q B p e rfl 1 (by simp),hp,hq]

abbrev RealizedGraph := Quotient (Setoid.ker (key (l:=l) (r:=r) (F:=F) q))

/-- Compact finite-interval presentation of the actual target.
Loops are retained, not silently deleted; midpoint subdivision can
later convert them to the loop-free open-star presentation. -/
noncomputable def graphHomeomorph [T2Space K] (B : Binding (l:=l) (r:=r) (F:=F) q) :
    RealizedGraph (l:=l) (r:=r) (F:=F) q ≃ₜ K := by
  letI : Finite (Edge (l:=l) (r:=r) (F:=F) q) := (edges_finite q B).to_subtype
  letI : Fintype (Edge (l:=l) (r:=r) (F:=F) q) := Fintype.ofFinite _
  letI : CompactSpace (Cells (l:=l) (r:=r) (F:=F) q) := inferInstance
  let g : RealizedGraph (l:=l) (r:=r) (F:=F) q → K :=
    Quotient.lift (cellMap (l:=l) (r:=r) (F:=F) q) (fun c d h=>(exact_gluing q B c d).mpr h)
  have hc : Continuous g := (isQuotientMap_quotient_mk' (s:=Setoid.ker (key (l:=l) (r:=r) (F:=F) q))).continuous_iff.mpr (cellMap_continuous q B)
  have hinj : Injective g := by
    intro a b h
    obtain ⟨c,rfl⟩ := Quotient.exists_rep a
    obtain ⟨d,rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound ((exact_gluing q B c d).mp h)
  have hsurj : Surjective g := fun k =>
    let ⟨c,hc⟩ := cellMap_surjective q B k
    ⟨Quotient.mk _ c,hc⟩
  exact hc.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective _ ⟨hinj,hsurj⟩)

end Psc.C4AffineGraph
