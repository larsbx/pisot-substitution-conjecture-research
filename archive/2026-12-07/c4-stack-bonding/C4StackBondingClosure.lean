import C4ActualAffineGraph
import C4MeyerExactBridge
import C4StackInverseLimit
import H4OpenStars
import C4AffineGraph
import H4TileAlignment
import H4StarRefinement
import C4StackCechInjection
import H4Closure


namespace Psc.C4LengthGrid
open Function Set Matrix
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalRealization
open Psc.PeriodicPartnerRealizationFinite
open Psc.PeriodicPartnerLocalTopology
open Psc.H4CollarHull Psc.C4AffineCollarCharts Psc.C4CollarStackLink
open Psc.C4ChainFibreBinding Psc.C4StackRelation
variable {S : LengthSubst (Fin 3)}

/-- The physical length module with a fixed integer denominator.
No discreteness of this subgroup of the real line is asserted. -/
def grid (S : LengthSubst (Fin 3)) (d : ℕ) : AddSubgroup ℝ where
  carrier := {x | ∃ v ∈ lattice (Fin 3), S.ℓ ⬝ᵥ v = (d : ℝ) * x}
  zero_mem' := ⟨0,zero_mem _,by simp⟩
  add_mem' := by
    rintro x y ⟨v,hv,h⟩ ⟨w,hw,h'⟩
    exact ⟨v+w,add_mem hv hw,by rw [dotProduct_add,h,h',mul_add]⟩
  neg_mem' := by
    rintro x ⟨v,hv,h⟩
    exact ⟨-v,neg_mem hv,by rw [dotProduct_neg,h,mul_neg]⟩

theorem grid_scale {x : ℝ} {d : ℕ} (hx : x ∈ grid S 1) : x ∈ grid S d := by
  obtain ⟨v,hv,h⟩ := hx
  refine ⟨d • v,nsmul_mem hv d,?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ,dotProduct_smul,smul_eq_mul]
  simpa using congrArg (fun t : ℝ => (d:ℝ)*t) h

theorem length_mem (d : ℕ) (a : Fin 3) : S.ℓ a ∈ grid S d :=
  grid_scale (d:=d) (show S.ℓ a ∈ grid S 1 from
    ⟨Pi.single a 1,single_mem_lattice a,by rw [dot_single]; simp⟩)

theorem half_mem {x : ℝ} {d : ℕ} (hx : x ∈ grid S d) :
    x/2 ∈ grid S (2*d) := by
  obtain ⟨v,hv,h⟩ := hx
  exact ⟨v,hv,by rw [h,Nat.cast_mul]; norm_num; ring⟩

theorem double_mem {x : ℝ} {d : ℕ} (hx : x ∈ grid S d) :
    x ∈ grid S (2*d) := by
  obtain ⟨v,hv,h⟩ := hx
  refine ⟨v+v,add_mem hv hv,?_⟩
  rw [dotProduct_add,h,Nat.cast_mul]; norm_num; ring

theorem max_mem {G : AddSubgroup ℝ} {x y : ℝ} (hx : x∈G) (hy : y∈G) :
    max x y∈G := by
  rcases le_total x y with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem min_mem {G : AddSubgroup ℝ} {x y : ℝ} (hx : x∈G) (hy : y∈G) :
    min x y∈G := by
  rcases le_total x y with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem lo_mem {d : ℕ} {ε : ℝ} (hε : ε∈grid S d) (m : Mark S) :
    lo ε m∈grid S d := by
  cases m with
  | inl a => exact hε
  | inr p => exact neg_mem hε

theorem hi_mem {d : ℕ} {ε : ℝ} (hε : ε∈grid S d) (m : Mark S) :
    hi ε m∈grid S d := by
  cases m with
  | inl a => exact sub_mem (length_mem d a) hε
  | inr p => exact hε

theorem correction_mem {k : ℝ} (hk : k∈({0}:Set ℝ)∪range S.ℓ) :
    k∈grid S 1 := by
  rcases hk with h|⟨a,rfl⟩
  · rw [show k=0 from h]; exact zero_mem _
  · exact length_mem 1 a

/-- A direct link between actual collars has offset in the undivided
integer length group. This uses the common realization fibre, not a
hypothesis that arbitrary overlapping tiles have lattice offsets. -/
theorem direct_offset (P : PisotData S) (hR : Bijective (inflateH (S:=S)))
    {ε : ℝ} (hβ : 1<S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)
    (hε : 0<ε) (hsmall : ∀ a, 2*ε<S.ℓ a)
    {m n : Mark S} {t s : ℝ} (ht : t∈interval ε m) (hs : s∈interval ε n)
    (h : CollarLink P hR ε (markProject ε hβ hprim m t) (markProject ε hβ hprim n s)) :
    s-t∈grid S 1 := by
  obtain ⟨A,B,hAB,ha,hb⟩ := h
  have ha' := origin_eq_of_positive_agree hε (project_eq_iff.mp ha)
  have hb' := origin_eq_of_positive_agree hε (project_eq_iff.mp hb)
  obtain ⟨k,hk,hkt⟩ := markOrigin_offset ε hβ hprim hε hsmall m ht
  obtain ⟨l,hl,hls⟩ := markOrigin_offset ε hβ hprim hε hsmall n hs
  let v := realVec P hR B.toHull-realVec P hR A.toHull
  have hv : v∈lattice (Fin 3) := (QuotientAddGroup.eq_iff_sub_mem).mp
    (congrArg (fun z : Solenoid S => z.1 0) hAB.1.symm)
  have hd : S.ℓ ⬝ᵥ v=(origin A.toHull).2-(origin B.toHull).2 := by
    simp only [v,dotProduct_sub,dot_realVec]; ring
  have hgap : (origin A.toHull).2-(origin B.toHull).2∈grid S 1 :=
    ⟨v,hv,by simpa using hd⟩
  have hg := add_mem hgap (sub_mem (correction_mem (S:=S) hk) (correction_mem (S:=S) hl))
  rw [ha',hb',hkt,hls] at hg
  convert hg using 1 <;> ring

end Psc.C4LengthGrid


namespace Psc.C4GridSegments
open Function Set Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.H4CollarHull Psc.H4GraphRealization Psc.BDCohomology
open Psc.C4AffineCollarCharts Psc.C4AffineSegments Psc.C4AffineSegments.Actual
open Psc.C4StackRelation Psc.C4CollarStackLink Psc.C4CollarChainBound
open Psc.C4BoundedChainQuotient Psc.C4CollarChainQuotient
open Psc.C4AffineChains Psc.C4AffineSubdivision Psc.C4AffinePieces
open Psc.C4AffineGraph Psc.C4ActualAffineGraph Psc.C4LengthGrid

/-- The arithmetic strengthening of finite affine presentations:
each constituent shift and endpoint belongs to one common length group. -/
def GridSegment {M : Type*} (G : AddSubgroup ℝ) (A : Segment M) : Prop :=
  A.offset∈G ∧ A.left∈G ∧ A.right∈G

theorem grid_comp {M : Type*} {G : AddSubgroup ℝ} {A B : Segment M}
    (hA : GridSegment G A) (hB : GridSegment G B) :
    GridSegment G (A.comp B) :=
  ⟨add_mem hA.1 hB.1,max_mem hA.2.1 (sub_mem hB.2.1 hA.1),
    min_mem hA.2.2 (sub_mem hB.2.2 hA.1)⟩

variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))
variable (ε : ℝ) (hβ : 1<S.β) {e : ℕ}
variable (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)
variable {d : ℕ} (hgrid : ε∈grid S d)
include hgrid

theorem finite_direct_grid_segments (hε : 0<ε) (hsmall : ∀ a : Fin 3, 2*ε<S.ℓ a) :
    ∃ F : Set (Segment (Mark S)), F.Finite ∧ (∀ A∈F, GridSegment (grid S d) A) ∧ ∀ x y,
       Direct P hR ε hβ hprim x y ↔ Segment.RelSet F x y := by
  classical
  obtain ⟨D₀,hD₀,hOff₀⟩ := directLink_offsets P hR ε hβ hprim hε hsmall
  let D := D₀ ∩ (grid S 1 : Set ℝ)
  have hD : D.Finite := hD₀.subset inter_subset_left
  have hOff : ∀ m n : Mark S, ∀ t∈interval ε m, ∀ s∈interval ε n,
      CollarLink P hR ε (markProject ε hβ hprim m t) (markProject ε hβ hprim n s) →
      s-t∈D := fun m n t ht s hs h =>
        ⟨hOff₀ m n t ht s hs h,direct_offset P hR hβ hprim hε hsmall ht hs h⟩
  let K : Set (Segment (Mark S)) :=
    {A | ∃ m n : Mark S, ∃ d∈D,
      A=⟨m,n,d,lower ε m n d,upper ε m n d⟩ ∨
      A=⟨m,n,d,lower ε m n d,lower ε m n d⟩ ∨
      A=⟨m,n,d,upper ε m n d,upper ε m n d⟩}
  have hK : K.Finite := by
    letI := hD.fintype
    let f : Mark S × Mark S × D × Fin 3 → Segment (Mark S) := fun q =>
      let m := q.1
      let n := q.2.1
      let d := q.2.2.1.val
      match q.2.2.2.val with
      | 0 => ⟨m,n,d,lower ε m n d,upper ε m n d⟩
      | 1 => ⟨m,n,d,lower ε m n d,lower ε m n d⟩
      | _ => ⟨m,n,d,upper ε m n d,upper ε m n d⟩
    apply (finite_range f).subset
    rintro A ⟨m,n,d,hd,h|h|h⟩
    · exact ⟨(m,n,⟨d,hd⟩,0),h.symm⟩
    · exact ⟨(m,n,⟨d,hd⟩,1),h.symm⟩
    · exact ⟨(m,n,⟨d,hd⟩,2),h.symm⟩
  let F := {A∈K | ∀ x y, A.Rel x y → Direct P hR ε hβ hprim x y}
  have hArith : ∀ A∈F, GridSegment (grid S d) A := by
    intro A hA
    obtain ⟨m,n,z,hz,h|h|h⟩ := hA.1
    all_goals
      have hz' : z∈grid S d := grid_scale hz.2
      have hl : lower ε m n z∈grid S d :=
        max_mem (lo_mem hgrid m) (sub_mem (lo_mem hgrid n) hz')
      have hu : upper ε m n z∈grid S d :=
        min_mem (hi_mem hgrid m) (sub_mem (hi_mem hgrid n) hz')
      rw [h]
      first | exact ⟨hz',hl,hu⟩ | exact ⟨hz',hl,hl⟩ | exact ⟨hz',hu,hu⟩
  refine ⟨F,hK.subset (fun _ h=>h.1),hArith,?_⟩
  rintro ⟨m,t⟩ ⟨n,s⟩
  constructor
  · intro h
    have hh := h
    obtain ⟨ht,hs,hlink⟩ := h
    let d := s-t
    have hd : d∈D := hOff m n t ht s hs hlink
    have hs' : s=t+d := by dsimp [d]; ring
    have hts : t∈Icc (lower ε m n d) (upper ε m n d) :=
      (overlap_iff ε m n d t).mpr ⟨ht,hs' ▸ hs⟩
    by_cases hi : t∈Ioo (lower ε m n d) (upper ε m n d)
    · let A : Segment (Mark S) := ⟨m,n,d,lower ε m n d,upper ε m n d⟩
      refine ⟨A,⟨⟨m,n,d,hd,Or.inl rfl⟩,?_⟩,⟨rfl,rfl,hts,hs'⟩⟩
      rintro ⟨m',u⟩ ⟨n',v⟩ ⟨hm,hn,hu,hv⟩
      change m'=m at hm
      change n'=n at hn
      change v=u+d at hv
      subst m'; subst n'; subst v
      exact direct_interval_full P hR ε hβ hprim hε hsmall m n d hi
        (hs' ▸ hh) u hu
    · have he : t=lower ε m n d ∨ t=upper ε m n d := by
        by_contra! hh
        exact hi ⟨lt_of_le_of_ne hts.1 hh.1.symm,lt_of_le_of_ne hts.2 hh.2⟩
      rcases he with he|he
      · let A : Segment (Mark S) := ⟨m,n,d,lower ε m n d,lower ε m n d⟩
        refine ⟨A,⟨⟨m,n,d,hd,Or.inr (Or.inl rfl)⟩,?_⟩,⟨rfl,rfl,?_,hs'⟩⟩
        · rintro ⟨m',u⟩ ⟨n',v⟩ ⟨hm,hn,hu,hv⟩
          change m'=m at hm
          change n'=n at hn
          change u∈Icc (lower ε m n d) (lower ε m n d) at hu
          change v=u+d at hv
          have hu' : u=t := by linarith [hu.1,hu.2]
          have hv' : v=s := by linarith
          subst m'; subst n'; subst u; subst v
          exact hh
        · rw [he]
          exact ⟨le_rfl,le_rfl⟩
      · let A : Segment (Mark S) := ⟨m,n,d,upper ε m n d,upper ε m n d⟩
        refine ⟨A,⟨⟨m,n,d,hd,Or.inr (Or.inr rfl)⟩,?_⟩,⟨rfl,rfl,?_,hs'⟩⟩
        · rintro ⟨m',u⟩ ⟨n',v⟩ ⟨hm,hn,hu,hv⟩
          change m'=m at hm
          change n'=n at hn
          change u∈Icc (upper ε m n d) (upper ε m n d) at hu
          change v=u+d at hv
          have hu' : u=t := by linarith [hu.1,hu.2]
          have hv' : v=s := by linarith
          subst m'; subst n'; subst u; subst v
          exact hh
        · rw [he]
          exact ⟨le_rfl,le_rfl⟩
  · rintro ⟨A,hA,hrel⟩
    exact hA.2 _ _ hrel


theorem finite_markedGridReach (hε : 0<ε) (hsmall : ∀ a : Fin 3, 2*ε<S.ℓ a) (k : ℕ) :
    ∃ F : Set (Segment (Mark S)), F.Finite ∧ (∀ A∈F, GridSegment (grid S d) A) ∧ ∀ x y,
      (Valid ε x ∧ Valid ε y ∧ Reach (CollarLink P hR ε) (k+1)
        (pmark ε hβ hprim x) (pmark ε hβ hprim y)) ↔ Segment.RelSet F x y := by
  obtain ⟨G,hG,hGgrid,hGrel⟩ := finite_direct_grid_segments P hR ε hβ hprim hgrid hε hsmall
  induction k with
  | zero =>
    refine ⟨G,hG,hGgrid,fun x y => ?_⟩
    rw [← hGrel]
    constructor
    · rintro ⟨hx,hy,z,hz,hzy⟩
      change pmark ε hβ hprim x=z at hz
      rw [← hz] at hzy
      exact ⟨hx,hy,hzy⟩
    · rintro ⟨hx,hy,h⟩
      exact ⟨hx,hy,pmark ε hβ hprim x,rfl,h⟩
  | succ k ih =>
    obtain ⟨F,hF,hFg,hFrel⟩ := ih
    refine ⟨Segment.comps F G,Segment.comps_finite hF hG,?_,fun x y => ?_⟩
    · rintro _ ⟨A,hA,B,hB,_,rfl⟩
      exact grid_comp (hFg A hA) (hGgrid B hB)
    -- The same literal chain factorization as the unrestricted construction.
    · rw [Segment.relSet_comp]
      constructor
      · rintro ⟨hx,hy,z,hxz,hzy⟩
        obtain ⟨w,hw,he⟩ := mark_cover ε hβ hprim hε hsmall z
        rw [← he] at hxz hzy
        exact ⟨w,(hFrel _ _).mp ⟨hx,hw,hxz⟩,(hGrel _ _).mp ⟨hw,hy,hzy⟩⟩
      · rintro ⟨w,hxw,hwy⟩
        obtain ⟨hx,hw,hxz⟩ := (hFrel _ _).mpr hxw
        obtain ⟨_,hy,hzy⟩ := (hGrel _ _).mpr hwy
        exact ⟨hx,hy,pmark ε hβ hprim w,hxz,hzy⟩
  
/-- Uniformly bounded actual collar-chain components give a finite affine
representation of the entire equivalence relation, not merely of its
generating links. -/
theorem finite_chain_grid_segments (hε : 0<ε) (hsmall : ∀ a : Fin 3, 2*ε<S.ℓ a)
    (hno : NoSmallDenseShift S (ε/2)) :
    ∃ F : Set (Segment (Mark S)), F.Finite ∧ (∀ A∈F, GridSegment (grid S d) A) ∧ ∀ x y,
      MarkedChain P hR ε hβ hprim x y ↔ Segment.RelSet F x y := by
  obtain ⟨N,hN⟩ := chain_components_finite P hR hε hno
  have hr : ∀ x : Collar S ε, CollarLink P hR ε x x := by
    intro x
    obtain ⟨A,hA⟩ := project_surjective S ε x
    exact ⟨A,A,stack_reflexive P hR A,hA,hA⟩
  have hs : ∀ x y : Collar S ε, CollarLink P hR ε x y → CollarLink P hR ε y x :=
    fun _ _ h=>collarLink_symm P hR ε h
  obtain ⟨F,hF,hFg,hrel⟩ := finite_markedGridReach P hR ε hβ hprim hgrid hε hsmall N
  refine ⟨F,hF,hFg,fun x y => ?_⟩
  rw [← hrel]
  constructor
  · rintro ⟨hx,hy,h⟩
    exact ⟨hx,hy,reach_succ_of_reach _ hr ((chain_bounded _ hr hs N hN _ _).mp h)⟩
  · rintro ⟨hx,hy,h⟩
    exact ⟨hx,hy,reach_to_chain _ h⟩


theorem actual_grid_binding (hε : 0<ε) (hsmall : ∀ a : Fin 3, 2*ε<S.ℓ a)
    (hno : NoSmallDenseShift S (ε/2)) :
    ∃ F : Set (Segment (Mark S)), Binding (l:=lo ε) (r:=hi ε) (F:=F)
      (quotientMark P hR ε hβ hprim) ∧
      (∀ A∈F, GridSegment (grid S d) A) := by
  obtain ⟨F,hF,hFg,he⟩ := finite_chain_grid_segments P hR ε hβ hprim hgrid hε hsmall hno
  have href : ∀ x : Mark S×ℝ, domain (lo ε) (hi ε) x → R F x x := by
    intro x hx
    exact (he x x).mp ⟨hx,hx,Relation.EqvGen.refl _⟩
  have hreg : ∀ x y, R F x y → domain (lo ε) (hi ε) x ∧ domain (lo ε) (hi ε) y := by
    intro x y hh
    have h := (he x y).mpr hh
    exact ⟨h.1,h.2.1⟩
  have hsym : ∀ x y, R F x y → R F y x := by
    intro x y hh
    obtain ⟨hx,hy,h⟩ := (he x y).mpr hh
    exact (he y x).mp ⟨hy,hx,Relation.EqvGen.symm _ _ h⟩
  have htrans : ∀ x y z, R F x y → R F y z → R F x z := by
    intro x y z hxy hyz
    obtain ⟨hx,hy,h⟩ := (he x y).mpr hxy
    obtain ⟨_,hz,h'⟩ := (he y z).mpr hyz
    exact (he x z).mp ⟨hx,hz,Relation.EqvGen.trans _ _ _ h h'⟩
  refine ⟨F,⟨⟨hreg,href,hsym,htrans,mark_lengths ε hε hsmall⟩,hF,?_,?_,?_⟩,hFg⟩
  · intro x y
    change Segment.RelSet F x y ↔ _
    rw [← he]
    constructor
    · rintro ⟨hx,hy,h⟩
      exact ⟨hx,hy,Quotient.sound h⟩
    · rintro ⟨hx,hy,h⟩
      exact ⟨hx,hy,Quotient.exact h⟩
  · intro k
    obtain ⟨z,rfl⟩ := Quotient.exists_rep k
    obtain ⟨x,hx,he⟩ := mark_cover ε hβ hprim hε hsmall z
    exact ⟨x,hx,congrArg (Quotient.mk (chainSetoid P hR ε)) he⟩
  · intro m
    exact continuous_quotient_mk'.comp (markProject_continuous ε hβ hprim m)


/-- All cuts, including the saturated images of degenerate endpoint
segments, stay in the same physical length group. -/
theorem cuts_grid {F : Set (Segment (Mark S))}
    (hF : ∀ A∈F, GridSegment (grid S d) A)
    {x : Mark S×ℝ} (hx : x∈cuts (lo ε) (hi ε) F) :
    x.2∈grid S d := by
  obtain ⟨y,hy,A,hA,hr⟩ := hx
  have hy' : y.2∈grid S d := by
    rcases hy with (((((h|h)|h)|h)|h)|h)
    · obtain ⟨m,rfl⟩ := h
      exact lo_mem hgrid m
    · obtain ⟨m,rfl⟩ := h
      exact hi_mem hgrid m
    · obtain ⟨B,hB,rfl⟩ := h
      exact (hF B hB.1).2.1
    · obtain ⟨B,hB,rfl⟩ := h
      exact (hF B hB.1).2.2
    · obtain ⟨B,hB,rfl⟩ := h
      exact add_mem (hF B hB.1).2.1 (hF B hB.1).1
    · obtain ⟨B,hB,rfl⟩ := h
      exact add_mem (hF B hB.1).2.2 (hF B hB.1).1
  rw [hr.2.2.2]
  exact add_mem hy' (hF A hA).1

end Psc.C4GridSegments


namespace Psc.C4FiniteCutOrbit
open Function Set Matrix
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerRealizationFinite
open Psc.PeriodicPartnerLocalRealization Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerProximal
open Psc.C4LengthGrid Psc.C4MeyerExactBridge Psc.C4AffineCollarCharts
open Psc.C4AffineChains Psc.C4ActualAffineGraph Psc.C4StackInverseLimit
open Psc.C4CollarChainQuotient Psc.C4ChainFibreBinding Psc.H4CollarHull
open Psc.H4GraphRealization

variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S:=S)))

theorem dot_pow (v : Fin 3→ℝ) (n : ℕ) :
    S.ℓ ⬝ᵥ ((mat S)^n *ᵥ v) = S.β^n * (S.ℓ ⬝ᵥ v) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',← mulVec_mulVec,dot_mat_mulVec,ih,pow_succ']; ring

theorem proj_pow (v : Fin 3→ℝ) (n : ℕ) :
    P.proj ((mat S)^n *ᵥ v) = (mat S)^n *ᵥ P.proj v := by
  rw [P.pow_mulVec_proj,PisotData.proj,dot_pow]

theorem proj_nsmul (d : ℕ) (v : Fin 3→ℝ) : P.proj (d • v) = d • P.proj v := by
  rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ]
  simp only [PisotData.proj,dotProduct_smul,smul_eq_mul,smul_smul,smul_sub]

theorem start_survives (T : S.Hull) (h : ∃ a, (a,0)∈T.1) (n : ℕ) :
    ∃ a, (a,0)∈(inflateH^[n] T).1 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,w,hw⟩ := List.exists_cons_of_ne_nil (S.ne_nil a)
    refine ⟨b,?_⟩
    rw [iterate_succ_apply']
    change (b,0)∈S.inflate (inflateH^[n] T).1
    exact ⟨(a,0),ha,by rw [hw]; simp [LengthSubst.place]⟩

theorem mark_start (hβ : 1<S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)
    (m : Mark S) : ∃ a, (a,0)∈(markAnchor hβ hprim m).toHull.1 := by
  cases m with
  | inl a => exact ⟨a,tileAnchor_mem S hβ hprim a⟩
  | inr p => exact ⟨p.1.2,(seamAnchor_mem S hβ hprim p).2⟩

include P hR in
/-- A point in the fixed-denominator length module has only finitely
many translated origin coordinates along its actual inflation orbit.
Finiteness uses the full integral lattice and contracting projection,
not the false assertion that projected physical lengths are discrete. -/
theorem origin_orbit_finite (hβ : 1<S.β) (T : S.Hull)
    (hT : ∃ a, (a,0)∈T.1) {d : ℕ} (hd : 0<d) {t : ℝ}
    (ht : t∈grid S d) :
    (range (fun n : ℕ => (origin (LengthSubst.translate (S.β^n*t)
      (inflateH^[n] T))).2)).Finite := by
  obtain ⟨v,hv,hvt⟩ := ht
  obtain ⟨K,hK⟩ := exists_realVec_bound P hR
  let H := ∑ a : Fin 3, S.ℓ a
  let J := P.C*‖P.proj v‖+(d:ℝ)*(2*K)+(d:ℝ)*H*‖P.u‖
  let D : Set ℝ := (fun w : Fin 3→ℝ => -(S.ℓ ⬝ᵥ w)/(d:ℝ)) ''
    {w | w∈lattice (Fin 3) ∧ ‖w‖≤J}
  have hD : D.Finite := (finite_lattice_ball (α:=Fin 3) J).image _
  apply hD.subset
  rintro x ⟨n,rfl⟩
  let A := inflateH^[n] T
  let b := S.β^n*t
  let p := tileAt A b
  have hp := tileAt_spec A b
  obtain ⟨a,ha⟩ := start_survives T hT n
  obtain ⟨u,hu,hud,hPu⟩ := start_displacement_lattice P hR hβ K hK ha hp.1
  change S.ℓ ⬝ᵥ u=p.2-0 at hud
  rw [sub_zero] at hud
  let w := (mat S)^n *ᵥ v-d • u
  have hw : w∈lattice (Fin 3) := sub_mem (pow_mulVec_mem_lattice S hv n) (nsmul_mem hu d)
  have hdot : S.ℓ ⬝ᵥ w=(d:ℝ)*(b-p.2) := by
    dsimp [w,b]
    rw [dotProduct_sub,dot_pow,hvt,← Nat.cast_smul_eq_nsmul ℝ,
      dotProduct_smul,smul_eq_mul,hud]
    ring
  have hp' : 0≤b-p.2 ∧ b-p.2≤H := by
    have hs : S.ℓ p.1≤H := Finset.single_le_sum (fun a _ => (S.ℓ_pos a).le) (Finset.mem_univ p.1)
    exact ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
  have hPbound : ‖P.proj w‖≤P.C*‖P.proj v‖+(d:ℝ)*(2*K) := by
    rw [show P.proj w=(mat S)^n *ᵥ P.proj v - d • P.proj u by
      dsimp [w]; rw [proj_sub,proj_pow,proj_nsmul]]
    calc
      _ ≤ ‖(mat S)^n *ᵥ P.proj v‖+‖d • P.proj u‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
        apply add_le_add _ (mul_le_mul_of_nonneg_left hPu (Nat.cast_nonneg _))
        calc
          _ ≤ P.C*P.ρ^n*‖P.proj v‖ := P.norm_pow_proj_le v n
          _ ≤ P.C*‖P.proj v‖ := by
            have h := pow_le_one₀ P.ρ_nonneg P.ρ_lt_one.le (n:=n)
            nlinarith [mul_nonneg P.C_nonneg (norm_nonneg (P.proj v))]
  have hnorm : ‖w‖≤J := by
    have he : w=P.proj w+(S.ℓ ⬝ᵥ w)•P.u := by unfold PisotData.proj; abel
    calc
      ‖w‖=‖P.proj w+(S.ℓ ⬝ᵥ w)•P.u‖ := congrArg norm he
      _ ≤ ‖P.proj w‖+‖(S.ℓ ⬝ᵥ w)•P.u‖ := norm_add_le _ _
      _ ≤ J := by
        rw [norm_smul,Real.norm_eq_abs,hdot,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hp'.1)]
        dsimp [J]
        exact add_le_add hPbound
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp'.2 (Nat.cast_nonneg _)) (norm_nonneg _))
  have horigin : origin (LengthSubst.translate b A)=(p.1,p.2-b) := by
    apply tileAt_eq
    · change (p.1,p.2-b+b)∈A.1
      convert hp.1 using 2 <;> ring
    · change p.2-b≤0 ∧ 0<p.2-b+S.ℓ p.1
      exact ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
  refine ⟨w,⟨hw,hnorm⟩,?_⟩
  change -(S.ℓ ⬝ᵥ w)/(d:ℝ)=(origin (LengthSubst.translate b A)).2
  rw [hdot,horigin]
  push_cast
  have hd' : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  field_simp
  <;> ring

theorem iterate_chainProject (hβ : 1<S.β) {ε : ℝ} (hε : 0≤ε)
    (T : S.Hull) (n : ℕ) :
    (chainBond P hR hβ hε)^[n] (chainProject P hR ε ⟨T⟩) =
    chainProject P hR ε ⟨inflateH^[n] T⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih,chainProject_bond,iterate_succ_apply']
    rfl

/-- All actual chain quotient images of a length-grid marked point have
finite forward orbit under the geometric bonding map. -/
theorem marked_orbit_finite (hβ : 1<S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)
    {ε : ℝ} (hε : 0<ε) (hsmall : ∀ a, 2*ε<S.ℓ a)
    {d : ℕ} (hd : 0<d) (m : Mark S) {t : ℝ} (ht : t∈grid S d) :
    (range (fun n => (chainBond P hR hβ hε.le)^[n]
      (quotientMark P hR ε hβ hprim (m,t)))).Finite := by
  let A := (markAnchor hβ hprim m).toHull
  let D := range (fun n : ℕ => (origin (LengthSubst.translate (S.β^n*t)
      (inflateH^[n] A))).2)
  have hD : D.Finite := origin_orbit_finite P hR hβ A (mark_start hβ hprim m) hd ht
  let K : Set ℝ := {0}∪range S.ℓ
  have hK : K.Finite := (finite_singleton _).union (finite_range _)
  let Z := image2 (fun x k : ℝ => -x-k) D K
  let Y : Set (Mark S×ℝ) := univ ×ˢ Z
  have hY : Y.Finite := finite_univ.prod (hD.image2 _ hK)
  apply (hY.image (quotientMark P hR ε hβ hprim)).subset
  rintro x ⟨n,rfl⟩
  change (chainBond P hR hβ hε.le)^[n] (quotientMark P hR ε hβ hprim (m,t)) ∈ quotientMark P hR ε hβ hprim '' Y
  have hn : (chainBond P hR hβ hε.le)^[n] (quotientMark P hR ε hβ hprim (m,t)) =
      chainProject P hR ε ⟨LengthSubst.translate (S.β^n*t) (inflateH^[n] A)⟩ := by
    change (chainBond P hR hβ hε.le)^[n] (chainProject P hR ε ⟨LengthSubst.translate t A⟩)=_
    rw [iterate_chainProject,inflateH_iterate_translate]
  rw [hn]
  let B : LocalHull S := ⟨LengthSubst.translate (S.β^n*t) (inflateH^[n] A)⟩
  obtain ⟨⟨m',t'⟩,hv,he⟩ := mark_cover ε hβ hprim hε hsmall (project S ε B)
  have hp : project S ε (markHull hβ hprim m' t')=project S ε B := he
  have ho := origin_eq_of_positive_agree hε (project_eq_iff.mp hp)
  obtain ⟨k,hk,hkt⟩ := markOrigin_offset ε hβ hprim hε hsmall m' hv
  refine ⟨(m',t'),⟨mem_univ _,?_⟩,congrArg (Quotient.mk (chainSetoid P hR ε)) he⟩
  refine ⟨(origin B.toHull).2,mem_range_self n,k,hk,?_⟩
  rw [ho] at hkt
  linarith

end Psc.C4FiniteCutOrbit


namespace Psc.C4ForwardRefinement
open Function Set Topology
open Psc.C4AffineSegments Psc.C4AffineSubdivision Psc.C4AffinePieces
open Psc.C4AffineGraph

section Abstract
variable {M K : Type*} [Finite M] [TopologicalSpace K]
variable {l r : M→ℝ} {F : Set (Segment M)} {q : M×ℝ→K}
variable (B : Binding (l:=l) (r:=r) (F:=F) q)

/-- Pull a finite set of quotient points back to *all* their actual
marked positions. Each segment has at most one image of a fixed position. -/
def extraCuts (l r : M→ℝ) (q : M×ℝ→K) (Q : Set K) : Set (M×ℝ) :=
  {x | domain l r x ∧ q x∈Q}

include B in
theorem fibre_finite (k : K) :
    (extraCuts l r q {k}).Finite := by
  obtain ⟨y,hy,he⟩ := B.cover k
  let f : Segment M → M×ℝ := fun A => (A.dst,y.2+A.offset)
  apply (B.finite.image f).subset
  rintro x ⟨hx,hq⟩
  have hrel := (B.exact y x).mpr ⟨hy,hx,he.trans (mem_singleton_iff.mp hq).symm⟩
  obtain ⟨A,hA,h⟩ := hrel
  exact ⟨A,hA,Prod.ext h.2.1.symm h.2.2.2.symm⟩

include B in
theorem extraCuts_finite {Q : Set K} (hQ : Q.Finite) :
    (extraCuts l r q Q).Finite := by
  have hf := hQ.biUnion (fun k _ => fibre_finite B k)
  apply hf.subset
  rintro x ⟨hx,hq⟩
  exact mem_iUnion₂.mpr ⟨q x,hq,hx,rfl⟩

def pointSegment (x : M×ℝ) : Segment M := ⟨x.1,x.1,0,x.2,x.2⟩

def augment (F : Set (Segment M)) (X : Set (M×ℝ)) : Set (Segment M) :=
  F ∪ pointSegment '' X

include B in
/-- Adding degenerate identity segments only inserts subdivision points;
it makes no new identifications. -/
theorem augment_rel {X : Set (M×ℝ)} (hX : X ⊆ {x | domain l r x}) (x y : M×ℝ) :
    R (augment F X) x y ↔ R F x y := by
  constructor
  · rintro ⟨A,hA|⟨z,hz,rfl⟩,h⟩
    · exact ⟨A,hA,h⟩
    · have hx : x=z := Prod.ext h.1 (le_antisymm h.2.2.1.2 h.2.2.1.1)
      have hy : y=z := Prod.ext h.2.1 (by rw [h.2.2.2,hx]; simp [pointSegment])
      subst x; subst y
      exact B.presentation.refl z (hX hz)
  · rintro ⟨A,hA,h⟩
    exact ⟨A,Or.inl hA,h⟩

include B in
def augmentedBinding {X : Set (M×ℝ)} (hX : X.Finite)
    (hvalid : X ⊆ {x | domain l r x}) :
    Binding (l:=l) (r:=r) (F:=augment F X) q := by
  have he := augment_rel B hvalid
  refine ⟨⟨?_,?_,?_,?_,B.presentation.lengths⟩,B.finite.union (hX.image _),?_,
    B.cover,B.continuous_chart⟩
  · intro x y h
    exact B.presentation.regular x y ((he x y).mp h)
  · intro x hx
    exact (he x x).mpr (B.presentation.refl x hx)
  · intro x y h
    exact (he y x).mpr (B.presentation.symm x y ((he x y).mp h))
  · intro x y z hx hy
    exact (he x z).mpr (B.presentation.trans x y z ((he x y).mp hx) ((he y z).mp hy))
  · intro x y
    exact (he x y).trans (B.exact x y)

theorem old_cuts_subset {X : Set (M×ℝ)} :
    cuts l r F ⊆ cuts l r (augment F X) := by
  intro x hx
  obtain ⟨y,hy,A,hA,h⟩ := hx
  have hseed : seed l r F ⊆ seed l r (augment F X) := by
    have hsub : nonemptySegments F ⊆ nonemptySegments (augment F X) :=
      fun z hz => ⟨Or.inl hz.1,hz.2⟩
    unfold seed
    gcongr
  exact ⟨y,hseed hy,A,Or.inl hA,h⟩

include B in
/-- If Q contains the old vertices, the new cuts are exactly all
valid representations of Q, including endpoint-only identifications. -/
theorem augmented_cuts {Q : Set K}
    (hQ : vertices (l:=l) (r:=r) (F:=F) q ⊆ Q) :
    cuts l r (augment F (extraCuts l r q Q)) = extraCuts l r q Q := by
  let X := extraCuts l r q Q
  have hv : X ⊆ {x | domain l r x} := fun _ h => h.1
  have hold : cuts l r F ⊆ X := fun x hx =>
    ⟨cuts_valid l r F B.presentation hx,hQ ⟨x,hx,rfl⟩⟩
  have hs : seed l r (augment F X) ⊆ X := by
    intro x hx
    have hseed : seed l r F ⊆ X := fun y hy =>
      hold (seed_subset_cuts l r F B.presentation hy)
    rcases hx with (((((h|h)|h)|h)|h)|h)
    · exact hseed (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
    · exact hseed (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    all_goals
      obtain ⟨A,⟨hA,hne⟩,rfl⟩ := h
      rcases hA with hA|⟨z,hz,rfl⟩
      · apply hseed
        first
        | exact Or.inl (Or.inl (Or.inl (Or.inr (mem_image_of_mem _ ⟨hA,hne⟩))))
        | exact Or.inl (Or.inl (Or.inr (mem_image_of_mem _ ⟨hA,hne⟩)))
        | exact Or.inl (Or.inr (mem_image_of_mem _ ⟨hA,hne⟩))
        | exact Or.inr (mem_image_of_mem _ ⟨hA,hne⟩)
      · simpa [pointSegment] using hz
  apply Subset.antisymm
  · rintro x ⟨y,hy,h⟩
    have ⟨_,hx,he⟩ := (B.exact y x).mp ((augment_rel B hv y x).mp h)
    exact ⟨hx,he ▸ (hs hy).2⟩
  · intro x hx
    let A := pointSegment x
    have hA : A∈nonemptySegments (augment F X) := ⟨Or.inr ⟨x,hx,rfl⟩,le_rfl⟩
    have hseed : x∈seed l r (augment F X) :=
      Or.inl (Or.inl (Or.inl (Or.inr ⟨A,hA,rfl⟩)))
    obtain ⟨C,hC,h⟩ := B.presentation.refl x hx.1
    exact ⟨x,hseed,C,Or.inl hC,h⟩

include B in
theorem augmented_vertices {Q : Set K}
    (hQ : vertices (l:=l) (r:=r) (F:=F) q ⊆ Q) :
    vertices (l:=l) (r:=r) (F:=augment F (extraCuts l r q Q)) q = Q := by
  rw [vertices,augmented_cuts B hQ]
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  · intro k hk
    obtain ⟨x,hx,he⟩ := B.cover k
    exact ⟨x,⟨hx,he ▸ hk⟩,he⟩

include B in
/-- Every old midpoint is an actual vertex after refinement. An entire
old loop cannot survive as a single edge, and a strict subinterval
cannot become a new loop. No loops or parallel edges are deleted. -/
theorem augmented_no_loop {Q : Set K}
    (hQ : vertices (l:=l) (r:=r) (F:=F) q ⊆ Q)
    (hM : edges (l:=l) (r:=r) (F:=F) q ⊆ Q)
    (e : Edge (l:=l) (r:=r) (F:=augment F (extraCuts l r q Q)) q) :
    src q e ≠ tgt q e := by
  let X := extraCuts l r q Q
  let G := augment F X
  let p := representative q e
  let m := Piece.mark l r G p
  let a := Piece.start l r G p
  let b := Piece.finish l r G p
  have hp : Consecutive l r G m a b := p.property
  have hac := hp.2.1
  have hbc := hp.2.2.1
  rw [augmented_cuts B hQ] at hac hbc
  intro he
  have heq := congrArg Subtype.val he
  change q (Piece.point l r G p 0)=q (Piece.point l r G p 1) at heq
  rw [Piece.point_zero,Piece.point_one] at heq
  have hrel := (B.exact (m,a) (m,b)).mpr ⟨hac.1,hbc.1,heq⟩
  let t := (a+b)/2
  have ht : t∈Ioo a b := ⟨by dsimp [t]; linarith [hp.1],by dsimp [t]; linarith [hp.1]⟩
  have htvalid : domain l r (m,t) := ⟨hac.1.1.trans ht.1.le,ht.2.le.trans hbc.1.2⟩
  have hn : (m,t)∉cuts l r F := fun h =>
    hp.2.2.2 t ht (old_cuts_subset h)
  obtain ⟨c,d,hcd,htcd⟩ := consecutive_cover l r F B.finite B.presentation htvalid hn
  have hc : c≤a := by
    by_contra! h
    exact hp.2.2.2 c ⟨h,htcd.1.trans ht.2⟩ (old_cuts_subset hcd.2.1)
  have hd : b≤d := by
    by_contra! h
    exact hp.2.2.2 d ⟨ht.1.trans htcd.2,h⟩ (old_cuts_subset hcd.2.2.1)
  by_cases hcut : (m,a)∈cuts l r F
  · have hbcut := (cut_saturated l r F B.presentation hrel).mp hcut
    have hca : c=a := by
      by_contra hh
      exact hcd.2.2.2 a ⟨lt_of_le_of_ne hc hh,ht.1.trans htcd.2⟩ hcut
    have hdb : b=d := by
      by_contra hh
      exact hcd.2.2.2 b ⟨htcd.1.trans ht.2,lt_of_le_of_ne hd hh⟩ hbcut
    let old : Piece l r F := ⟨(m,c,d),hcd⟩
    have hq : q (m,t)∈edges (l:=l) (r:=r) (F:=F) q := by
      refine ⟨old,?_⟩
      apply congrArg q
      change (Piece.mark l r F old,Piece.start l r F old+Piece.length l r F old*(1/2))=(m,t)
      apply Prod.ext
      · rfl
      · change c+(d-c)*(1/2)=(a+b)/2
        rw [hca,← hdb]
        ring
    exact hp.2.2.2 t ht ((augmented_cuts B hQ).symm ▸
      show (m,t)∈X from ⟨htvalid,hM hq⟩)
  · have hcutb : (m,b)∉cuts l r F := fun h =>
      hcut ((cut_saturated l r F B.presentation hrel).mpr h)
    have ha : a∈Ioo c d :=
      ⟨lt_of_le_of_ne hc (fun h => hcut (h ▸ hcd.2.1)),ht.1.trans htcd.2⟩
    have hb : b∈Ioo c d :=
      ⟨htcd.1.trans ht.2,lt_of_le_of_ne hd (fun h => hcutb (h.symm ▸ hcd.2.2.1))⟩
    obtain ⟨hshift,_⟩ := related_piece l r F B.presentation hcd ha hrel
    have hbb : b∈Ioo (c+(b-a)) (d+(b-a)) := by
      constructor <;> linarith [ha.1,ha.2]
    have hh := (consecutive_unique l r F hcd hshift hb hbb).1
    linarith [hp.1]

/-- Take forward orbits of both the old vertex set and the old
edge midpoints. -/
def orbitClosure (Q : Set K) (f : K→K) : Set K :=
  ⋃ k∈Q, range (fun n : ℕ => f^[n] k)

theorem orbitClosure_finite {Q : Set K} {f : K→K} (hQ : Q.Finite)
    (h : ∀ k∈Q, (range (fun n : ℕ => f^[n] k)).Finite) :
    (orbitClosure Q f).Finite := hQ.biUnion h

theorem subset_orbitClosure (Q : Set K) (f : K→K) : Q ⊆ orbitClosure Q f :=
  fun k hk => mem_iUnion₂.mpr ⟨k,hk,0,rfl⟩

theorem orbitClosure_forward (Q : Set K) (f : K→K) :
    MapsTo f (orbitClosure Q f) (orbitClosure Q f) := by
  intro k hk
  obtain ⟨b,hb,n,rfl⟩ := mem_iUnion₂.mp hk
  exact mem_iUnion₂.mpr ⟨b,hb,n+1,iterate_succ_apply' f n b⟩

end Abstract

open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.C4AffineCollarCharts Psc.C4AffineChains Psc.C4ActualAffineGraph
open Psc.C4LengthGrid Psc.C4GridSegments Psc.C4FiniteCutOrbit
open Psc.C4CollarChainBound Psc.C4CollarChainQuotient
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S:=S)))
variable (ε : ℝ) (hβ : 1<S.β) {e : ℕ}
variable (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)

/-- Actual finite loop-free graph subdivision with vertex set preserved
by actual geometric inflation. The old graph, including every flap
segment and its exact equivalence relation, is retained. -/
theorem actual_forward_subdivision {d : ℕ} (hd : 0<d) (hgrid : ε∈grid S d)
    (hε : 0<ε) (hsmall : ∀ a, 2*ε<S.ℓ a)
    (hno : NoSmallDenseShift S (ε/2)) :
    ∃ F : Set (Segment (Mark S)), Binding (l:=lo ε) (r:=hi ε) (F:=F)
      (quotientMark P hR ε hβ hprim) ∧
      MapsTo (chainBond P hR hβ hε.le)
        (vertices (l:=lo ε) (r:=hi ε) (F:=F) (quotientMark P hR ε hβ hprim))
        (vertices (l:=lo ε) (r:=hi ε) (F:=F) (quotientMark P hR ε hβ hprim)) ∧
      (∀ e : Edge (l:=lo ε) (r:=hi ε) (F:=F) (quotientMark P hR ε hβ hprim),
        src _ e≠tgt _ e) := by
  obtain ⟨F,B,hFg⟩ := actual_grid_binding P hR ε hβ hprim hgrid hε hsmall hno
  let q := quotientMark P hR ε hβ hprim
  let f := chainBond P hR hβ hε.le
  let Q₀ := vertices (l:=lo ε) (r:=hi ε) (F:=F) q ∪ edges (l:=lo ε) (r:=hi ε) (F:=F) q
  let Q := orbitClosure Q₀ f
  have hQ₀ : Q₀.Finite := (vertices_finite q B).union (edges_finite q B)
  have hQ : Q.Finite := by
    apply orbitClosure_finite hQ₀
    rintro k (⟨⟨m,t⟩,ht,rfl⟩|⟨p,rfl⟩)
    · exact marked_orbit_finite P hR hβ hprim hε hsmall hd m (cuts_grid ε hgrid hFg ht)
    · let m := Piece.mark (lo ε) (hi ε) F p
      let a := Piece.start (lo ε) (hi ε) F p
      let b := Piece.finish (lo ε) (hi ε) F p
      have ha : a∈grid S d := cuts_grid ε hgrid hFg p.property.2.1
      have hb : b∈grid S d := cuts_grid ε hgrid hFg p.property.2.2.1
      have hm : a+(b-a)*(1/2)∈grid S (2*d) := by
        convert half_mem (add_mem ha hb) using 1 <;> ring
      exact marked_orbit_finite P hR hβ hprim hε hsmall (by omega) m hm
  have hv : vertices (l:=lo ε) (r:=hi ε) (F:=F) q ⊆ Q :=
    subset_union_left.trans (subset_orbitClosure Q₀ f)
  have he : edges (l:=lo ε) (r:=hi ε) (F:=F) q ⊆ Q :=
    subset_union_right.trans (subset_orbitClosure Q₀ f)
  let X := extraCuts (lo ε) (hi ε) q Q
  refine ⟨augment F X,augmentedBinding B (extraCuts_finite B hQ) (fun _ hx=>hx.1),?_,
    augmented_no_loop B hv he⟩
  rw [augmented_vertices B hv]
  exact orbitClosure_forward Q₀ f

end Psc.C4ForwardRefinement


namespace Psc.C4OrientedTrace
open Function Set
open Psc.H4OpenStars

variable {V E K : Type*} (s t : E→V) (vpoint : V→K)
    (cell : E→I→K) (g : ℝ→K)

/-- A literal ordered edge path, with its full affine time trace.
Every step traverses the oriented edge, not just an edge with the same
abelianization. Endpoints and every interior coordinate are certified. -/
inductive Trace : ℝ→ℝ→V→V→List E→Prop
  | nil (x : ℝ) (v : V) (h : g x=vpoint v) :
    Trace x x v v []
  | cons {a b c : ℝ} {v : V} {w : List E} (e : E)
    (hab : a<b)
    (param : ∀ u : I, g (a+(b-a)*(u:ℝ))=cell e u)
    (tail : Trace b c (t e) v w) :
    Trace a c (s e) v (e::w)

variable {s t vpoint cell g}

def Walk (s t : E→V) : V→V→List E→Prop
  | a,b,[] => a=b
  | a,b,e::w => a=s e ∧ Walk s t (t e) b w

theorem Trace.order {a b : ℝ} {v w : V} {p : List E}
    (h : Trace s t vpoint cell g a b v w p) : a≤b := by
  induction h with
  | nil => exact le_rfl
  | cons _ hx _ _ ih => exact hx.le.trans ih

theorem Trace.walk {a b : ℝ} {v w : V} {p : List E}
    (h : Trace s t vpoint cell g a b v w p) : Walk s t v w p := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => exact ⟨rfl,ih⟩

theorem Trace.ends {a b : ℝ} {v w : V} {p : List E}
    (h0 : ∀ e, cell e zeroI=vpoint (s e))
    (h1 : ∀ e, cell e oneI=vpoint (t e))
    (h : Trace s t vpoint cell g a b v w p) : g a=vpoint v ∧ g b=vpoint w := by
  induction h with
  | nil _ _ h => exact ⟨h,h⟩
  | cons e hab hp _ ih =>
    refine ⟨?_,ih.2⟩
    have h := hp zeroI
    rw [h0] at h
    simpa [zeroI] using h

/-- Positive affine reparametrization preserves the exact occurrence list. -/
theorem Trace.reparam {a b : ℝ} {v w : V} {p : List E}
    (h : Trace s t vpoint cell g a b v w p)
    (A D : ℝ) (hD : 0<D) :
    Trace s t vpoint cell (fun x => g (A+D*x)) ((a-A)/D) ((b-A)/D) v w p := by
  induction h with
  | nil x v h =>
    apply Trace.nil
    have he : A+D*((x-A)/D)=x := by field_simp; ring
    simpa only [he] using h
  | @cons a b c v p e hab hp htail ih =>
    apply Trace.cons e
    · exact (div_lt_div_iff_of_pos_right hD).mpr (sub_lt_sub_right hab A)
    · intro u
      change g (A+D*((a-A)/D+((b-A)/D-(a-A)/D)*(u:ℝ)))=cell e u
      rw [show A+D*((a-A)/D+((b-A)/D-(a-A)/D)*(u:ℝ))=a+(b-a)*(u:ℝ) by
        field_simp; ring]
      exact hp u
    · exact ih

theorem Walk.telescope {v w : V} {p : List E} (h : Walk s t v w p)
    (a : V→ℚ) : (p.map (fun e=>a (t e)-a (s e))).sum=a w-a v := by
  induction p generalizing v with
  | nil => simpa [Walk] using congrArg (fun z=>a w-a z) h.symm
  | cons e p ih =>
    obtain ⟨rfl,h⟩ := h
    simp only [List.map_cons,List.sum_cons]
    rw [ih h]
    ring

end Psc.C4OrientedTrace


namespace Psc.C4ActualFlowPaths
open Function Set Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.PeriodicPartnerFixedPointHull
open Psc.H4CollarHull Psc.H4GraphRealization Psc.BDCohomology
open Psc.C4AffineCollarCharts Psc.C4AffineSegments Psc.C4AffineSubdivision
open Psc.C4AffinePieces Psc.C4AffineGraph Psc.C4ActualAffineGraph
open Psc.C4StackInverseLimit Psc.C4CollarChainQuotient Psc.C4OrientedTrace

variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S:=S)))
variable (ε : ℝ) (hβ : 1<S.β) {e : ℕ}
variable (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)
variable (hε : 0<ε) (hsmall : ∀ a, 2*ε<S.ℓ a)

noncomputable def flow (T : LocalHull S) (x : ℝ) : ChainCollar P hR ε :=
  chainProject P hR ε (PeriodicPartnerLocalTopology.translate S x T)

include hε in
theorem flow_tile (T : LocalHull S) {a : Fin 3} {c : ℝ}
    (ha : (a,c)∈T.toHull.1) {u : ℝ} (hu : u∈Icc ε (S.ℓ a-ε)) :
    flow P hR ε T (c+u)=quotientMark P hR ε hβ hprim (.inl a,u) := by
  have htile : (a,-u)∈(PeriodicPartnerLocalTopology.translate S (c+u) T).toHull.1 := by
    change (a,-u+(c+u))∈T.toHull.1
    convert ha using 2; ring
  apply congrArg (Quotient.mk (chainSetoid P hR ε))
  apply project_eq_patch.mpr
  rw [tile_patch hε hu.1 hu.2 htile,tile_patch hε hu.1 hu.2 (markHull_tile hβ hprim u)]

include hε hsmall in
theorem flow_seam (T : LocalHull S) (p : ↥(ofSubst S).L) {c : ℝ}
    (hb : (p.1.1,c-S.ℓ p.1.1)∈T.toHull.1)
    (ha : (p.1.2,c)∈T.toHull.1) {u : ℝ} (hu : u∈Icc (-ε) ε) :
    flow P hR ε T (c+u)=quotientMark P hR ε hβ hprim (.inr p,u) := by
  have hb' : (p.1.1,-u-S.ℓ p.1.1)∈(PeriodicPartnerLocalTopology.translate S (c+u) T).toHull.1 := by
    change (p.1.1,-u-S.ℓ p.1.1+(c+u))∈T.toHull.1
    convert hb using 2; ring
  have ha' : (p.1.2,-u)∈(PeriodicPartnerLocalTopology.translate S (c+u) T).toHull.1 := by
    change (p.1.2,-u+(c+u))∈T.toHull.1
    convert ha using 2; ring
  have hm := markHull_seam hβ hprim p u
  apply congrArg (Quotient.mk (chainSetoid P hR ε))
  apply project_eq_patch.mpr
  rcases hu.1.lt_or_eq with hL|hL
  · rcases hu.2.lt_or_eq with hR'|hR'
    · rw [seam_patch hε hsmall hL hR' hb' ha',seam_patch hε hsmall hL hR' hm.1 hm.2]
    · subst u
      rw [tile_patch hε le_rfl (show ε≤S.ℓ p.1.2-ε by linarith [hsmall p.1.2]) ha',
        tile_patch hε le_rfl (show ε≤S.ℓ p.1.2-ε by linarith [hsmall p.1.2]) hm.2]
  · have he : -u-S.ℓ p.1.1=-(S.ℓ p.1.1-ε) := by linarith
    rw [he] at hb' hm
    rw [tile_patch hε (show ε≤S.ℓ p.1.1-ε by linarith [hsmall p.1.1]) le_rfl hb',
      tile_patch hε (show ε≤S.ℓ p.1.1-ε by linarith [hsmall p.1.1]) le_rfl hm.1]

include hε hsmall in
/-- Every physical time belongs to a *right-open* actual tile or
legal flap chart, and its entire closed chart has the stated flow.
This is the half-open convention needed to advance at chart endpoints. -/
theorem right_chart (T : LocalHull S) (x : ℝ) :
    ∃ (m : Mark S) (c : ℝ), x-c∈Ico (lo ε m) (hi ε m) ∧
      ∀ u∈Icc (lo ε m) (hi ε m),
        flow P hR ε T (c+u)=quotientMark P hR ε hβ hprim (m,u) := by
  obtain ⟨⟨a,c⟩,⟨ha,hx⟩,_⟩ := T.toHull.2.1 x
  have hx0 : c≤x := hx.1
  have hxend : x<c+S.ℓ a := hx.2
  by_cases hcore : ε≤x-c ∧ x-c<S.ℓ a-ε
  · exact ⟨.inl a,c,hcore,fun u hu=>flow_tile P hR ε hβ hprim hε T ha hu⟩
  · by_cases hl : x-c<ε
    · obtain ⟨b,hb⟩ := endsAt_of_startsAt_finite (T:=T.toHull) (y:=c) (b:=a) ha
      have hlegal : (b,a)∈legalSeams S := by
        apply mem_legalSeams_of_origin S (T:=LengthSubst.translate c T.toHull)
        · change (b,-S.ℓ b+c)∈T.toHull.1
          change (b,c-S.ℓ b)∈T.toHull.1 at hb
          convert hb using 2; ring
        · change (a,0+c)∈T.toHull.1
          simpa using ha
      let p : ↥(ofSubst S).L := ⟨(b,a),hlegal⟩
      exact ⟨.inr p,c,⟨by change -ε≤x-c; linarith,hl⟩,
        fun u hu=>flow_seam P hR ε hβ hprim hε hsmall T p hb ha hu⟩
    · let z := c+S.ℓ a
      have hend : EndsAt T.toHull z a := by
        unfold EndsAt
        convert ha using 2; dsimp [z]; ring
      obtain ⟨b,hb⟩ := startsAt_of_endsAt (T:=T.toHull) (y:=z) (b:=a) hend
      have hlegal : (a,b)∈legalSeams S := by
        apply mem_legalSeams_of_origin S (T:=LengthSubst.translate z T.toHull)
        · change (a,-S.ℓ a+z)∈T.toHull.1
          convert ha using 2; dsimp [z]; ring
        · change (b,0+z)∈T.toHull.1
          rw [zero_add]
          exact hb
      let p : ↥(ofSubst S).L := ⟨(a,b),hlegal⟩
      have hr : S.ℓ a-ε≤x-c := le_of_not_gt (fun h=>hcore ⟨le_of_not_gt hl,h⟩)
      refine ⟨.inr p,z,⟨?_,?_⟩,fun u hu=>flow_seam P hR ε hβ hprim hε hsmall T p hend hb hu⟩
      · change -ε≤x-z
        dsimp [z]; linarith
      · change x-z<ε
        dsimp [z]; linarith

section Subdivided
variable {F : Set (Segment (Mark S))}
noncomputable abbrev Q := quotientMark P hR ε hβ hprim
abbrev V := Vertex (l:=lo ε) (r:=hi ε) (F:=F) (Q P hR ε hβ hprim)
abbrev E := C4AffineGraph.Edge (l:=lo ε) (r:=hi ε) (F:=F) (Q P hR ε hβ hprim)
variable (B : Binding (l:=lo ε) (r:=hi ε) (F:=F) (Q P hR ε hβ hprim))

noncomputable def edgeLength (f : E P hR ε hβ hprim (F:=F)) : ℝ :=
  Piece.length (lo ε) (hi ε) F (representative _ f)

noncomputable def pointCell (f : E P hR ε hβ hprim (F:=F)) (u : C4AffineGraph.I) :=
  cellMap (Q P hR ε hβ hprim) ⟨f,u⟩

theorem edgeLength_positive (f : E P hR ε hβ hprim (F:=F)) :
    0<edgeLength P hR ε hβ hprim f := Piece.positive _ _ _ _

include B

theorem pieceLength_eq (p : Piece (lo ε) (hi ε) F)
    (f : E P hR ε hβ hprim (F:=F))
    (hf : Q P hR ε hβ hprim (Piece.point _ _ _ p (1/2))=f.val) :
    Piece.length _ _ _ p=edgeLength P hR ε hβ hprim f := by
  have he := (B.exact _ _).mpr ⟨Piece.point_valid _ _ _ B.presentation p (by norm_num),
    Piece.point_valid _ _ _ B.presentation (representative _ f) (by norm_num),
    hf.trans (representative_mid _ f).symm⟩
  exact (Piece.related_parameter _ _ _ B.presentation p (representative _ f)
    (by norm_num) (by norm_num) he).2.1

theorem vertex_iff_cut {x : Mark S×ℝ} (hx : domain (lo ε) (hi ε) x) :
    Q P hR ε hβ hprim x∈vertices (F:=F) (l:=lo ε) (r:=hi ε) (Q P hR ε hβ hprim) ↔
      x∈cuts (lo ε) (hi ε) F := by
  constructor
  · rintro ⟨y,hy,he⟩
    exact (cut_saturated _ _ _ B.presentation ((B.exact _ _).mpr
      ⟨cuts_valid _ _ _ B.presentation hy,hx,he⟩)).mp hy
  · intro h
    exact ⟨x,h,rfl⟩

include hε hsmall in
/-- A flow at a vertex can advance a whole actual edge. The next
cut is strictly to the right and no earlier cut is skipped. -/
theorem step_exists (T : LocalHull S) (a : ℝ) (v : V P hR ε hβ hprim (F:=F))
    (hv : flow P hR ε T a=v.val) :
    ∃ (b : ℝ) (f : E P hR ε hβ hprim (F:=F)),
      a<b ∧ v=src _ f ∧ b-a=edgeLength P hR ε hβ hprim f ∧
      (∀ u : C4AffineGraph.I, flow P hR ε T (a+(b-a)*(u:ℝ))=pointCell P hR ε hβ hprim f u) := by
  obtain ⟨m,c,hx,hchart⟩ := right_chart P hR ε hβ hprim hε hsmall T a
  let t := a-c
  have ht : domain (lo ε) (hi ε) (m,t) := ⟨hx.1,hx.2.le⟩
  have hq := hchart t ht
  rw [show c+t=a by dsimp [t]; ring,hv] at hq
  have hcut : (m,t)∈cuts (lo ε) (hi ε) F :=
    (vertex_iff_cut P hR ε hβ hprim B ht).mp (by
      change quotientMark P hR ε hβ hprim (m,t) ∈ _
      rw [← hq]
      exact v.property)
  let C : Set ℝ := {z | (m,z)∈cuts (lo ε) (hi ε) F}
  have hC : C.Finite := (cuts_finite _ _ _ B.finite).preimage
    (fun x _ y _ he=>congrArg Prod.snd he)
  let A := C∩Ioi t
  have hA := hC.subset (show A⊆C from inter_subset_left)
  obtain ⟨z,hz,hmin⟩ := Set.exists_min_image A id hA
    ⟨hi ε m,(chart_end_cuts _ _ _ B.presentation m).2,hx.2⟩
  have hcon : Consecutive (lo ε) (hi ε) F m t z :=
    ⟨hz.2,hcut,hz.1,fun y hy hyc=>(not_lt_of_ge (hmin y ⟨hyc,hy.1⟩)) hy.2⟩
  let p : Piece (lo ε) (hi ε) F := ⟨(m,t,z),hcon⟩
  let f : E P hR ε hβ hprim (F:=F) := ⟨Q P hR ε hβ hprim (Piece.point _ _ _ p (1/2)),mem_range_self p⟩
  have hlen := pieceLength_eq P hR ε hβ hprim B p f rfl
  refine ⟨c+z,f,by dsimp [t] at hcon; linarith [hcon.1],?_,?_,?_⟩
  · apply Subtype.ext
    change v.val=Q P hR ε hβ hprim (Piece.point _ _ _ (representative _ f) 0)
    rw [← representative_path _ B p f rfl 0 (by simp),Piece.point_zero]
    exact hq
  · change _=edgeLength P hR ε hβ hprim f
    rw [← hlen]
    change c+z-a=z-(a-c)
    ring
  · intro u
    have he : a+(c+z-a)*(u:ℝ)=c+(Piece.point _ _ _ p u).2 := by
      change a+(c+z-a)*(u:ℝ)=c+(t+(z-t)*(u:ℝ))
      dsimp [t]; ring
    rw [he]
    have hvalid := Piece.point_valid _ _ _ B.presentation p u.property
    rw [hchart _ hvalid]
    exact representative_path _ B p f rfl u u.property

include hε hsmall in
theorem flow_path (T : LocalHull S) {a b : ℝ}
    (hab : a≤b) (v w : V P hR ε hβ hprim (F:=F))
    (hv : flow P hR ε T a=v.val) (hw : flow P hR ε T b=w.val) :
    ∃ p : List (E P hR ε hβ hprim (F:=F)),
      Trace (src _) (tgt _) Subtype.val (pointCell P hR ε hβ hprim)
        (flow P hR ε T) a b v w p ∧
      (p.map (edgeLength P hR ε hβ hprim)).sum=b-a := by
  let L := range (fun f : E P hR ε hβ hprim (F:=F) => edgeLength P hR ε hβ hprim f)
  letI : Finite (E P hR ε hβ hprim (F:=F)) := (edges_finite _ B).to_subtype
  have hfin : L.Finite := finite_range _
  obtain ⟨δ,hδ,hmin⟩ : ∃ δ>0, ∀ f : E P hR ε hβ hprim (F:=F), δ≤edgeLength P hR ε hβ hprim f := by
    by_cases hn : L.Nonempty
    · obtain ⟨z,⟨f,rfl⟩,hm⟩ := Set.exists_min_image L id hfin hn
      exact ⟨_,edgeLength_positive P hR ε hβ hprim f,fun g=>hm _ (mem_range_self g)⟩
    · refine ⟨1,zero_lt_one,fun f=>False.elim (hn ⟨_,mem_range_self f⟩)⟩
  obtain ⟨N,hN⟩ := exists_nat_ge ((b-a)/δ)
  have hbound : b-a≤(N:ℝ)*δ := (div_le_iff₀ hδ).mp hN
  clear hN
  induction N generalizing a v with
  | zero =>
    have he : a=b := by norm_num at hbound; linarith
    subst a
    have he : v=w := Subtype.ext (hv.symm.trans hw)
    subst v
    exact ⟨[],.nil b w hw,by simp⟩
  | succ N ih =>
    by_cases he : a=b
    · subst a
      have he : v=w := Subtype.ext (hv.symm.trans hw)
      subst v
      exact ⟨[],.nil b w hw,by simp⟩
    have hlt := lt_of_le_of_ne hab he
    obtain ⟨c,f,hac,rfl,hlen,hparam⟩ := step_exists P hR ε hβ hprim hε hsmall B T a v hv
    have hcb : c≤b := by
      by_contra! h
      let u := (b-a)/(c-a)
      have hu : u∈Ioo (0:ℝ) 1 :=
        ⟨div_pos (sub_pos.mpr hlt) (sub_pos.mpr hac),(div_lt_iff₀ (sub_pos.mpr hac)).mpr (by linarith)⟩
      have he : a+(c-a)*u=b := by
        dsimp [u]; rw [mul_comm (c-a),div_mul_cancel₀ _ (sub_pos.mpr hac).ne']; ring
      have hp := hparam ⟨u,hu.1.le,hu.2.le⟩
      change flow P hR ε T (a+(c-a)*u)=_ at hp
      rw [he,hw] at hp
      apply interior_not_vertex _ B f hu
      change w.val=Q P hR ε hβ hprim (Piece.point _ _ _ (representative _ f) u) at hp
      rw [← hp]
      exact w.property
    have hc : flow P hR ε T c=(tgt _ f).val := by
      have h := hparam Psc.H4OpenStars.oneI
      simpa [Psc.H4OpenStars.oneI,pointCell,cellMap,tgt] using h
    have hrest : b-c≤(N:ℝ)*δ := by
      have hδ' := hmin f
      rw [← hlen] at hδ'
      push_cast at hbound
      nlinarith
    obtain ⟨p,hp,hsum⟩ := ih hcb (tgt _ f) hc hrest
    exact ⟨f::p,.cons f hac hparam hp,by simp only [List.map_cons,List.sum_cons]; linarith⟩

end Subdivided
end Psc.C4ActualFlowPaths


namespace Psc.C4AffineOpenStars
open Function Set Topology
open Psc.C4AffineSegments Psc.C4AffineSubdivision Psc.C4AffineGraph
variable {M K : Type*} [Finite M] [TopologicalSpace K]
variable {l r : M→ℝ} {F : Set (Segment M)}
variable (q : M×ℝ→K)

def liftKey : Key (l:=l) (r:=r) (F:=F) q →
    Vertex (l:=l) (r:=r) (F:=F) q ⊕ (Edge (l:=l) (r:=r) (F:=F) q×ℝ)
  | .inl v => .inl v
  | .inr (e,u) => .inr (e,u.val)

theorem liftKey_injective : Injective (liftKey (l:=l) (r:=r) (F:=F) q) := by
  rintro (a|⟨e,u⟩) (b|⟨f,v⟩) h <;>
    simp only [liftKey,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at h
  · exact congrArg Sum.inl h
  · contradiction
  · contradiction
  · exact congrArg Sum.inr (Prod.ext h.1 (Subtype.ext h.2))

theorem liftKey_key (c : Cells (l:=l) (r:=r) (F:=F) q) :
    liftKey q (key q c)=Psc.H4OpenStars.cellKey (src q) (tgt q) c := by
  classical
  by_cases h0 : (c.2:ℝ)=0
  · simp [key,liftKey,Psc.H4OpenStars.cellKey,h0]
  · by_cases h1 : (c.2:ℝ)=1
    · simp [key,liftKey,Psc.H4OpenStars.cellKey,h0,h1]
    · simp [key,liftKey,Psc.H4OpenStars.cellKey,h0,h1]

/-- The open-star presentation uses precisely the actual quotient map
and edge/vertex identities of the refined affine graph. -/
noncomputable def presentation [T2Space K]
    [Fintype (Vertex (l:=l) (r:=r) (F:=F) q)]
    [Fintype (Edge (l:=l) (r:=r) (F:=F) q)]
    (B : Binding (l:=l) (r:=r) (F:=F) q)
    (hn : ∀ e : Edge (l:=l) (r:=r) (F:=F) q,src q e≠tgt q e) :
    Psc.H4OpenStars.Presentation (K:=K) (src (l:=l) (r:=r) (F:=F) q) (tgt (l:=l) (r:=r) (F:=F) q) where
  q := cellMap q
  quotient := by
    letI : CompactSpace (Icc (0:ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    letI : CompactSpace (Cells (l:=l) (r:=r) (F:=F) q) := inferInstance
    exact IsQuotientMap.of_surjective_continuous (cellMap_surjective q B) (cellMap_continuous q B)
  exact_key c d := by
    rw [exact_gluing q B,← liftKey_key q c,← liftKey_key q d]
    exact (liftKey_injective q).eq_iff.symm
  no_loop := hn
  vertex_incident := vertex_incident q B

end Psc.C4AffineOpenStars


namespace Psc.C4GraphPathCech
open Function Set
open Psc.GraphCohomology Psc.H4Cech Psc.H4Cech.Cover
open Psc.H4OpenStars Psc.H4Subdivision
open Psc.H4PartitionNaturality Psc.H4PartitionAssembly
open Psc.H4AlignedBinding Psc.C4OrientedTrace

variable {V E : Type*} [Fintype V] [Fintype E] (s t : E→V)

/-- The occurrence word, together with its vertex map and composability. -/
structure PathMap where
  vertex : V→V
  word : E→List E
  walk : ∀ e, Walk s t (vertex (s e)) (vertex (t e)) (word e)

variable {s t}

/-- The actual occurrence-count transpose on cochains. Repeated
occurrences count repeatedly; no transient edge is discarded. -/
def PathMap.cochain (A : PathMap s t) : (E→ℚ) →ₗ[ℚ] (E→ℚ) where
  toFun c e := ((A.word e).map c).sum
  map_add' c d := by
    funext e
    change ((A.word e).map (fun f=>c f+d f)).sum=((A.word e).map c).sum+((A.word e).map d).sum
    induction A.word e with
    | nil => simp
    | cons f p ih => simp only [List.map_cons,List.sum_cons,Pi.add_apply] at *; linarith
  map_smul' k c := by
    funext e
    change ((A.word e).map (fun f=>k*c f)).sum=_
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    induction A.word e with
    | nil => simp
    | cons f p ih => simp only [List.map_cons,List.sum_cons] at *; rw [ih]; ring

theorem PathMap.coboundary (A : PathMap s t) (a : V→ℚ) :
    A.cochain (GraphCohomology.coboundary s t a)=
      GraphCohomology.coboundary s t (a∘A.vertex) := by
  funext e
  exact Walk.telescope (A.walk e) a

noncomputable def PathMap.h1 (A : PathMap s t) : H1 s t →ₗ[ℚ] H1 s t :=
  (LinearMap.range (GraphCohomology.coboundary s t)).mapQ
    (LinearMap.range (GraphCohomology.coboundary s t)) A.cochain (by
      rintro x ⟨a,rfl⟩
      exact ⟨a∘A.vertex,(A.coboundary a).symm⟩)

@[simp] theorem PathMap.h1_mk (A : PathMap s t) (c : E→ℚ) :
    A.h1 (Submodule.Quotient.mk c)=Submodule.Quotient.mk (A.cochain c) := rfl

variable {K : Type*} [TopologicalSpace K]
variable (P : Presentation (K:=K) s t) (vpoint : V→K)
variable (hzero : ∀ e, P.q ⟨e,zeroI⟩=vpoint (s e))
variable (hone : ∀ e, P.q ⟨e,oneI⟩=vpoint (t e))

noncomputable def vertexLabel (n : ℕ) (v : V) : Fin (starCover s t P n).n :=
  Fintype.equivFin (SubV V E n) (.inl v)

noncomputable def edgeLabel (n : ℕ) (e : E) (j : ℕ) : Fin (starCover s t P n).n :=
  Fintype.equivFin (SubV V E n) (vertexAt s t n e j)

theorem edgeLabel_zero (n : ℕ) (e : E) :
    edgeLabel P n e 0=vertexLabel P n (s e) := by
  unfold edgeLabel vertexLabel
  rw [H4OpenStars.vertexAt_zero]

theorem edgeLabel_end (n : ℕ) (e : E) :
    edgeLabel P n e (n+1)=vertexLabel P n (t e) := by
  unfold edgeLabel vertexLabel
  rw [H4OpenStars.vertexAt_end]

include hzero hone in
theorem vertex_mem_star (n : ℕ) (v : V) (i : Fin (starCover s t P n).n) :
    vpoint v∈(starCover s t P n).sets i ↔ i=vertexLabel P n v := by
  let idx : SubV V E n ≃ Fin (starCover s t P n).n := Fintype.equivFin _
  obtain ⟨e,he|he⟩ := P.vertex_incident v
  · rw [← he,← hzero]
    change P.q ⟨e,zeroI⟩ ∈ star s t P n (idx.symm i) ↔ i=idx (.inl (s e))
    rw [H4OpenStars.mem_star,near_zero]
    exact ⟨fun h => by rw [← h,idx.apply_symm_apply],
      fun h => by rw [h,idx.symm_apply_apply]⟩
  · rw [← he,← hone]
    change P.q ⟨e,oneI⟩ ∈ star s t P n (idx.symm i) ↔ i=idx (.inl (t e))
    rw [H4OpenStars.mem_star,near_one]
    exact ⟨fun h => by rw [← h,idx.apply_symm_apply],
      fun h => by rw [h,idx.symm_apply_apply]⟩

noncomputable def edgeIntegral
    (c : Fin (starCover s t P 2).n → Fin (starCover s t P 2).n → ℚ) (e : E) :=
  ∑ j : Fin 3, c (starSrc s t P 2 (e,j)) (starTgt s t P 2 (e,j))

theorem edgeIntegral_walk
    (c : Fin (starCover s t P 2).n → Fin (starCover s t P 2).n → ℚ) (e : E) :
    walkSum c (edgeLabel P 2 e) 3=edgeIntegral P c e := by
  rw [walkSum,← Fin.sum_univ_eq_sum_range]
  rfl

/-- The three open-star subedges of one affine traversal, without
pauses or reordering. -/
noncomputable def edgeChain (g : ℝ→K) {a b : ℝ} (hab : a<b) (e : E)
    (h : ∀ u : I, g (a+(b-a)*(u:ℝ))=P.q ⟨e,u⟩) :
    Chain (starCover s t P 2) g a b (vertexLabel P 2 (s e)) (vertexLabel P 2 (t e)) := by
  refine {
    count := 3
    time := fun j => a+(b-a)*(j:ℝ)/3
    label := edgeLabel P 2 e
    start := by simp
    finish := by norm_num
    first := edgeLabel_zero P 2 e
    last := edgeLabel_end P 2 e
    strict := ?_
    inside := ?_}
  · intro i j hij hj
    have h : (i:ℝ)<j := by exact_mod_cast hij
    nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr h)]
  · intro j hj x hl hr
    let u := (x-a)/(b-a)
    have hd : 0<b-a := sub_pos.mpr hab
    have hj0 : 0≤(j:ℝ) := Nat.cast_nonneg _
    have hj1 : ((j+1:ℕ):ℝ)≤3 := by exact_mod_cast (show j+1≤3 by omega)
    have hux : x=a+(b-a)*u := by dsimp [u]; rw [mul_comm (b-a),div_mul_cancel₀ _ hd.ne']; ring
    have hu : u∈Icc (0:ℝ) 1 := by
      have hax : a≤x := by nlinarith [mul_nonneg hd.le hj0]
      have hxb : x≤b := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hj1)]
      exact ⟨div_nonneg (sub_nonneg.mpr hax) hd.le,(div_le_iff₀ hd).mpr (by linarith)⟩
    have hlow : (j:ℝ)<3*u := by
      rw [show 3*u=3*(x-a)/(b-a) by dsimp [u]; ring]
      exact (lt_div_iff₀ hd).mpr (by nlinarith)
    have hhigh : 3*u<((j+1:ℕ):ℝ) := by
      rw [show 3*u=3*(x-a)/(b-a) by dsimp [u]; ring]
      exact (div_lt_iff₀ hd).mpr (by nlinarith)
    let p : I := ⟨u,hu⟩
    rw [hux,h p]
    constructor
    · change P.q ⟨e,p⟩ ∈ star s t P 2
        ((Fintype.equivFin (SubV V E 2)).symm (Fintype.equivFin _ (vertexAt s t 2 e j)))
      rw [Equiv.symm_apply_apply,H4OpenStars.mem_star]
      refine ⟨j,by omega,rfl,?_⟩
      change |3*u-(j:ℝ)|<1
      rw [abs_lt]
      push_cast at hhigh
      constructor <;> linarith
    · change P.q ⟨e,p⟩ ∈ star s t P 2
        ((Fintype.equivFin (SubV V E 2)).symm (Fintype.equivFin _ (vertexAt s t 2 e (j+1))))
      rw [Equiv.symm_apply_apply,H4OpenStars.mem_star]
      refine ⟨j+1,by omega,rfl,?_⟩
      change |3*u-((j+1:ℕ):ℝ)|<1
      rw [abs_lt]
      push_cast at hhigh ⊢
      constructor <;> linarith
  
/-- Every ordered geometric trace supplies an actual open-star
partition, and its sum is the sum over the literal edge occurrences.
This is the missing finite cochain equality, derived for all cocycles. -/
theorem trace_partition {g : ℝ→K} {a b : ℝ} {v w : V} {p : List E}
    (h : Trace s t vpoint (fun e u=>P.q ⟨e,u⟩) g a b v w p) :
    ∃ C : Chain (starCover s t P 2) g a b (vertexLabel P 2 v) (vertexLabel P 2 w),
      ∀ c, walkSum c C.label C.count=(p.map (edgeIntegral P c)).sum := by
  induction h with
  | nil x v _ =>
    exact ⟨H4PartitionAssembly.singleton (U:=starCover s t P 2) (g:=g) (vertexLabel P 2 v),fun c=>by simp [H4PartitionAssembly.singleton,walkSum]⟩
  | @cons a b d v p e hab hp htail ih =>
    obtain ⟨C,hC⟩ := ih
    let B := edgeChain P g hab e hp
    refine ⟨append B C,fun c=>?_⟩
    rw [← walkSteps_sum,append_steps]
    change stepSum c (walkSteps B.label B.count ++ walkSteps C.label C.count)=_
    rw [show stepSum c (walkSteps B.label B.count ++ walkSteps C.label C.count) =
      stepSum c (walkSteps B.label B.count)+stepSum c (walkSteps C.label C.count) by
        simp [stepSum,List.sum_append],
      walkSteps_sum,walkSteps_sum,hC]
    have he : walkSum c B.label B.count=edgeIntegral P c e :=
      edgeIntegral_walk P c e
    rw [he]
    rfl

variable [Nonempty E]
variable (A : PathMap s t) (f : K→K) (hf : Continuous f)

include hf in
theorem refinement_exists :
    ∃ n≥2, Nonempty (Over (starCover s t P 2) (starCover s t P n) f) := by
  let U := starCover s t P 2
  let W := U.preimage f hf
  obtain ⟨d,hd,h⟩ := star_cofinal s t P W
  obtain ⟨n,hn⟩ := exists_nat_gt (1/d)
  let m := n+2
  have hm : 0<((m+1:ℕ):ℝ) := by positivity
  have hs : 1/((m+1:ℕ):ℝ)<d := by
    apply (div_lt_iff₀ hm).mpr
    have hn' := (div_lt_iff₀ hd).mp hn
    have hle : (n:ℝ)≤((m+1:ℕ):ℝ) := by exact_mod_cast (show n≤m+1 by dsimp [m]; omega)
    nlinarith [mul_le_mul_of_nonneg_right hle hd.le]
  exact ⟨m,by dsimp [m]; omega,⟨(U.preimageOver f hf).comp (h m hs).some⟩⟩

include hzero hone in
/-- A geometric path map on the actual graph induces the same
rational Čech pullback as its integral occurrence-count cochain map. -/
theorem finiteGraphCech_path_natural
    (hvertex : ∀ v, f (vpoint v)=vpoint (A.vertex v))
    (htrace : ∀ e, Trace s t vpoint (fun e u=>P.q ⟨e,u⟩)
      (edgeTrace s t P f e) 0 1 (A.vertex (s e)) (A.vertex (t e)) (A.word e))
    (x : H1 s t) :
    finiteGraphCech s t P (A.h1 x)=pullCech f hf (finiteGraphCech s t P x) := by
  obtain ⟨n,hn,⟨r⟩⟩ := refinement_exists P f hf
  apply finiteGraphCech_natural_of_edgeSums s t P n f hf A.h1 hn r _ x
  intro c
  rw [PathMap.h1_mk]
  congr 1
  funext e
  obtain ⟨C,hC⟩ := trace_partition P vpoint (htrace e)
  have hpos : 0<C.count := by
    by_contra! h
    have h0 : C.count=0 := by omega
    have he := C.finish
    rw [h0,C.start] at he
    norm_num at he
  have hfirst : uniformWalk s t P (starCover s t P 2) f n r e 0=C.label 0 := by
    rw [C.first]
    apply (vertex_mem_star P vpoint hzero hone 2 _ _).mp
    have hs := (vertex_mem_star P vpoint hzero hone n (s e) (vertexLabel P n (s e))).mpr rfl
    have hs' := r.maps _ _ hs
    change f (vpoint (s e))∈(starCover s t P 2).sets (r.index (vertexLabel P n (s e))) at hs'
    rw [hvertex] at hs'
    simpa [uniformWalk,vertexLabel,vertexAt] using hs'
  have hlast : uniformWalk s t P (starCover s t P 2) f n r e (n+1)=C.label C.count := by
    rw [C.last]
    apply (vertex_mem_star P vpoint hzero hone 2 _ _).mp
    have hs := (vertex_mem_star P vpoint hzero hone n (t e) (vertexLabel P n (t e))).mpr rfl
    have hs' := r.maps _ _ hs
    rw [hvertex] at hs'
    simpa [uniformWalk,vertexLabel,vertexAt] using hs'
  rw [uniform_to_aligned s t P _ f n r c e C.label C.time C.count hpos C.strict
    C.start C.finish hfirst hlast C.inside,hC c.val]
  rfl

end Psc.C4GraphPathCech


namespace Psc.C4ActualBondPaths
open Function Set Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.C4AffineCollarCharts Psc.C4AffineSegments Psc.C4AffineSubdivision
open Psc.C4AffinePieces Psc.C4AffineGraph Psc.C4ActualAffineGraph
open Psc.C4CollarChainBound Psc.C4CollarChainQuotient Psc.C4StackInverseLimit
open Psc.C4ForwardRefinement Psc.C4LengthGrid Psc.C4ActualFlowPaths
open Psc.C4OrientedTrace Psc.C4GraphPathCech

theorem trace_congr {V E K : Type*} {s t : E→V} {vp : V→K} {cell : E→C4AffineGraph.I→K}
    {g g' : ℝ→K} {a b : ℝ} {v w : V} {p : List E}
    (h : Trace s t vp cell g a b v w p)
    (he : ∀ x∈Icc a b,g' x=g x) : Trace s t vp cell g' a b v w p := by
  induction h with
  | nil x v h => exact .nil x v ((he x ⟨le_rfl,le_rfl⟩).trans h)
  | @cons a b c v p e hab hparam htail ih =>
    have hbc := htail.order
    refine .cons e hab (fun u=>?_ ) (ih (fun x hx=>he x ⟨hab.le.trans hx.1,hx.2⟩))
    have hx : a+(b-a)*(u:ℝ)∈Icc a c := by
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) u.property.1]
      · have hh : a+(b-a)*(u:ℝ)≤b := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr u.property.2)]
        exact hh.trans hbc
    rw [he _ hx,hparam]

variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S:=S)))
variable (ε : ℝ) (hβ : 1<S.β) {e : ℕ}
variable (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)
variable (hε : 0<ε)

noncomputable abbrev qm := quotientMark P hR ε hβ hprim
noncomputable abbrev bondMap := chainBond P hR hβ hε.le

/-- A concrete forward subdivision of the actual chain quotient. -/
structure ForwardGraph where
  F : Set (Segment (Mark S))
  binding : Binding (l:=lo ε) (r:=hi ε) (F:=F) (qm P hR ε hβ hprim)
  forward : MapsTo (bondMap P hR ε hβ hε)
    (vertices (l:=lo ε) (r:=hi ε) (F:=F) (qm P hR ε hβ hprim))
    (vertices (l:=lo ε) (r:=hi ε) (F:=F) (qm P hR ε hβ hprim))
  loopFree : ∀ f : Edge (l:=lo ε) (r:=hi ε) (F:=F) (qm P hR ε hβ hprim),src _ f≠tgt _ f

theorem forwardGraph_exists {d : ℕ} (hd : 0<d) (hg : ε∈grid S d)
    (hsmall : ∀ a, 2*ε<S.ℓ a)
    (hno : NoSmallDenseShift S (ε/2)) :
    Nonempty (ForwardGraph P hR ε hβ hprim hε) := by
  obtain ⟨F,B,hf,hn⟩ := actual_forward_subdivision P hR ε hβ hprim hd hg hε hsmall hno
  exact ⟨⟨F,B,hf,hn⟩⟩

variable {P hR ε hβ hprim hε}
variable (G : ForwardGraph P hR ε hβ hprim hε)

abbrev ForwardGraph.V := Vertex (l:=lo ε) (r:=hi ε) (F:=G.F) (qm P hR ε hβ hprim)
abbrev ForwardGraph.E := Edge (l:=lo ε) (r:=hi ε) (F:=G.F) (qm P hR ε hβ hprim)
noncomputable abbrev ForwardGraph.source (f : G.E) : G.V := src (qm P hR ε hβ hprim) f
noncomputable abbrev ForwardGraph.target (f : G.E) : G.V := tgt (qm P hR ε hβ hprim) f

noncomputable def ForwardGraph.vertexFintype : Fintype G.V :=
  (vertices_finite _ G.binding).fintype

noncomputable def ForwardGraph.edgeFintype : Fintype G.E :=
  (edges_finite _ G.binding).fintype

noncomputable def ForwardGraph.vertexMap (v : G.V) : G.V :=
  ⟨bondMap P hR ε hβ hε v.val,G.forward v.property⟩

noncomputable def ForwardGraph.cell (f : G.E) (u : C4AffineGraph.I) : ChainCollar P hR ε :=
  cellMap (qm P hR ε hβ hprim) ⟨f,u⟩

include hε in
theorem inflate_mark (m : Mark S) (x : ℝ) :
    bondMap P hR ε hβ hε (qm P hR ε hβ hprim (m,x)) =
      flow P hR ε (PeriodicPartnerLocalTopology.inflate S (markAnchor hβ hprim m)) (S.β*x) := by
  change chainProject P hR ε (PeriodicPartnerLocalTopology.inflate S
    (PeriodicPartnerLocalTopology.translate S x (markAnchor hβ hprim m)))=_
  apply congrArg (chainProject P hR ε)
  exact LocalHull.ext (inflateH_translate x (markAnchor hβ hprim m).toHull)

noncomputable def ForwardGraph.bondTrace (f : G.E) (x : ℝ) : ChainCollar P hR ε :=
  bondMap P hR ε hβ hε (G.cell f ⟨Psc.H4CellularGeometry.clamp x,Psc.H4CellularGeometry.clamp_mem x⟩)

/-- Actual geometric inflation of an entire refined edge traces a
positive ordered word of actual refined edges, with the expected
expanded physical length. The endpoints are in the forward cut set. -/
theorem bond_trace_exists (hsmall : ∀ a, 2*ε<S.ℓ a) (f : G.E) :
    ∃ p : List G.E,
      Trace G.source G.target Subtype.val G.cell (G.bondTrace f) 0 1
        (G.vertexMap (G.source f)) (G.vertexMap (G.target f)) p ∧
      (p.map (edgeLength P hR ε hβ hprim)).sum =
        S.β*edgeLength P hR ε hβ hprim f := by
  let p := representative (qm P hR ε hβ hprim) f
  let m := Piece.mark (lo ε) (hi ε) G.F p
  let a := Piece.start (lo ε) (hi ε) G.F p
  let b := Piece.finish (lo ε) (hi ε) G.F p
  let T := PeriodicPartnerLocalTopology.inflate S (markAnchor hβ hprim m)
  let D := S.β*(b-a)
  have hab : a<b := p.property.1
  have hpos : 0<D := mul_pos S.β_pos (sub_pos.mpr hab)
  have h0 : flow P hR ε T (S.β*a)=(G.vertexMap (G.source f)).val := by
    change _=bondMap P hR ε hβ hε (qm P hR ε hβ hprim (Piece.point _ _ _ p 0))
    rw [Piece.point_zero,inflate_mark]
  have h1 : flow P hR ε T (S.β*b)=(G.vertexMap (G.target f)).val := by
    change _=bondMap P hR ε hβ hε (qm P hR ε hβ hprim (Piece.point _ _ _ p 1))
    rw [Piece.point_one,inflate_mark]
  obtain ⟨w,hw,hlen⟩ := flow_path P hR ε hβ hprim hε hsmall G.binding T
    (mul_le_mul_of_nonneg_left hab.le S.β_pos.le) _ _ h0 h1
  have hre := hw.reparam (S.β*a) D hpos
  have hfirst : (S.β*a-S.β*a)/D=0 := by simp
  have hlast : (S.β*b-S.β*a)/D=1 := by
    apply (div_eq_iff hpos.ne').mpr
    dsimp [D]; ring
  rw [hfirst,hlast] at hre
  refine ⟨w,trace_congr hre ?_,?_⟩
  · intro x hx
    have hc : Psc.H4CellularGeometry.clamp x=x := by
      simp [Psc.H4CellularGeometry.clamp,min_eq_right hx.2,max_eq_right hx.1]
    change bondMap P hR ε hβ hε (qm P hR ε hβ hprim
      (Piece.point _ _ _ p (Psc.H4CellularGeometry.clamp x)))=_
    rw [hc]
    change bondMap P hR ε hβ hε (qm P hR ε hβ hprim (m,a+(b-a)*x))=
      flow P hR ε T (S.β*a+D*x)
    rw [inflate_mark]
    congr 1
    dsimp [D]; ring
  · rw [hlen]
    change S.β*b-S.β*a=S.β*(b-a)
    ring

noncomputable def ForwardGraph.pathMap (hsmall : ∀ a, 2*ε<S.ℓ a) :
    PathMap G.source G.target where
  vertex := G.vertexMap
  word f := (bond_trace_exists G hsmall f).choose
  walk f := (bond_trace_exists G hsmall f).choose_spec.1.walk

theorem ForwardGraph.pathMap_trace (hsmall : ∀ a, 2*ε<S.ℓ a) (f : G.E) :
    Trace G.source G.target Subtype.val G.cell (G.bondTrace f) 0 1
      ((G.pathMap hsmall).vertex (G.source f)) ((G.pathMap hsmall).vertex (G.target f))
      ((G.pathMap hsmall).word f) :=
  (bond_trace_exists G hsmall f).choose_spec.1

theorem ForwardGraph.pathMap_length (hsmall : ∀ a, 2*ε<S.ℓ a) (f : G.E) :
    (((G.pathMap hsmall).word f).map (edgeLength P hR ε hβ hprim)).sum =
      S.β*edgeLength P hR ε hβ hprim f :=
  (bond_trace_exists G hsmall f).choose_spec.2

open Psc.H4OpenStars Psc.GraphCohomology Psc.H4Cech Psc.H4Cech.Cover

noncomputable def ForwardGraph.presentation (hno : NoSmallDenseShift S (ε/2)) :
    Psc.H4OpenStars.Presentation (K:=ChainCollar P hR ε) G.source G.target := by
  letI : T2Space (ChainCollar P hR ε) := chainCollarHausdorff P hR hβ hε hno
  letI := G.vertexFintype
  letI := G.edgeFintype
  exact C4AffineOpenStars.presentation _ G.binding G.loopFree

theorem ForwardGraph.edgeNonempty : Nonempty G.E := by
  obtain ⟨c,_⟩ := cellMap_surjective _ G.binding
    (qm P hR ε hβ hprim (.inl 0,ε))
  exact ⟨c.1⟩

noncomputable def ForwardGraph.stageIso (hno : NoSmallDenseShift S (ε/2)) :
    H1 G.source G.target ≃ₗ[ℚ] CechH1 (ChainCollar P hR ε) := by
  letI := G.vertexFintype
  letI := G.edgeFintype
  letI := G.edgeNonempty
  exact finiteGraphCech G.source G.target (G.presentation hno)

noncomputable def ForwardGraph.operator (hsmall : ∀ a, 2*ε<S.ℓ a) :
    H1 G.source G.target →ₗ[ℚ] H1 G.source G.target := by
  letI := G.vertexFintype
  letI := G.edgeFintype
  exact (G.pathMap hsmall).h1

/-- The finite-stage naturality square, with the actual geometric bond
on one side and the literal path occurrence operator on the other. -/
theorem ForwardGraph.stage_natural (hsmall : ∀ a, 2*ε<S.ℓ a)
    (hno : NoSmallDenseShift S (ε/2)) (x : H1 G.source G.target) :
    G.stageIso hno (G.operator hsmall x) =
      pullCech (bondMap P hR ε hβ hε) (continuous_chainBond P hR hβ hε.le) (G.stageIso hno x) := by
  letI := G.vertexFintype
  letI := G.edgeFintype
  letI := G.edgeNonempty
  exact finiteGraphCech_path_natural (G.presentation hno) Subtype.val
    (fun _=>rfl) (fun _=>rfl) (G.pathMap hsmall) (bondMap P hR ε hβ hε)
    (continuous_chainBond P hR hβ hε.le) (fun _=>rfl)
    (G.pathMap_trace hsmall) x

end Psc.C4ActualBondPaths


namespace Psc.C4ActualStackCech
set_option maxHeartbeats 2000000
open Function Set Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.C4StackRelation Psc.C4StackLiftDescent Psc.C4StackCechInjection
open Psc.C4CollarChainBound Psc.C4CollarChainQuotient Psc.C4StackInverseLimit
open Psc.C4ActualBondPaths Psc.C4GraphPathCech
open Psc.H4Cech Psc.H4Cech.Cover Psc.BDInverseLimit Psc.GraphCohomology Psc.BDCohomology

variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S:=S))) (hβ : 1<S.β)
variable {ε : ℝ} (hε : 0<ε) (hno : NoSmallDenseShift S (ε/2))

noncomputable def stackHomeomorph : StackHull P hR ≃ₜ StackHull P hR := by
  letI : CompactSpace (StackHull P hR) := stackCompact P hR
  letI : T2Space (StackHull P hR) := stackHausdorff P hR hβ
  exact (continuous_stackInflate P hR hβ).homeoOfEquivCompactToT2
    (f:=Equiv.ofBijective _ (bijective_stackInflate P hR))

theorem stackHomeomorph_apply (x : StackHull P hR) :
    stackHomeomorph P hR hβ x=stackInflate P hR x := rfl

noncomputable def stageZero (x : StackHull P hR) : ChainCollar P hR ε :=
  (stackHistoryHomeomorph P hR hβ hε hno x).val 0

theorem stageZero_projection (T : LocalHull S) :
    stageZero P hR hβ hε hno (stackProjection P hR T)=chainProject P hR ε T := rfl

theorem stageZero_continuous :
    Continuous (stageZero P hR hβ hε hno) := by
  exact ((continuous_apply 0).comp continuous_subtype_val).comp
    (stackHistoryHomeomorph P hR hβ hε hno).continuous

theorem stageZero_surjective : Surjective (stageZero P hR hβ hε hno) := by
  intro y
  obtain ⟨T,hT⟩ := chainProject_surjective P hR ε y
  exact ⟨stackProjection P hR T,hT⟩

theorem stageZero_bond (x : StackHull P hR) :
    bondMap P hR ε hβ hε (stageZero P hR hβ hε hno x)=
      stageZero P hR hβ hε hno (stackHomeomorph P hR hβ x) := by
  obtain ⟨T,rfl⟩ := Quotient.exists_rep x
  rfl

theorem inverse_projection (T : LocalHull S) :
    (stackHomeomorph P hR hβ).symm (stackProjection P hR T)=
      stackProjection P hR ((inflateHomeomorph S hR).symm T) := by
  apply (stackHomeomorph P hR hβ).injective
  rw [Homeomorph.apply_symm_apply,stackHomeomorph_apply]
  change stackProjection P hR T=stackProjection P hR
    (inflateHomeomorph S hR ((inflateHomeomorph S hR).symm T))
  rw [Homeomorph.apply_symm_apply]

theorem inverse_projection_iterate (T : LocalHull S) (n : ℕ) :
    ((stackHomeomorph P hR hβ).symm : StackHull P hR→StackHull P hR)^[n]
      (stackProjection P hR T)=
      stackProjection P hR (((inflateHomeomorph S hR).symm : LocalHull S→LocalHull S)^[n] T) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',ih,inverse_projection]

theorem stage_history (x : StackHull P hR) (n : ℕ) :
    stage (stackHomeomorph P hR hβ) (stageZero P hR hβ hε hno) n x =
      (stackHistoryHomeomorph P hR hβ hε hno x).val n := by
  obtain ⟨T,rfl⟩ := Quotient.exists_rep x
  change stageZero P hR hβ hε hno
    (((stackHomeomorph P hR hβ).symm : StackHull P hR→StackHull P hR)^[n]
      (stackProjection P hR T))=_
  rw [inverse_projection_iterate,stageZero_projection]
  rfl

theorem stages_separate (x y : StackHull P hR)
    (h : ∀ n, stage (stackHomeomorph P hR hβ) (stageZero P hR hβ hε hno) n x =
      stage (stackHomeomorph P hR hβ) (stageZero P hR hβ hε hno) n y) : x=y := by
  apply (stackHistoryHomeomorph P hR hβ hε hno).injective
  apply Subtype.ext
  funext n
  simpa only [stage_history] using h n

noncomputable abbrev actualPull :=
  pullCech (bondMap P hR ε hβ hε) (continuous_chainBond P hR hβ hε.le)

/-- The ordinary inverse-history Čech continuity theorem, now instantiated
on the actual global stack quotient and its actual local chain quotient. -/
noncomputable def stackCechLimit :
    StationaryLim (actualPull P hR hβ hε) ≃ₗ[ℚ] CechH1 (StackHull P hR) := by
  letI : CompactSpace (StackHull P hR) := stackCompact P hR
  letI : T2Space (ChainCollar P hR ε) := chainCollarHausdorff P hR hβ hε hno
  exact cechContinuity (bondMap P hR ε hβ hε) (stackHomeomorph P hR hβ)
    (stageZero P hR hβ hε hno) (stageZero_bond P hR hβ hε hno)
    (stageZero_continuous P hR hβ hε hno) (stageZero_surjective P hR hβ hε hno)
    (continuous_chainBond P hR hβ hε.le) (stages_separate P hR hβ hε hno)

theorem stackCechLimit_equivariant (z : StationaryLim (actualPull P hR hβ hε)) :
    stackCechLimit P hR hβ hε hno
      (stationMap _ _ (actualPull P hR hβ hε) (fun _=>rfl) z)=
    pullCech (stackInflate P hR) (continuous_stackInflate P hR hβ)
      (stackCechLimit P hR hβ hε hno z) := by
  letI : CompactSpace (StackHull P hR) := stackCompact P hR
  letI : T2Space (ChainCollar P hR ε) := chainCollarHausdorff P hR hβ hε hno
  exact stationaryToHull_equivariant (bondMap P hR ε hβ hε) (stackHomeomorph P hR hβ)
    (stageZero P hR hβ hε hno) (stageZero_bond P hR hβ hε hno)
    (stageZero_continuous P hR hβ hε hno) (continuous_chainBond P hR hβ hε.le) z

variable {e : ℕ} (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)
variable (G : ForwardGraph P hR ε hβ hprim hε)
variable (hsmall : ∀ a, 2*ε<S.ℓ a)

noncomputable abbrev graphPull := G.operator hsmall

/-- The stationary limit of the literal stack graph substitution equals
the actual rational Čech cohomology, with the geometric bonding map bound. -/
noncomputable def stackGraphH1 :
    StationaryLim (graphPull P hR hβ hε hprim G hsmall) ≃ₗ[ℚ] CechH1 (StackHull P hR) :=
  (stationaryEquiv (graphPull P hR hβ hε hprim G hsmall) (actualPull P hR hβ hε)
    (G.stageIso hno) (G.stage_natural hsmall hno)).trans
    (stackCechLimit P hR hβ hε hno)

theorem stackGraphH1_equivariant
    (z : StationaryLim (graphPull P hR hβ hε hprim G hsmall)) :
    stackGraphH1 P hR hβ hε hno hprim G hsmall
      (stationMap _ _ (graphPull P hR hβ hε hprim G hsmall) (fun _=>rfl) z)=
    pullCech (stackInflate P hR) (continuous_stackInflate P hR hβ)
      (stackGraphH1 P hR hβ hε hno hprim G hsmall z) := by
  let A := graphPull P hR hβ hε hprim G hsmall
  let B := actualPull P hR hβ hε
  let i := G.stageIso hno
  let C := stackCechLimit P hR hβ hε hno
  change C (stationMap A B i.toLinearMap (G.stage_natural hsmall hno)
    (stationMap A A A (fun _=>rfl) z)) =
    pullCech (stackInflate P hR) (continuous_stackInflate P hR hβ)
      (C (stationMap A B i.toLinearMap (G.stage_natural hsmall hno) z))
  exact (congrArg C (stationMap_intertwine A B i.toLinearMap
    (G.stage_natural hsmall hno) z)).trans
      (stackCechLimit_equivariant P hR hβ hε hno _)

noncomputable def stackToBD :
    StationaryLim (graphPull P hR hβ hε hprim G hsmall) →ₗ[ℚ] BDH1 (ofSubst S) :=
  (Psc.H4Closure.h4 S hβ hprim hR).symm.toLinearMap.comp
    ((pullCech (stackProjection P hR) (stackProjection P hR).continuous).comp
      (stackGraphH1 P hR hβ hε hno hprim G hsmall).toLinearMap)

theorem stackToBD_injective :
    Injective (stackToBD P hR hβ hε hno hprim G hsmall) :=
  (Psc.H4Closure.h4 S hβ hprim hR).symm.injective.comp
    ((stack_pullCech_injective P hR hβ hprim).comp
      (stackGraphH1 P hR hβ hε hno hprim G hsmall).injective)

/-- The injection is induced by the actual ordinary-to-stack factor
map, and intertwines the actual inflation operators. -/
theorem stackToBD_equivariant
    (z : StationaryLim (graphPull P hR hβ hε hprim G hsmall)) :
    stackToBD P hR hβ hε hno hprim G hsmall
      (stationMap _ _ (graphPull P hR hβ hε hprim G hsmall) (fun _=>rfl) z)=
    stationMap _ _ (bdH1Map (ofSubst S)) (fun _=>rfl)
      (stackToBD P hR hβ hε hno hprim G hsmall z) := by
  let i := Psc.H4Closure.h4 S hβ hprim hR
  apply i.injective
  rw [Psc.H4Closure.h4_equivariant]
  change i (i.symm (pullCech (stackProjection P hR) (stackProjection P hR).continuous
    (stackGraphH1 P hR hβ hε hno hprim G hsmall
      (stationMap _ _ (graphPull P hR hβ hε hprim G hsmall) (fun _=>rfl) z)))) =
    pullCech (PeriodicPartnerLocalTopology.inflate S) (continuous_inflate S)
      (i (i.symm (pullCech (stackProjection P hR) (stackProjection P hR).continuous
        (stackGraphH1 P hR hβ hε hno hprim G hsmall z))))
  rw [i.apply_symm_apply,i.apply_symm_apply,stackGraphH1_equivariant]
  change ((pullCech (stackProjection P hR) (stackProjection P hR).continuous).comp
    (pullCech (stackInflate P hR) (continuous_stackInflate P hR hβ)))
    (stackGraphH1 P hR hβ hε hno hprim G hsmall z) =
    ((pullCech (PeriodicPartnerLocalTopology.inflate S) (continuous_inflate S)).comp
      (pullCech (stackProjection P hR) (stackProjection P hR).continuous))
    (stackGraphH1 P hR hβ hε hno hprim G hsmall z)
  rw [pullCech_comp,pullCech_comp]
  rfl

end Psc.C4ActualStackCech


namespace Psc.C4StackBindingEndpoint
open Function Set Matrix
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalRealization
open Psc.PeriodicPartnerLocalTopology Psc.CoincidenceRank
open Psc.C4ActualEigenphases Psc.C4PhaseDetectionBinding
open Psc.C4LengthGrid Psc.C4ActualBondPaths Psc.C4ActualStackCech
open Psc.C4CollarChainBound Psc.C4StackRelation
open Psc.C4GraphPathCech Psc.C4OrientedTrace
open Psc.GraphCohomology Psc.BDCohomology Psc.H4Cech Psc.H4Cech.Cover

variable (S : LengthSubst (Fin 3))

/-- The grid condition costs no additional dynamical hypothesis:
a sufficiently small collar is selected in the divided length module. -/
theorem exists_grid_collar :
    ∃ (d : ℕ) (ε : ℝ), 0<d ∧ 0<ε ∧ ε∈grid S d ∧ ∀ a, 2*ε<S.ℓ a := by
  let H := ∑ a : Fin 3, 2*S.ℓ 0/S.ℓ a
  have hH : 0≤H := Finset.sum_nonneg (fun a _ => div_nonneg (mul_nonneg (by norm_num) (S.ℓ_pos 0).le) (S.ℓ_pos a).le)
  obtain ⟨d,hd⟩ := exists_nat_gt H
  have hd0 : 0<(d:ℝ) := hH.trans_lt hd
  have hd' : 0<d := by exact_mod_cast hd0
  let ε := S.ℓ 0/(d:ℝ)
  refine ⟨d,ε,hd',div_pos (S.ℓ_pos 0) hd0,?_,?_⟩
  · refine ⟨Pi.single 0 1,single_mem_lattice 0,?_⟩
    rw [dot_single]
    dsimp [ε]
    rw [mul_comm (d:ℝ),div_mul_cancel₀ _ hd0.ne']
  · intro a
    have ha : 2*S.ℓ 0/S.ℓ a≤H :=
      Finset.single_le_sum (fun i _=>div_nonneg (mul_nonneg (by norm_num) (S.ℓ_pos 0).le) (S.ℓ_pos i).le) (Finset.mem_univ a)
    have hh := (div_lt_iff₀ (S.ℓ_pos a)).mp (ha.trans_lt hd)
    change 2*(S.ℓ 0/(d:ℝ))<S.ℓ a
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hd0).mpr (by linarith)

variable {S}
variable (P : PisotData S) (hR : Bijective (inflateH (S:=S))) (hβ : 1<S.β)
variable {e : ℕ} (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)

/-- A source-bound actual stack model, with its collar and proof of
the local chain hypotheses stored separately from the graph data. -/
structure ActualStackBinding where
  ε : ℝ
  positive : 0<ε
  small : ∀ a, 2*ε<S.ℓ a
  noSmall : NoSmallDenseShift S (ε/2)
  graph : ForwardGraph P hR ε hβ hprim positive

theorem binding_of_noSmall (hno : ∀ ε>0, NoSmallDenseShift S ε) :
    Nonempty (ActualStackBinding P hR hβ hprim) := by
  obtain ⟨d,ε,hd,hε,hg,hsmall⟩ := exists_grid_collar S
  have hn := hno (ε/2) (half_pos hε)
  obtain ⟨G⟩ := forwardGraph_exists P hR ε hβ hprim hε hd hg hsmall hn
  exact ⟨⟨ε,hε,hsmall,hn,G⟩⟩

/-- Rank two reduces the geometric input to the existing named
eigenphase-detection theorem. Detection is not introduced as an axiom
and is not claimed to be proved here. -/
theorem rankTwo_binding
    (hi : Irreducible (incidenceQ S).charpoly)
    (hrank : @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 2)
    (T : LocalHull S) (hdetect : EigenphaseDetectsRP S) :
    Nonempty (ActualStackBinding P hR hβ hprim) :=
  binding_of_noSmall P hR hβ hprim (fun _ hε=>
    noSmallDenseShift_rankTwo_of_detection P hR hβ hi hprim hrank T hdetect hε)

variable {P hR hβ hprim} (A : ActualStackBinding P hR hβ hprim)

noncomputable abbrev ActualStackBinding.operator :=
  graphPull P hR hβ A.positive hprim A.graph A.small

noncomputable def ActualStackBinding.cohomology :
    StationaryLim A.operator ≃ₗ[ℚ] CechH1 (StackHull P hR) :=
  stackGraphH1 P hR hβ A.positive A.noSmall hprim A.graph A.small

noncomputable def ActualStackBinding.toBD :
    StationaryLim A.operator →ₗ[ℚ] BDH1 (ofSubst S) :=
  stackToBD P hR hβ A.positive A.noSmall hprim A.graph A.small

theorem ActualStackBinding.toBD_injective : Injective A.toBD :=
  stackToBD_injective P hR hβ A.positive A.noSmall hprim A.graph A.small

theorem ActualStackBinding.toBD_equivariant (z : StationaryLim A.operator) :
    A.toBD (stationMap _ _ A.operator (fun _=>rfl) z) =
      stationMap _ _ (bdH1Map (ofSubst S)) (fun _=>rfl) (A.toBD z) :=
  stackToBD_equivariant P hR hβ A.positive A.noSmall hprim A.graph A.small z

end Psc.C4StackBindingEndpoint

namespace Psc.C4StackBondingControls
open Psc.C4OrientedTrace Psc.C4GraphPathCech

def source (e : Bool) : Bool := e
def target (e : Bool) : Bool := !e

-- An empty word and a reversed first edge are not valid witnesses
-- for a nontrivial directed traversal.
example : ¬Walk source target false true [] := by simp [Walk]
example : ¬Walk source target false true [true] := by simp [Walk,source,target]
example : Walk source target false true [false,true,false] := by simp [Walk,source,target]

def repeated : PathMap source target where
  vertex := id
  word e := [e,!e,e]
  walk e := by cases e <;> simp [Walk,source,target]

example (c : Bool→ℚ) : repeated.cochain c false = 2*c false+c true := by
  simp [PathMap.cochain,repeated]
  ring

-- Equal endpoints do not identify parallel edge labels.
def parallelSource (_ : Bool) : Bool := false
def parallelTarget (_ : Bool) : Bool := true

def keepParallel : PathMap parallelSource parallelTarget where
  vertex := id
  word e := [e]
  walk e := by cases e <;> simp [Walk,source,target,parallelSource,parallelTarget]

example : keepParallel.cochain (fun e=>if e then (1:ℚ) else 0) true ≠
    keepParallel.cochain (fun e=>if e then (1:ℚ) else 0) false := by
  norm_num [keepParallel,PathMap.cochain]

end Psc.C4StackBondingControls


namespace Psc.C4EdgeOperatorBinding
open Matrix
open Psc.C4GraphPathCech Psc.PeriodicPartnerGradedLift
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
variable {s t : E→V} (A : PathMap s t)

/-- The operator consumed by the existing graded Sylvester theory uses
the same literal occurrence lists as geometric Čech pullback. Its
matrix is exactly the transpose of the 1-cochain matrix. -/
theorem edge_matrix_transpose :
    LinearMap.toMatrix (Pi.basisFun ℚ E) (Pi.basisFun ℚ E) A.cochain =
      (LinearMap.toMatrix (Pi.basisFun ℚ E) (Pi.basisFun ℚ E)
        (edgeOp ℚ A.word))ᵀ := by
  ext i j
  rw [Matrix.transpose_apply,LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,
    Pi.basisFun_repr,Pi.basisFun_repr,edgeOp,Module.Basis.constr_basis]
  change ((A.word i).map (Pi.basisFun ℚ E j)).sum=
    (((A.word i).map (fun f=>Pi.basisFun ℚ E f)).sum) j
  induction A.word i with
  | nil => rfl
  | cons f p ih =>
    simp only [List.map_cons,List.sum_cons,Pi.add_apply]
    rw [ih]
    congr 1
    rw [Pi.basisFun_apply,Pi.basisFun_apply]
    simp [Pi.single_apply,eq_comm]

/-- The edge-chain and pullback-cochain operators have identical
characteristic polynomials, with no omitted transient edge block. -/
theorem edge_charpoly_eq :
    (LinearMap.toMatrix (Pi.basisFun ℚ E) (Pi.basisFun ℚ E) (edgeOp ℚ A.word)).charpoly =
    (LinearMap.toMatrix (Pi.basisFun ℚ E) (Pi.basisFun ℚ E) A.cochain).charpoly := by
  rw [edge_matrix_transpose A,Matrix.charpoly_transpose]

end Psc.C4EdgeOperatorBinding
