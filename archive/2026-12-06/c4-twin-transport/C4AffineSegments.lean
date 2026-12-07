import C4AffineCollarCharts

namespace Psc.C4AffineSegments
open Function Set Topology

/-- A directed orientation-preserving affine identification of two
closed subintervals. Degenerate segments encode isolated endpoint links. -/
structure Segment (M : Type*) where
  src : M
  dst : M
  offset : ℝ
  left : ℝ
  right : ℝ

namespace Segment
variable {M : Type*}

def Rel (S : Segment M) (x y : M×ℝ) : Prop :=
  x.1=S.src ∧ y.1=S.dst ∧ x.2∈Icc S.left S.right ∧ y.2=x.2+S.offset

/-- Composition retains exact translation and intersects the two allowed
source windows. Empty intersections are represented by an empty Icc. -/
def comp (A B : Segment M) : Segment M :=
  ⟨A.src,B.dst,A.offset+B.offset,max A.left (B.left-A.offset),
    min A.right (B.right-A.offset)⟩

theorem rel_comp {A B : Segment M} (h : A.dst=B.src) (x y : M×ℝ) :
    (A.comp B).Rel x y ↔ ∃ z, A.Rel x z ∧ B.Rel z y := by
  constructor
  · rintro ⟨hx,hy,ht,he⟩
    refine ⟨(A.dst,x.2+A.offset),⟨hx,rfl,?_,rfl⟩,⟨h,hy,?_,?_⟩⟩
    · exact ⟨(le_max_left _ _).trans ht.1,ht.2.trans (min_le_left _ _)⟩
    · constructor
      · have hh := (le_max_right A.left (B.left-A.offset)).trans ht.1
        change B.left≤x.2+A.offset
        linarith
      · have hh := ht.2.trans (min_le_right A.right (B.right-A.offset))
        change x.2+A.offset≤B.right
        linarith
    · change y.2=x.2+A.offset+B.offset
      change y.2=x.2+(A.offset+B.offset) at he
      linarith
  · rintro ⟨z,⟨hx,hz,ht,he⟩,⟨hz',hy,ht',he'⟩⟩
    refine ⟨hx,hy,⟨max_le ht.1 ?_,le_min ht.2 ?_⟩,?_⟩
    · linarith [ht'.1]
    · linarith [ht'.2]
    · change y.2=x.2+(A.offset+B.offset)
      linarith

def RelSet (F : Set (Segment M)) (x y : M×ℝ) : Prop :=
  ∃ A∈F,A.Rel x y

def comps (F G : Set (Segment M)) : Set (Segment M) :=
  {C | ∃ A∈F, ∃ B∈G, A.dst=B.src ∧ C=A.comp B}

theorem comps_finite {F G : Set (Segment M)} (hF : F.Finite) (hG : G.Finite) :
    (comps F G).Finite := by
  apply (hF.image2 comp hG).subset
  rintro C ⟨A,ha,B,hb,_,rfl⟩
  exact ⟨A,ha,B,hb,rfl⟩

theorem relSet_comp (F G : Set (Segment M)) (x y : M×ℝ) :
    RelSet (comps F G) x y ↔ ∃ z, RelSet F x z ∧ RelSet G z y := by
  constructor
  · rintro ⟨C,⟨A,ha,B,hb,h,rfl⟩,hc⟩
    obtain ⟨z,haz,hbz⟩ := (rel_comp h x y).mp hc
    exact ⟨z,⟨A,ha,haz⟩,⟨B,hb,hbz⟩⟩
  · rintro ⟨z,⟨A,ha,haz⟩,⟨B,hb,hbz⟩⟩
    have h := haz.2.1.symm.trans hbz.1
    exact ⟨A.comp B,⟨A,ha,B,hb,h,rfl⟩,(rel_comp h x y).mpr ⟨z,haz,hbz⟩⟩

end Segment

namespace Actual
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.H4CollarHull Psc.H4GraphRealization Psc.BDCohomology
open Psc.C4AffineCollarCharts Psc.C4CollarStackLink
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))
variable (ε : ℝ) (hβ : 1<S.β) {e : ℕ}
variable (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)

def Direct (x y : Mark S×ℝ) : Prop :=
  x.2∈interval ε x.1 ∧ y.2∈interval ε y.1 ∧
  CollarLink P hR ε (markProject ε hβ hprim x.1 x.2) (markProject ε hβ hprim y.1 y.2)

def lower (m n : Mark S) (d : ℝ) := max (lo ε m) (lo ε n-d)
def upper (m n : Mark S) (d : ℝ) := min (hi ε m) (hi ε n-d)

theorem overlap_iff (m n : Mark S) (d t : ℝ) :
    t∈Icc (lower ε m n d) (upper ε m n d) ↔
      t∈interval ε m ∧ t+d∈interval ε n := by
  simp only [lower,upper,interval,mem_Icc,max_le_iff,le_min_iff]
  constructor
  · rintro ⟨⟨ha,hb⟩,hc,hd⟩
    exact ⟨⟨ha,hc⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨ha,hb⟩,hc,hd⟩
    exact ⟨⟨ha,by linarith⟩,hb,by linarith⟩

theorem open_overlap_iff (m n : Mark S) (d t : ℝ) :
    t∈Ioo (lower ε m n d) (upper ε m n d) ↔
      t∈Ioo (lo ε m) (hi ε m) ∧ t+d∈Ioo (lo ε n) (hi ε n) := by
  simp only [lower,upper,mem_Ioo,max_lt_iff,lt_min_iff]
  constructor
  · rintro ⟨⟨ha,hb⟩,hc,hd⟩
    exact ⟨⟨ha,hc⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨ha,hb⟩,hc,hd⟩
    exact ⟨⟨ha,by linarith⟩,hb,by linarith⟩

/-- A single interior direct link fills its whole closed affine overlap;
endpoint-only links are deliberately handled separately. -/
theorem direct_interval_full (hε : 0<ε) (hsmall : ∀ a : Fin 3, 2*ε<S.ℓ a)
    (m n : Mark S) (d : ℝ) {t : ℝ}
    (ht : t∈Ioo (lower ε m n d) (upper ε m n d))
    (h : Direct P hR ε hβ hprim (m,t) (n,t+d)) :
    ∀ u∈Icc (lower ε m n d) (upper ε m n d),
      Direct P hR ε hβ hprim (m,u) (n,u+d) := by
  let E : Set ℝ := {u | CollarLink P hR ε (markProject ε hβ hprim m u)
      (markProject ε hβ hprim n (u+d))}
  have hc : IsClosed E := (collarLink_closed P hR hβ ε).preimage
    ((markProject_continuous ε hβ hprim m).prodMk
      ((markProject_continuous ε hβ hprim n).comp (continuous_id.add continuous_const)))
  have hsub : Ioo (lower ε m n d) (upper ε m n d)⊆E := by
    intro u hu
    obtain ⟨htm,htn⟩ := (open_overlap_iff ε m n d t).mp ht
    obtain ⟨hum,hun⟩ := (open_overlap_iff ε m n d u).mp hu
    have hh := directLink_slide P hR ε hβ hprim hε hsmall m n htm htn
      (w:=u-t) (by simpa using hum)
      (by convert hun using 1; ring) h.2.2
    change CollarLink P hR ε (markProject ε hβ hprim m u)
      (markProject ε hβ hprim n (u+d))
    rw [show t+(u-t)=u by ring,show t+d+(u-t)=u+d by ring] at hh
    exact hh
  have hclosed := closure_minimal hsub hc
  rw [closure_Ioo (lt_trans ht.1 ht.2).ne] at hclosed
  intro u hu
  obtain ⟨hm,hn⟩ := (overlap_iff ε m n d u).mp hu
  exact ⟨hm,hn,hclosed hu⟩

/-- Direct links on all actual marked cells are exactly a finite union of
closed affine interval graphs and isolated endpoint identifications. -/
theorem finite_direct_segments (hε : 0<ε) (hsmall : ∀ a : Fin 3, 2*ε<S.ℓ a) :
    ∃ F : Set (Segment (Mark S)), F.Finite ∧ ∀ x y,
       Direct P hR ε hβ hprim x y ↔ Segment.RelSet F x y := by
  classical
  obtain ⟨D,hD,hOff⟩ := directLink_offsets P hR ε hβ hprim hε hsmall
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
  refine ⟨F,hK.subset (fun _ h=>h.1),?_⟩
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

end Actual
end Psc.C4AffineSegments
