import C4AffineSubdivision

namespace Psc.C4AffinePieces
open Function Set
open Psc.C4AffineSegments Psc.C4AffineSubdivision
variable {M : Type*} [Finite M]
variable (l r : M→ℝ) (F : Set (Segment M))

abbrev Piece := {p : M×ℝ×ℝ // Consecutive l r F p.1 p.2.1 p.2.2}

namespace Piece
def mark (p : Piece l r F) := p.val.1
def start (p : Piece l r F) := p.val.2.1
def finish (p : Piece l r F) := p.val.2.2
def length (p : Piece l r F) : ℝ := finish l r F p - start l r F p
def point (p : Piece l r F) (u : ℝ) : M×ℝ :=
  (mark l r F p,start l r F p + length l r F p*u)

theorem positive (p : Piece l r F) : 0<length l r F p := sub_pos.mpr p.property.1

@[simp] theorem point_zero (p : Piece l r F) : point l r F p 0=(mark l r F p,start l r F p) := by simp [point]
@[simp] theorem point_one (p : Piece l r F) : point l r F p 1=(mark l r F p,finish l r F p) := by simp [point,length]

theorem point_valid (hP : Presentation l r F) (p : Piece l r F)
    {u : ℝ} (hu : u∈Icc (0:ℝ) 1) : domain l r (point l r F p u) := by
  have hs := cuts_valid l r F hP p.property.2.1
  have he := cuts_valid l r F hP p.property.2.2.1
  have hp := p.property.1
  change l p.val.1≤p.val.2.1+(p.val.2.2-p.val.2.1)*u ∧
    p.val.2.1+(p.val.2.2-p.val.2.1)*u≤r p.val.1
  exact ⟨by nlinarith [hs.1,hu.1],by nlinarith [he.2,hu.2,mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hu.2)]⟩

theorem point_inside (p : Piece l r F) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    (point l r F p u).2∈Ioo (start l r F p) (finish l r F p) := by
  have hp := positive l r F p
  change 0<p.val.2.2-p.val.2.1 at hp
  change p.val.2.1<p.val.2.1+(p.val.2.2-p.val.2.1)*u ∧
    p.val.2.1+(p.val.2.2-p.val.2.1)*u<p.val.2.2
  exact ⟨by nlinarith [mul_pos hp hu.1],by nlinarith [mul_pos hp (sub_pos.mpr hu.2)]⟩

theorem point_notcut (p : Piece l r F) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    point l r F p u∉cuts l r F :=
  p.property.2.2.2 _ (point_inside l r F p hu)

theorem finitePieces (hF : F.Finite) : Finite (Piece l r F) := by
  classical
  let C := cuts l r F
  have hC : C.Finite := cuts_finite l r F hF
  letI := hC.fintype
  let f : Piece l r F → C×C := fun p =>
    (⟨(p.val.1,p.val.2.1),p.property.2.1⟩,⟨(p.val.1,p.val.2.2),p.property.2.2.1⟩)
  apply Finite.of_injective f
  intro p q h
  have h1 := congrArg (fun z : C×C => z.1.val) h
  have h2 := congrArg (fun z : C×C => z.2.val) h
  change (p.val.1,p.val.2.1)=(q.val.1,q.val.2.1) at h1
  change (p.val.1,p.val.2.2)=(q.val.1,q.val.2.2) at h2
  apply Subtype.ext
  have hm : p.val.1=q.val.1 := congrArg (fun x : M×ℝ => x.1) h1
  have ha : p.val.2.1=q.val.2.1 := congrArg (fun x : M×ℝ => x.2) h1
  have hb : p.val.2.2=q.val.2.2 := congrArg (fun x : M×ℝ => x.2) h2
  exact Prod.ext hm (Prod.ext ha hb)

/-- Related interior points force both normalized coordinates and the
whole edge parametrizations to coincide in the relation. -/
theorem related_parameter (hP : Presentation l r F) (p q : Piece l r F)
    {u v : ℝ} (hu : u∈Ioo (0:ℝ) 1) (hv : v∈Ioo (0:ℝ) 1)
    (h : R F (point l r F p u) (point l r F q v)) :
    u=v ∧ length l r F p=length l r F q ∧
    ∀ z∈Icc (0:ℝ) 1,R F (point l r F p z) (point l r F q z) := by
  let t := (point l r F p u).2
  let w := (point l r F q v).2
  have ht := point_inside l r F p hu
  have hw := point_inside l r F q hv
  obtain ⟨hp,hall⟩ := related_piece l r F hP p.property ht h
  have hw' : w∈Ioo (start l r F p+(w-t)) (finish l r F p+(w-t)) := by
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have he := consecutive_unique l r F hp q.property hw' hw
  change start l r F p+(w-t)=start l r F q ∧
    finish l r F p+(w-t)=finish l r F q at he
  have hlen : length l r F p=length l r F q := by unfold length; linarith [he.1,he.2]
  have hu' : length l r F p*u=length l r F q*v := by
    have h₁ : t=start l r F p+length l r F p*u := rfl
    have h₂ : w=start l r F q+length l r F q*v := rfl
    linarith [he.1]
  refine ⟨(mul_left_cancel₀ (positive l r F p).ne' (by simpa only [← hlen] using hu')),hlen,?_⟩
  intro z hz
  have hz' : (point l r F p z).2∈Icc (start l r F p) (finish l r F p) := by
    have hpos := positive l r F p
    change start l r F p≤start l r F p+length l r F p*z ∧
      start l r F p+length l r F p*z≤finish l r F p
    have heq : finish l r F p=start l r F p+length l r F p := by unfold length; ring
    exact ⟨by nlinarith [mul_nonneg hpos.le hz.1],by nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hz.2)]⟩
  have hh := hall _ hz'
  have he' : (mark l r F q,(point l r F p z).2+(w-t))=point l r F q z := by
    refine Prod.ext ?_ ?_
    · rfl
    change start l r F p+length l r F p*z+(w-t)=start l r F q+length l r F q*z
    rw [← hlen]
    linarith [he.1]
  change R F (point l r F p z) (mark l r F q,(point l r F p z).2+(w-t)) at hh
  rw [he'] at hh
  exact hh

/-- Every cut is incident to a consecutive piece, including chart
endpoints. Thus no isolated or unrepresented vertices are introduced. -/
theorem cut_incident (hF : F.Finite) (hP : Presentation l r F)
    {m : M} {t : ℝ} (ht : (m,t)∈cuts l r F) :
    ∃ p : Piece l r F, point l r F p 0=(m,t) ∨ point l r F p 1=(m,t) := by
  let C : Set ℝ := {u | (m,u)∈cuts l r F}
  have hC : C.Finite := (cuts_finite l r F hF).preimage
    (fun x _ y _ h=>congrArg Prod.snd h)
  have hends := chart_end_cuts l r F hP m
  have hv := cuts_valid l r F hP ht
  by_cases htr : t<r m
  · let A := C∩Ioi t
    have hA := hC.subset (show A⊆C from inter_subset_left)
    obtain ⟨b,hb,hmin⟩ := Set.exists_min_image A id hA ⟨r m,hends.2,htr⟩
    have hp : Consecutive l r F m t b := ⟨hb.2,ht,hb.1,fun v hv hvc =>
        (not_lt_of_ge (hmin v ⟨hvc,hv.1⟩)) hv.2⟩
    exact ⟨⟨(m,t,b),hp⟩,Or.inl (by simp [point,mark,start])⟩
  · have htl : l m<t := by have hh := hP.lengths m; linarith [hv.2]
    let B := C∩Iio t
    have hB := hC.subset (show B⊆C from inter_subset_left)
    obtain ⟨a,ha,hmax⟩ := Set.exists_max_image B id hB ⟨l m,hends.1,htl⟩
    have hp : Consecutive l r F m a t := ⟨ha.2,ha.1,ht,fun v hv hvc =>
        (not_lt_of_ge (hmax v ⟨hvc,hv.2⟩)) hv.1⟩
    exact ⟨⟨(m,a,t),hp⟩,Or.inr (by rw [point_one]; rfl)⟩

theorem piece_cover (hF : F.Finite) (hP : Presentation l r F)
    (x : M×ℝ) (hx : domain l r x) :
    ∃ p : Piece l r F, ∃ u∈Icc (0:ℝ) 1, point l r F p u=x := by
  rcases x with ⟨m,t⟩
  by_cases hc : (m,t)∈cuts l r F
  · obtain ⟨p,h|h⟩ := cut_incident l r F hF hP hc
    · exact ⟨p,0,by simp,h⟩
    · exact ⟨p,1,by simp,h⟩
  · obtain ⟨a,b,h,ht⟩ := consecutive_cover l r F hF hP hx hc
    let p : Piece l r F := ⟨(m,a,b),h⟩
    let u := (t-a)/(b-a)
    have hpos : 0<b-a := sub_pos.mpr h.1
    refine ⟨p,u,⟨div_nonneg (sub_nonneg.mpr ht.1.le) hpos.le,?_⟩,?_⟩
    · exact (div_le_iff₀ hpos).mpr (by linarith [ht.2])
    · refine Prod.ext ?_ ?_
      · rfl
      change a+(b-a)*((t-a)/(b-a))=t
      field_simp [hpos.ne']
      ring

end Piece
end Psc.C4AffinePieces
