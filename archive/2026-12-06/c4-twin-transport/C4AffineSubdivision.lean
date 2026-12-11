import C4AffineChains

namespace Psc.C4AffineSubdivision
open Function Set
open Psc.C4AffineSegments
variable {M : Type*} [Finite M]
variable (l r : M→ℝ) (F : Set (Segment M))

def domain (x : M×ℝ) : Prop := x.2∈Icc (l x.1) (r x.1)

abbrev R (x y : M×ℝ) := Segment.RelSet F x y

structure Presentation : Prop where
  regular : ∀ x y, R F x y → domain l r x ∧ domain l r y
  refl : ∀ x, domain l r x → R F x x
  symm : ∀ x y, R F x y → R F y x
  trans : ∀ x y z, R F x y → R F y z → R F x z
  lengths : ∀ m, l m < r m

/-- A segment may encode an empty intersection; only nonempty segments
contribute endpoints to the geometric subdivision. -/
def nonemptySegments : Set (Segment M) := {s∈F | s.left≤s.right}

def seed : Set (M×ℝ) :=
  range (fun m => (m,l m)) ∪ range (fun m => (m,r m)) ∪
  ((nonemptySegments F).image (fun s => (s.src,s.left))) ∪
  ((nonemptySegments F).image (fun s => (s.src,s.right))) ∪
  ((nonemptySegments F).image (fun s => (s.dst,s.left+s.offset))) ∪
  ((nonemptySegments F).image (fun s => (s.dst,s.right+s.offset)))

def cuts : Set (M×ℝ) := {x | ∃ y∈seed l r F,R F y x}

theorem seed_finite (hF : F.Finite) : (seed l r F).Finite := by
  have hG : (nonemptySegments F).Finite := hF.subset (fun _ h=>h.1)
  exact (((((finite_range _).union (finite_range _)).union (hG.image _)).union
    (hG.image _)).union (hG.image _)).union (hG.image _)

theorem seed_valid (hP : Presentation l r F) :
    ∀ x∈seed l r F, domain l r x := by
  intro x hx
  rcases hx with (((((h|h)|h)|h)|h)|h)
  · obtain ⟨m,rfl⟩ := h
    exact ⟨le_rfl,(hP.lengths m).le⟩
  · obtain ⟨m,rfl⟩ := h
    exact ⟨(hP.lengths m).le,le_rfl⟩
  · obtain ⟨s,hs,rfl⟩ := h
    exact (hP.regular (s.src,s.left) (s.dst,s.left+s.offset) ⟨s,hs.1,rfl,rfl,⟨le_rfl,hs.2⟩,rfl⟩).1
  · obtain ⟨s,hs,rfl⟩ := h
    exact (hP.regular (s.src,s.right) (s.dst,s.right+s.offset) ⟨s,hs.1,rfl,rfl,⟨hs.2,le_rfl⟩,rfl⟩).1
  · obtain ⟨s,hs,rfl⟩ := h
    exact (hP.regular (s.src,s.left) (s.dst,s.left+s.offset) ⟨s,hs.1,rfl,rfl,⟨le_rfl,hs.2⟩,rfl⟩).2
  · obtain ⟨s,hs,rfl⟩ := h
    exact (hP.regular (s.src,s.right) (s.dst,s.right+s.offset) ⟨s,hs.1,rfl,rfl,⟨hs.2,le_rfl⟩,rfl⟩).2

/-- A marked point has at most one image per segment. Thus saturation
of a finite seed remains finite, even though the geometric points
themselves range over real intervals. -/
theorem cuts_finite (hF : F.Finite) : (cuts l r F).Finite := by
  let f : (M×ℝ)→Segment M→(M×ℝ) := fun x s => (s.dst,x.2+s.offset)
  apply ((seed_finite l r F hF).image2 f hF).subset
  intro x hx
  obtain ⟨y,hy,s,hs,hys⟩ := hx
  exact ⟨y,hy,s,hs,Prod.ext hys.2.1.symm hys.2.2.2.symm⟩

theorem cuts_valid (hP : Presentation l r F) {x : M×ℝ}
    (hx : x∈cuts l r F) : domain l r x := by
  obtain ⟨y,hy,h⟩ := hx
  exact (hP.regular y x h).2

theorem seed_subset_cuts (hP : Presentation l r F) : seed l r F ⊆ cuts l r F :=
  fun x hx=>⟨x,hx,hP.refl x (seed_valid l r F hP x hx)⟩

theorem cut_saturated (hP : Presentation l r F) {x y : M×ℝ}
    (h : R F x y) : x∈cuts l r F ↔ y∈cuts l r F := by
  constructor
  · rintro ⟨z,hz,hzx⟩
    exact ⟨z,hz,hP.trans z x y hzx h⟩
  · rintro ⟨z,hz,hzy⟩
    exact ⟨z,hz,hP.trans z y x hzy (hP.symm x y h)⟩

theorem chart_end_cuts (hP : Presentation l r F) (m : M) :
    (m,l m)∈cuts l r F ∧ (m,r m)∈cuts l r F := by
  constructor <;> apply seed_subset_cuts l r F hP
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_range_self m)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_range_self m)))))

def Consecutive (m : M) (a b : ℝ) : Prop :=
  a<b ∧ (m,a)∈cuts l r F ∧ (m,b)∈cuts l r F ∧
  ∀ t∈Ioo a b,(m,t)∉cuts l r F

/-- Every noncut real point lies strictly between consecutive cut
positions on its actual marked interval. -/
theorem consecutive_cover (hF : F.Finite) (hP : Presentation l r F)
    {m : M} {t : ℝ} (ht : domain l r (m,t)) (hn : (m,t)∉cuts l r F) :
    ∃ a b, Consecutive l r F m a b ∧ t∈Ioo a b := by
  let C : Set ℝ := {u | (m,u)∈cuts l r F}
  have hC : C.Finite := (cuts_finite l r F hF).preimage
    (fun x _ y _ h => congrArg Prod.snd h)
  have hends := chart_end_cuts l r F hP m
  have ht' : l m<t ∧ t<r m :=
    ⟨lt_of_le_of_ne ht.1 (fun he=>hn (he ▸ hends.1)),
     lt_of_le_of_ne ht.2 (fun he=>hn (he.symm ▸ hends.2))⟩
  let A := C∩Iio t
  let B := C∩Ioi t
  have hA : A.Finite := hC.subset inter_subset_left
  have hB : B.Finite := hC.subset inter_subset_left
  obtain ⟨a,ha,hamax⟩ := Set.exists_max_image A id hA ⟨l m,hends.1,ht'.1⟩
  obtain ⟨b,hb,hbmin⟩ := Set.exists_min_image B id hB ⟨r m,hends.2,ht'.2⟩
  refine ⟨a,b,⟨ha.2.trans hb.2,ha.1,hb.1,?_⟩,ha.2,hb.2⟩
  intro u hu huc
  rcases lt_trichotomy u t with hlt|he|hgt
  · exact (not_lt_of_ge (hamax u ⟨huc,hlt⟩)) hu.1
  · exact hn (he ▸ huc)
  · exact (not_lt_of_ge (hbmin u ⟨huc,hgt⟩)) hu.2

theorem consecutive_unique {m : M} {a b c d t : ℝ}
    (h : Consecutive l r F m a b) (h' : Consecutive l r F m c d)
    (ht : t∈Ioo a b) (ht' : t∈Ioo c d) :
    a=c ∧ b=d := by
  have ha : a=c := by
    rcases lt_trichotomy a c with hlt|he|hgt
    · exact False.elim (h.2.2.2 c ⟨hlt,ht'.1.trans ht.2⟩ h'.2.1)
    · exact he
    · exact False.elim (h'.2.2.2 a ⟨hgt,ht.1.trans ht'.2⟩ h.2.1)
  have hb : b=d := by
    rcases lt_trichotomy b d with hlt|he|hgt
    · exact False.elim (h'.2.2.2 b ⟨ht'.1.trans ht.2,hlt⟩ h.2.2.1)
    · exact he
    · exact False.elim (h.2.2.2 d ⟨ht.1.trans ht'.2,hgt⟩ h'.2.2.1)
  exact ⟨ha,hb⟩

/-- All related interior points match entire consecutive pieces by an
orientation-preserving translation, including the endpoint classes.
No segment endpoint crosses the interior of a subdivided piece. -/
theorem related_piece (hP : Presentation l r F) {m n : M}
    {a b t u : ℝ} (h : Consecutive l r F m a b) (ht : t∈Ioo a b)
    (he : R F (m,t) (n,u)) :
    Consecutive l r F n (a+(u-t)) (b+(u-t)) ∧
    ∀ z∈Icc a b, R F (m,z) (n,z+(u-t)) := by
  obtain ⟨s,hs,hrel⟩ := he
  have hm : m=s.src := hrel.1
  have hn : n=s.dst := hrel.2.1
  have htu : t∈Icc s.left s.right := hrel.2.2.1
  have hoff : u=t+s.offset := hrel.2.2.2
  have hne : s.left≤s.right := htu.1.trans htu.2
  have hG : s∈nonemptySegments F := ⟨hs,hne⟩
  have ha : s.left≤a := by
    by_contra! hlt
    have hc : (m,s.left)∈cuts l r F := seed_subset_cuts l r F hP
      (by rw [hm]; exact Or.inl (Or.inl (Or.inl (Or.inr (mem_image_of_mem _ hG)))))
    exact h.2.2.2 _ ⟨hlt,htu.1.trans_lt ht.2⟩ hc
  have hb : b≤s.right := by
    by_contra! hlt
    have hc : (m,s.right)∈cuts l r F := seed_subset_cuts l r F hP
      (by rw [hm]; exact Or.inl (Or.inl (Or.inr (mem_image_of_mem _ hG))))
    exact h.2.2.2 _ ⟨ht.1.trans_le htu.2,hlt⟩ hc
  have all : ∀ z∈Icc a b, R F (m,z) (n,z+(u-t)) := by
    intro z hz
    refine ⟨s,hs,hm,hn,⟨ha.trans hz.1,hz.2.trans hb⟩,?_⟩
    linarith
  refine ⟨⟨by linarith [h.1],(cut_saturated l r F hP (all a ⟨le_rfl,h.1.le⟩)).mp h.2.1,
    (cut_saturated l r F hP (all b ⟨h.1.le,le_rfl⟩)).mp h.2.2.1,?_⟩,all⟩
  intro v hv hvc
  let z := v-(u-t)
  have hz : z∈Ioo a b := ⟨by dsimp [z]; linarith [hv.1],by dsimp [z]; linarith [hv.2]⟩
  have hh := all z ⟨hz.1.le,hz.2.le⟩
  rw [show z+(u-t)=v by dsimp [z]; ring] at hh
  exact h.2.2.2 z hz ((cut_saturated l r F hP hh).mpr hvc)

end Psc.C4AffineSubdivision
