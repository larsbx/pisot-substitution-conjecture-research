/- Archived candidate. Uses actual ordinary hull, not the exact metric topology. -/
import PscVerif.PeriodicPartnerLocalHausdorff
import PscVerif.PeriodicPartnerHullLeft
import PscVerif.PeriodicPartnerHullPatches
import PscVerif.BargeDiamondPresentation
import Mathlib.Topology.Constructions

namespace Psc.CollarProjectionDraft
open Set Function Filter Topology Psc.PeriodicPartnerHull
open Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerFixedPointHull
open scoped Topology
variable {α : Type*} (S : LengthSubst α)

/-- Literal tiles intersecting the OPEN collar. -/
def collar (r : ℝ) (T : S.Hull) : Set (α × ℝ) :=
  {p | p ∈ T.1 ∧ (S.supp p ∩ Ioo (-r) r).Nonempty}

theorem collar_eq_iff (r : ℝ) (T U : S.Hull) :
    collar S r T = collar S r U ↔ LengthSubst.Agree r T U := by
  constructor
  · intro h p hp
    constructor
    · intro ht
      have hm : p ∈ collar S r T := ⟨ht, hp⟩
      rw [h] at hm
      exact hm.1
    · intro hu
      have hm : p ∈ collar S r U := ⟨hu, hp⟩
      rw [← h] at hm
      exact hm.1
  · intro h
    ext p
    constructor
    · rintro ⟨hp, hw⟩
      exact ⟨(h p hw).mp hp, hw⟩
    · rintro ⟨hp, hw⟩
      exact ⟨(h p hw).mpr hp, hw⟩

/-- The actual collar quotient, with the ordinary quotient topology. -/
def collarSetoid (r : ℝ) : Setoid (LocalHull S) where
  r T U := collar S r T.toHull = collar S r U.toHull
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

abbrev K (r : ℝ) := Quotient (collarSetoid S r)

def project (r : ℝ) : LocalHull S → K S r := Quotient.mk (collarSetoid S r)

theorem project_continuous (r : ℝ) : Continuous (project S r) := continuous_quotient_mk'

theorem project_surjective (r : ℝ) : Surjective (project S r) := by
  intro x
  refine Quotient.inductionOn x ?_
  intro T
  exact ⟨T, rfl⟩

theorem project_fiber (r : ℝ) (T U : LocalHull S) :
    project S r T = project S r U ↔ LengthSubst.Agree r T.toHull U.toHull := by
  change Quotient.mk (collarSetoid S r) T = Quotient.mk (collarSetoid S r) U ↔ _
  exact ⟨fun h => (collar_eq_iff S r _ _).mp (Quotient.exact h),
    fun h => Quotient.sound ((collar_eq_iff S r _ _).mpr h)⟩

/-- Passing to a larger window after inflation is sound, even for collars at cuts. -/
theorem agree_inflated_collar [Nonempty α] {r : ℝ} {T U : S.Hull}
    (h : LengthSubst.Agree r T U) :
    LengthSubst.Agree (S.β * r) (LengthSubst.inflateH T) (LengthSubst.inflateH U) := by
  refine LengthSubst.AgreeOn.inflate h ?_
  intro z hz
  change -(S.β * r) < z ∧ z < S.β * r at hz
  change -r < z / S.β ∧ z / S.β < r
  constructor
  · apply (lt_div_iff₀ S.β_pos).mpr
    linarith [hz.1]
  · apply (div_lt_iff₀ S.β_pos).mpr
    linarith [hz.2]

theorem inflation_respects_collar [Nonempty α] (r : ℝ) (hr : 0 ≤ r)
    (hβ : 1 ≤ S.β) {T U : LocalHull S}
    (h : project S r T = project S r U) :
    project S r (Psc.PeriodicPartnerLocalTopology.inflate S T) =
      project S r (Psc.PeriodicPartnerLocalTopology.inflate S U) := by
  apply (project_fiber S r _ _).mpr
  exact LengthSubst.agree_mono (agree_inflated_collar S ((project_fiber S r T U).mp h))
    (by nlinarith)

/-- Geometric bonding is on the actual quotient; never replace it by a homotopic map. -/
def bond [Nonempty α] (r : ℝ) (hr : 0 ≤ r) (hβ : 1 ≤ S.β) : K S r → K S r :=
  Quotient.lift (fun T => project S r (Psc.PeriodicPartnerLocalTopology.inflate S T))
    (fun T U h => inflation_respects_collar S r hr hβ (Quotient.sound h))

theorem bond_project [Nonempty α] (r : ℝ) (hr : 0 ≤ r) (hβ : 1 ≤ S.β) (T : LocalHull S) :
    bond S r hr hβ (project S r T) = project S r (Psc.PeriodicPartnerLocalTopology.inflate S T) := rfl

theorem bond_continuous [Nonempty α] (r : ℝ) (hr : 0 ≤ r) (hβ : 1 ≤ S.β) :
    Continuous (bond S r hr hβ) :=
  ((project_continuous S r).comp (Psc.PeriodicPartnerLocalTopology.continuous_inflate S)).quotient_lift _

theorem bond_surjective [Nonempty α] (r : ℝ) (hr : 0 ≤ r) (hβ : 1 ≤ S.β)
    (honto : Surjective (LengthSubst.inflateH (S := S))) : Surjective (bond S r hr hβ) := by
  intro q
  obtain ⟨T, rfl⟩ := project_surjective S r q
  obtain ⟨U, hU⟩ := honto T.toHull
  refine ⟨project S r ⟨U⟩, ?_⟩
  rw [bond_project]
  exact congrArg (project S r) (LocalHull.ext hU)

/-- Exact open-window membership reduces to two STRICT inequalities. -/
theorem meets_collar_iff {r : ℝ} (hr : 0 < r) (p : α × ℝ) :
    (S.supp p ∩ Ioo (-r) r).Nonempty ↔ p.2 < r ∧ -r < p.2 + S.ℓ p.1 := by
  constructor
  · rintro ⟨z, ⟨h1,h2⟩, ⟨h3,h4⟩⟩
    exact ⟨h1.trans_lt h4, h3.trans h2⟩
  · rintro ⟨h1,h2⟩
    let z := (max p.2 (-r) + min (p.2 + S.ℓ p.1) r) / 2
    have hz : max p.2 (-r) < min (p.2 + S.ℓ p.1) r := by
      exact max_lt (lt_min (by linarith [S.ℓ_pos p.1]) h1) (lt_min h2 (by linarith))
    refine ⟨z, ⟨?_,?_⟩, ⟨?_,?_⟩⟩ <;> dsimp [z] <;>
      linarith [le_max_left p.2 (-r), le_max_right p.2 (-r),
        min_le_left (p.2 + S.ℓ p.1) r, min_le_right (p.2 + S.ℓ p.1) r]

/-- A tile core represents exactly one placed tile, including both boundary endpoints. -/
theorem core_patch {r x : ℝ} (hr : 0 < r) {T : S.Hull} {a : α}
    (ha : (a,x) ∈ T.1) (hl : x ≤ -r) (hh : r ≤ x + S.ℓ a) :
    collar S r T = {(a,x)} := by
  ext p
  constructor
  · rintro ⟨hp, z, hz, hw⟩
    have haZ : z ∈ S.supp (a,x) := ⟨hl.trans hw.1.le, hw.2.trans_le hh⟩
    exact Set.mem_singleton_iff.mpr ((T.2.1 z).unique ⟨hp,hz⟩ ⟨ha,haZ⟩)
  · intro hp
    have he : p = (a,x) := Set.mem_singleton_iff.mp hp
    subst p
    exact ⟨ha, (meets_collar_iff S hr _).mpr ⟨by linarith, by linarith⟩⟩

/-- Inside a flap the two abutting labels, in literal order, are both visible. -/
theorem flap_patch {r y : ℝ} (hr : 0 < r) {T : S.Hull} {a b : α}
    (hb : (b,y-S.ℓ b) ∈ T.1) (ha : (a,y) ∈ T.1)
    (hy : -r < y ∧ y < r) (hsmall : ∀ c, 2*r < S.ℓ c) :
    collar S r T = {(b,y-S.ℓ b),(a,y)} := by
  ext p
  constructor
  · rintro ⟨hp,z,hz,hw⟩
    by_cases hzy : z < y
    · have hZ : z ∈ S.supp (b,y-S.ℓ b) := ⟨by linarith [hw.1,hy.2,hsmall b], by linarith⟩
      have he := (T.2.1 z).unique ⟨hp,hz⟩ ⟨hb,hZ⟩
      simp [he]
    · have hZ : z ∈ S.supp (a,y) := ⟨le_of_not_gt hzy, by linarith [hw.2,hy.1,hsmall a]⟩
      have he := (T.2.1 z).unique ⟨hp,hz⟩ ⟨ha,hZ⟩
      simp [he]
  · intro hp
    rcases Set.mem_insert_iff.mp hp with he | he
    · subst p
      exact ⟨hb, (meets_collar_iff S hr _).mpr ⟨by dsimp; linarith [hy.2,S.ℓ_pos b], by dsimp; linarith [hy.1]⟩⟩
    · have he' : p = (a,y) := Set.mem_singleton_iff.mp he
      subst p
      exact ⟨ha, (meets_collar_iff S hr _).mpr ⟨hy.2, by dsimp; linarith [hy.1,S.ℓ_pos a]⟩⟩

/-- Every actual hull collar is a core or a genuine legal flap. -/
theorem collar_cases [Fintype α] [DecidableEq α] [Nonempty α] {r : ℝ}
    (hr : 0 < r) (hsmall : ∀ c, 2*r < S.ℓ c) (T : S.Hull) :
    (∃ a x, x ≤ -r ∧ r ≤ x + S.ℓ a ∧ collar S r T = {(a,x)}) ∨
    (∃ b a y, (b,a) ∈ legalSeams S ∧ -r < y ∧ y < r ∧
      collar S r T = {(b,y-S.ℓ b),(a,y)}) := by
  have legalAt : ∀ {b a : α} {y : ℝ}, (b,y-S.ℓ b) ∈ T.1 → (a,y) ∈ T.1 →
      (b,a) ∈ legalSeams S := by
    intro b a y hb ha
    apply mem_legalSeams_of_origin (S := S) (T := LengthSubst.translate y T)
    · change (b,-S.ℓ b + y) ∈ T.1
      simpa [sub_eq_add_neg,add_comm] using hb
    · change (a,0+y) ∈ T.1
      simpa using ha
  obtain ⟨⟨a,x⟩,⟨ha,hx⟩,_⟩ := T.2.1 0
  change x ≤ 0 ∧ 0 < x + S.ℓ a at hx
  by_cases hl : x ≤ -r
  · by_cases hh : r ≤ x + S.ℓ a
    · exact Or.inl ⟨a,x,hl,hh,core_patch S hr ha hl hh⟩
    · let y := x + S.ℓ a
      have hb : LengthSubst.EndsAt T y a := by
        change (a,y-S.ℓ a) ∈ T.1
        simpa [y] using ha
      obtain ⟨b,hb'⟩ := LengthSubst.startsAt_of_endsAt hb
      have hy : -r < y ∧ y < r := ⟨by dsimp [y]; linarith [hx.2],lt_of_not_ge hh⟩
      exact Or.inr ⟨a,b,y,legalAt hb hb',hy.1,hy.2,flap_patch S hr hb hb' hy hsmall⟩
  · have hy : -r < x ∧ x < r := ⟨lt_of_not_ge hl, by linarith [hx.1]⟩
    obtain ⟨b,hb⟩ := LengthSubst.endsAt_of_startsAt_finite (T := T) (y := x) (b := a) ha
    exact Or.inr ⟨b,a,x,legalAt hb ha,hy.1,hy.2,flap_patch S hr hb ha hy hsmall⟩

/-- Patch approximation transfers collar membership even when a tile is near an open boundary. -/
theorem collar_transfer_of_patch_approx {r : ℝ} {T U : LocalHull S}
    (h : ∀ ε > 0, ∀ n : ℕ, ∃ T' U' : LocalHull S,
      T' ∈ patch S T ε n ∧ U' ∈ patch S U ε n ∧
      LengthSubst.Agree r T'.toHull U'.toHull) : LengthSubst.Agree r T.toHull U.toHull := by
  have transfer : ∀ (A B : LocalHull S),
      (∀ ε > 0, ∀ n : ℕ, ∃ A' B' : LocalHull S,
        A' ∈ patch S A ε n ∧ B' ∈ patch S B ε n ∧
        LengthSubst.Agree r A'.toHull B'.toHull) →
      ∀ p : α × ℝ, (S.supp p ∩ Ioo (-r) r).Nonempty → p ∈ A.toHull.1 → p ∈ B.toHull.1 := by
    intro A B hAB ⟨a,x⟩ ⟨z,hz,hw⟩ hm
    refine mem_of_approx B.toHull.2.1 fun ε hε => ?_
    let η := min (ε/2) (min 1 (min ((z+r)/2) ((r-z)/2)))
    have hη : 0 < η := lt_min (by linarith) (lt_min one_pos (lt_min (by linarith [hw.1]) (by linarith [hw.2])))
    have hηε : η ≤ ε/2 := min_le_left _ _
    have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hηl : η ≤ (z+r)/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hηr : η ≤ (r-z)/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨n, hn⟩ := exists_nat_gt (|z|+3)
    obtain ⟨A',B',⟨t,ht,hA⟩,⟨s,hs,hB⟩,hEq⟩ := hAB η hη n
    have hta := abs_lt.mp ht
    have hsa := abs_lt.mp hs
    have hzN : z ∈ Ioo (-(n:ℝ)) (n:ℝ) := ⟨by linarith [neg_abs_le z],by linarith [le_abs_self z]⟩
    have hmem := (hA (a,x) ⟨z,hz,hzN⟩).mp hm
    have hmem' : (a,x-t) ∈ A'.toHull.1 := by
      change (a,x + -t) ∈ A'.toHull.1 at hmem
      simpa [sub_eq_add_neg] using hmem
    have hz' : z-t ∈ S.supp (a,x-t) := by
      change x ≤ z ∧ z < x+S.ℓ a at hz
      exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
    have hwin : z-t ∈ Ioo (-r) r := ⟨by linarith [hw.1,hta.2],by linarith [hw.2,hta.1]⟩
    have hB' := (hEq (a,x-t) ⟨z-t,hz',hwin⟩).mp hmem'
    have hz'' : z-t+s ∈ S.supp (a,x-t+s) := S.mem_supp_shift.mpr hz'
    have hN' : z-t+s ∈ Ioo (-(n:ℝ)) (n:ℝ) :=
      ⟨by linarith [neg_abs_le z,hta.2,hsa.1],by linarith [le_abs_self z,hta.1,hsa.2]⟩
    have hbmem : (a,x-t+s) ∈ (LengthSubst.translate (-s) B'.toHull).1 := by
      change (a,x-t+s + -s) ∈ B'.toHull.1
      simpa using hB'
    have hmB := (hB (a,x-t+s) ⟨z-t+s,hz'',hN'⟩).mpr hbmem
    refine ⟨s-t,lt_of_le_of_lt (abs_sub s t) (by linarith),?_⟩
    convert hmB using 2 <;> ring
  intro p hp
  constructor
  · exact transfer T U h p hp
  · apply transfer U T (fun ε hε n => by
      obtain ⟨T',U',hT,hU,hEq⟩ := h ε hε n
      exact ⟨U',T',hU,hT,fun q hq => (hEq q hq).symm⟩) p hp

/-- The collar equivalence is closed in the ordinary local topology. -/
theorem closed_collar_relation (r : ℝ) :
    IsClosed {p : LocalHull S × LocalHull S | LengthSubst.Agree r p.1.toHull p.2.toHull} := by
  apply isClosed_of_closure_subset
  intro p hp
  apply collar_transfer_of_patch_approx S
  intro ε hε n
  have hT := (isOpen_patch S p.1 ε n).mem_nhds (mem_patch_self p.1 hε n)
  have hU := (isOpen_patch S p.2 ε n).mem_nhds (mem_patch_self p.2 hε n)
  have hn : patch S p.1 ε n ×ˢ patch S p.2 ε n ∈ 𝓝 p := prod_mem_nhds hT hU
  obtain ⟨q, hq, hrel⟩ := mem_closure_iff_nhds.mp hp _ hn
  exact ⟨q.1,q.2,hq.1,hq.2,hrel⟩

section Charts
variable [Fintype α] [DecidableEq α] [Nonempty α]

/-- Legal supertile witnesses are realized in an actual hull member at one common
    primitivity level; no enlarged seam language is introduced. -/
theorem realize_seam (hβ : 1 ≤ S.β) (T : S.Hull) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)
    {b a : α} (h : (b,a) ∈ legalSeams S) :
    ∃ U : S.Hull, (b,-S.ℓ b) ∈ U.1 ∧ (a,0) ∈ U.1 := by
  classical
  simp only [legalSeams,Finset.mem_filter,Finset.mem_univ,true_and] at h
  obtain ⟨c,n,y,hb,ha⟩ := h
  obtain ⟨d,x,hpart⟩ := S.contains_supertile_of_level hβ T (e+n)
  obtain ⟨p,hp⟩ := hprim c d
  let t := x+S.β^n*p+y
  refine ⟨LengthSubst.translate t T, ?_, ?_⟩
  · change (b,-S.ℓ b+t) ∈ T.1
    apply hpart
    change (b,-S.ℓ b+t + -x) ∈ S.supertile d (e+n)
    apply S.shifted_supertile_subset hp n
    change (b,-S.ℓ b+t + -x + -(S.β^n*p)) ∈ S.supertile c n
    convert hb using 2 <;> dsimp [t] <;> ring
  · change (a,0+t) ∈ T.1
    apply hpart
    change (a,0+t + -x) ∈ S.supertile d (e+n)
    apply S.shifted_supertile_subset hp n
    change (a,0+t + -x + -(S.β^n*p)) ∈ S.supertile c n
    convert ha using 2 <;> dsimp [t] <;> ring

/-- Every letter is realized at a literal origin start. -/
theorem realize_letter (hβ : 1 ≤ S.β) (T : S.Hull) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e) (a : α) :
    ∃ U : S.Hull, (a,0) ∈ U.1 := by
  obtain ⟨d,x,hpart⟩ := S.contains_supertile_of_level hβ T e
  obtain ⟨p,hp⟩ := hprim a d
  refine ⟨LengthSubst.translate (x+p) T, ?_⟩
  change (a,0+(x+p)) ∈ T.1
  apply hpart
  change (a,0+(x+p)+ -x) ∈ S.supertile d e
  convert hp using 2 <;> ring

/-- Continuous traversal from an actual anchored tiling. Restrict to the core or flap interval. -/
def trace (r : ℝ) (T : S.Hull) (u : ℝ) : K S r :=
  project S r (Psc.PeriodicPartnerLocalTopology.translate S u ⟨T⟩)

theorem trace_continuous (r : ℝ) (T : S.Hull) : Continuous (trace S r T) :=
  (project_continuous S r).comp ((Psc.PeriodicPartnerLocalTopology.continuous_translate S).comp
    (continuous_id.prodMk continuous_const))

/-- Actual source-bound geometric path: the scaled parameter is exactly β times the
    original trace parameter, not a postulated cellular replacement. -/
theorem bond_trace (r : ℝ) (hr : 0 ≤ r) (hβ : 1 ≤ S.β) (T : S.Hull) (u : ℝ) :
    bond S r hr hβ (trace S r T u) = trace S r (LengthSubst.inflateH T) (S.β*u) := by
  simp only [trace,bond_project]
  apply congrArg (project S r)
  apply LocalHull.ext
  exact LengthSubst.inflateH_translate u T

/-- The entire core chart is read from the literal placed anchor, with no other tiles. -/
theorem trace_core_patch {r u : ℝ} (hr : 0 < r) {T : S.Hull} {a : α}
    (ha : (a,0) ∈ T.1) (hu : r ≤ u ∧ u ≤ S.ℓ a-r) :
    collar S r (LengthSubst.translate u T) = {(a,-u)} := by
  apply core_patch S hr
  · change (a,-u+u) ∈ T.1
    simpa using ha
  · linarith [hu.1]
  · linarith [hu.2]

/-- Interior flap charts retain the two placed tiles and their actual cut coordinate. -/
theorem trace_flap_patch {r u : ℝ} (hr : 0 < r) (hsmall : ∀ a, 2*r < S.ℓ a)
    {T : S.Hull} {b a : α} (hb : (b,-S.ℓ b) ∈ T.1) (ha : (a,0) ∈ T.1)
    (hu : -r < u ∧ u < r) :
    collar S r (LengthSubst.translate u T) = {(b,-u-S.ℓ b),(a,-u)} := by
  apply flap_patch S hr
  · change (b,-u-S.ℓ b+u) ∈ T.1
    convert hb using 2 <;> ring
  · change (a,-u+u) ∈ T.1
    simpa using ha
  · exact ⟨by linarith [hu.2],by linarith [hu.1]⟩
  · exact hsmall

/-- At both endpoints of a seam trace the open collar forgets the other tile. -/
theorem trace_flap_endpoints {r : ℝ} (hr : 0 < r) (hsmall : ∀ c, 2*r < S.ℓ c)
    {T : S.Hull} {b a : α} (hb : (b,-S.ℓ b) ∈ T.1) (ha : (a,0) ∈ T.1) :
    collar S r (LengthSubst.translate (-r) T) = {(b,r-S.ℓ b)} ∧
    collar S r (LengthSubst.translate r T) = {(a,-r)} := by
  constructor
  · apply core_patch S hr
    · change (b,r-S.ℓ b + -r) ∈ T.1
      convert hb using 2 <;> ring
    · linarith [hsmall b]
    · linarith
  · apply core_patch S hr
    · change (a,-r+r) ∈ T.1
      simpa using ha
    · rfl
    · linarith [hsmall a]

end Charts
end Psc.CollarProjectionDraft
