/- Explicit five-interval certificate for every actual source flap.
   No finite enumeration of substitution or length data is used. -/
import H4LocalTrace
set_option autoImplicit false

namespace Psc.H4FlapAlignment
open Function Set Psc.BDCohomology
open Psc.H4Cech Psc.H4Cech.Cover Psc.H4OpenStars Psc.H4Subdivision
open Psc.H4PartitionNaturality Psc.H4AlignedBinding Psc.H4LocalTrace
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.H4GraphRealization Psc.H4Binding

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable (S : LengthSubst α) (ε : ℝ) (hε : 0<ε) (hsmall : ∀ a, 2*ε<S.ℓ a)
variable (hβ : 1<S.β) {e : ℕ} (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)
variable (hcompressed : ∀ a, 2*(S.β*ε)<S.ℓ a)

noncomputable abbrev P := collarPresentation S ε hε hsmall hβ hprim
noncomputable abbrev F := compressedBond S ε hε hβ hprim hcompressed
noncomputable abbrev U (n : ℕ) := actualStars S ε hε hsmall hβ hprim n

noncomputable def starLabel (n : ℕ) (f : Edge S) (j : ℕ) :
    Fin (U S ε hε hsmall hβ hprim n).n :=
  Fintype.equivFin _ (vertexAt (bdSrc (ofSubst S)) (bdTgt (ofSubst S)) n f j)

theorem mem_starLabel (n : ℕ) (f : Edge S) (r : Psc.H4OpenStars.I) (j : ℕ)
    (hj : j≤n+1) (hnear : |((n+1:ℕ):ℝ)*(r:ℝ)-(j:ℝ)|<1) :
    cellProject S ε hβ hprim ⟨f,r⟩ ∈
      (U S ε hε hsmall hβ hprim n).sets (starLabel S ε hε hsmall hβ hprim n f j) := by
  let idx : SubV (BDVertex α) (Edge S) n ≃ Fin (U S ε hε hsmall hβ hprim n).n :=
    Fintype.equivFin _
  change (P S ε hε hsmall hβ hprim).q ⟨f,r⟩ ∈
    star _ _ (P S ε hε hsmall hβ hprim) n (idx.symm (idx (vertexAt _ _ n f j)))
  rw [idx.symm_apply_apply]
  exact (mem_star _ _ (P S ε hε hsmall hβ hprim) n _ _).mpr ⟨j,hj,rfl,hnear⟩

noncomputable def times : ℕ → ℝ
  | 0 => 0
  | 1 => (S.β-1)/(2*S.β)
  | 2 => (S.β-1/3)/(2*S.β)
  | 3 => (S.β+1/3)/(2*S.β)
  | 4 => (S.β+1)/(2*S.β)
  | _ => 1

include hβ in
theorem times_strict (i j : ℕ) (hij : i<j) (hj : j≤5) : times S i < times S j := by
  have hh : 0<2*S.β := by linarith
  have h0 : 0 < (S.β-1)/(2*S.β) := div_pos (by linarith) hh
  have h1 : (S.β-1)/(2*S.β) < (S.β-1/3)/(2*S.β) := (div_lt_div_iff_of_pos_right hh).mpr (by linarith)
  have h2 : (S.β-1/3)/(2*S.β) < (S.β+1/3)/(2*S.β) := (div_lt_div_iff_of_pos_right hh).mpr (by linarith)
  have h3 : (S.β+1/3)/(2*S.β) < (S.β+1)/(2*S.β) := (div_lt_div_iff_of_pos_right hh).mpr (by linarith)
  have h4 : (S.β+1)/(2*S.β) < 1 := (div_lt_iff₀ hh).mpr (by linarith)
  have hi : i≤5 := by omega
  interval_cases i <;> interval_cases j <;> simp [times] <;> linarith

noncomputable def labels (p : ↥(ofSubst S).L) (k : ℕ) :
    Fin (U S ε hε hsmall hβ hprim 2).n :=
  starLabel S ε hε hsmall hβ hprim 2 (.inr (imageFlap S p)) (min 3 (k-1))

theorem label_steps (p : ↥(ofSubst S).L) :
    erasePauses (walkSteps (labels S ε hε hsmall hβ hprim p) 5) =
      literalSubedges (ofSubst S) (P S ε hε hsmall hβ hprim) (.inr p) := by
  classical
  let f : Edge S := .inr (imageFlap S p)
  let l := starLabel S ε hε hsmall hβ hprim 2 f
  have hne (i j : ℕ) (hi : i≤3) (hj : j≤3) (h : i≠j) : l i ≠ l j := by
    intro he
    apply h
    apply vertexAt_injective_on _ _ (P S ε hε hsmall hβ hprim) 2 f i j hi hj
    exact (Fintype.equivFin _).injective he
  have h01 := hne 0 1 (by omega) (by omega) (by omega)
  have h12 := hne 1 2 (by omega) (by omega) (by omega)
  have h23 := hne 2 3 (by omega) (by omega) (by omega)
  have hp : ((ofSubst S).last p.1.1,(ofSubst S).first p.1.2) ∈ (ofSubst S).L :=
    (imageFlap S p).2
  change erasePauses [(l 0,l 0),(l 0,l 1),(l 1,l 2),(l 2,l 3),(l 3,l 3)] = _
  simp only [erasePauses,if_pos rfl,if_neg h01,if_neg h12,if_neg h23]
  unfold literalSubedges H4LiteralWord.imagePath
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,rawBlock,dif_pos hp]
  rfl


theorem left_label (p : ↥(ofSubst S).L) :
    labels S ε hε hsmall hβ hprim p 0 =
      starLabel S ε hε hsmall hβ hprim 2 (.inl ((ofSubst S).last p.1.1)) 3 := by
  simp [labels,starLabel,vertexAt,bdSrc,bdTgt,imageFlap] <;> rfl

theorem right_label (p : ↥(ofSubst S).L) :
    labels S ε hε hsmall hβ hprim p 5 =
      starLabel S ε hε hsmall hβ hprim 2 (.inl ((ofSubst S).first p.1.2)) 0 := by
  simp [labels,starLabel,vertexAt,bdSrc,bdTgt,imageFlap] <;> rfl

variable (mesh : ℕ)
variable (over : Over (U S ε hε hsmall hβ hprim 2) (U S ε hε hsmall hβ hprim mesh)
    (F S ε hε hβ hprim hcompressed))

theorem flap_first (p : ↥(ofSubst S).L) :
    uniformWalk _ _ (P S ε hε hsmall hβ hprim) _ (F S ε hε hβ hprim hcompressed)
      mesh over (.inr p) 0 = labels S ε hε hsmall hβ hprim p 0 := by
  have hs := mem_starLabel S ε hε hsmall hβ hprim mesh (.inr p) zeroI 0 (by omega) (by simp [zeroI])
  have hm := over.maps _ _ hs
  have hq := compressed_flap_left_pause S ε hε hsmall hβ hprim hcompressed p zeroI
    (by simp [seamParam,zeroI]; nlinarith)
  change F S ε hε hβ hprim hcompressed _ = _ at hq
  rw [hq] at hm
  rw [left_label]
  apply target_vertex_star_unique _ _ (P S ε hε hsmall hβ hprim) 2 (.inl ((ofSubst S).last p.1.1))
  · exact hm
  · exact mem_starLabel S ε hε hsmall hβ hprim 2 _ oneI 3 (by omega) (by norm_num [oneI])

theorem flap_last (p : ↥(ofSubst S).L) :
    uniformWalk _ _ (P S ε hε hsmall hβ hprim) _ (F S ε hε hβ hprim hcompressed)
      mesh over (.inr p) (mesh+1) = labels S ε hε hsmall hβ hprim p 5 := by
  have hs := mem_starLabel S ε hε hsmall hβ hprim mesh (.inr p) oneI (mesh+1) le_rfl (by simp [oneI])
  have hm := over.maps _ _ hs
  have hq := compressed_flap_right_pause S ε hε hsmall hβ hprim hcompressed p oneI
    (by simp [seamParam,oneI]; nlinarith)
  change F S ε hε hβ hprim hcompressed _ = _ at hq
  rw [hq] at hm
  rw [right_label]
  apply source_vertex_star_unique _ _ (P S ε hε hsmall hβ hprim) 2 (.inl ((ofSubst S).first p.1.2))
  · exact hm
  · exact mem_starLabel S ε hε hsmall hβ hprim 2 _ zeroI 0 (by omega) (by norm_num [zeroI])

theorem flap_inside (p : ↥(ofSubst S).L) (j : ℕ) (hj : j<5) (x : ℝ)
    (hl : times S j < x) (hr : x < times S (j+1)) :
    edgeTrace _ _ (P S ε hε hsmall hβ hprim) (F S ε hε hβ hprim hcompressed) (.inr p) x
      ∈ (U S ε hε hsmall hβ hprim 2).sets (labels S ε hε hsmall hβ hprim p j) ∧
    edgeTrace _ _ (P S ε hε hsmall hβ hprim) (F S ε hε hβ hprim hcompressed) (.inr p) x
      ∈ (U S ε hε hsmall hβ hprim 2).sets (labels S ε hε hsmall hβ hprim p (j+1)) := by
  let r := unit x
  have hd : 0<2*S.β := by linarith
  have hx0 : 0≤x := by
    by_cases h : j=0
    · simpa [h,times] using hl.le
    · have h' := times_strict S hβ 0 j (by omega) (by omega)
      change 0<times S j at h'
      exact (h'.trans hl).le
  have hx1 : x≤1 := by
    by_cases h : j+1=5
    · simpa [h,times] using hr.le
    · have h' := times_strict S hβ (j+1) 5 (by omega) (by omega)
      change times S (j+1)<1 at h'
      linarith
  have hrx : (r:ℝ)=x := clamp_of_unit ⟨hx0,hx1⟩
  have hcoord : S.β*seamParam ε r=ε*(2*S.β*x-S.β) := by
    unfold seamParam
    rw [hrx]
    ring
  change F S ε hε hβ hprim hcompressed (cellProject S ε hβ hprim ⟨.inr p,r⟩) ∈ _ ∧
    F S ε hε hβ hprim hcompressed (cellProject S ε hβ hprim ⟨.inr p,r⟩) ∈ _
  have hmid (k : ℕ) (hk : k<3)
      (hlo : (k:ℝ)<3*((2*S.β*x-S.β+1)/2))
      (hhi : 3*((2*S.β*x-S.β+1)/2)<(k:ℝ)+1) :
      F S ε hε hβ hprim hcompressed (cellProject S ε hβ hprim ⟨.inr p,r⟩) ∈
        (U S ε hε hsmall hβ hprim 2).sets (starLabel S ε hε hsmall hβ hprim 2 (.inr (imageFlap S p)) k) ∧
      F S ε hε hβ hprim hcompressed (cellProject S ε hβ hprim ⟨.inr p,r⟩) ∈
        (U S ε hε hsmall hβ hprim 2).sets (starLabel S ε hε hsmall hβ hprim 2 (.inr (imageFlap S p)) (k+1)) := by
    have hkn : (k:ℝ)≥0 := by positivity
    have hkn' : (k:ℝ)+1≤3 := by exact_mod_cast (show k+1≤3 by omega)
    have ha : -1<2*S.β*x-S.β := by linarith
    have hb : 2*S.β*x-S.β<1 := by linarith
    have hlt : -ε<S.β*seamParam ε r := by rw [hcoord]; nlinarith
    have hgt : S.β*seamParam ε r<ε := by rw [hcoord]; nlinarith
    rw [show F S ε hε hβ hprim hcompressed _ = _ from compressed_flap_middle S ε hε hsmall hβ hprim hcompressed p r hlt hgt]
    have he : (S.β*seamParam ε r+ε)/(2*ε)=(2*S.β*x-S.β+1)/2 := by
      rw [hcoord]
      field_simp [hε.ne']
    have hunit : (2*S.β*x-S.β+1)/2 ∈ Psc.H4CellularGeometry.I := ⟨by linarith,by linarith⟩
    have hc : ((unit ((S.β*seamParam ε r+ε)/(2*ε))):ℝ)=(2*S.β*x-S.β+1)/2 := by
      change Psc.H4CellularGeometry.clamp _ = _
      rw [he,clamp_of_unit hunit]
    constructor
    · apply mem_starLabel S ε hε hsmall hβ hprim 2 _ _ k (by omega)
      rw [hc,abs_lt]
      norm_num
      constructor <;> linarith
    · apply mem_starLabel S ε hε hsmall hβ hprim 2 _ _ (k+1) (by omega)
      rw [hc,abs_lt]
      push_cast
      norm_num
      constructor <;> linarith
  interval_cases j
  · have h := (lt_div_iff₀ hd).mp (show x<(S.β-1)/(2*S.β) from hr)
    have hh : S.β*seamParam ε r≤ -ε := by rw [hcoord]; nlinarith
    rw [show F S ε hε hβ hprim hcompressed _ = _ from compressed_flap_left_pause S ε hε hsmall hβ hprim hcompressed p r hh]
    have hmem := mem_starLabel S ε hε hsmall hβ hprim 2 (.inl ((ofSubst S).last p.1.1))
      oneI 3 (by omega) (by norm_num [oneI])
    rw [←left_label S ε hε hsmall hβ hprim p] at hmem
    exact ⟨hmem,hmem⟩
  · have h1 := (div_lt_iff₀ hd).mp (show (S.β-1)/(2*S.β)<x from hl)
    have h2 := (lt_div_iff₀ hd).mp (show x<(S.β-1/3)/(2*S.β) from hr)
    exact hmid 0 (by omega) (by norm_num; nlinarith) (by norm_num; nlinarith)
  · have h1 := (div_lt_iff₀ hd).mp (show (S.β-1/3)/(2*S.β)<x from hl)
    have h2 := (lt_div_iff₀ hd).mp (show x<(S.β+1/3)/(2*S.β) from hr)
    exact hmid 1 (by omega) (by norm_num; nlinarith) (by norm_num; nlinarith)
  · have h1 := (div_lt_iff₀ hd).mp (show (S.β+1/3)/(2*S.β)<x from hl)
    have h2 := (lt_div_iff₀ hd).mp (show x<(S.β+1)/(2*S.β) from hr)
    exact hmid 2 (by omega) (by norm_num; nlinarith) (by norm_num; nlinarith)
  · have h := (div_lt_iff₀ hd).mp (show (S.β+1)/(2*S.β)<x from hl)
    have hh : ε≤S.β*seamParam ε r := by rw [hcoord]; nlinarith
    rw [show F S ε hε hβ hprim hcompressed _ = _ from compressed_flap_right_pause S ε hε hsmall hβ hprim hcompressed p r hh]
    have hmem := mem_starLabel S ε hε hsmall hβ hprim 2 (.inl ((ofSubst S).first p.1.2))
      zeroI 0 (by omega) (by norm_num [zeroI])
    rw [←right_label S ε hε hsmall hβ hprim p] at hmem
    exact ⟨hmem,hmem⟩

/-- Full path certificate for the source-flap summand of GeometryPathBinding. -/
noncomputable def alignedFlap (p : ↥(ofSubst S).L) :
    AlignedEdge S ε hε hsmall hβ hprim hcompressed mesh over (.inr p) where
  steps := 5
  positive := by omega
  time := times S
  label := labels S ε hε hsmall hβ hprim p
  strict := times_strict S hβ
  start := rfl
  finish := rfl
  first := flap_first S ε hε hsmall hβ hprim hcompressed mesh over p
  last := flap_last S ε hε hsmall hβ hprim hcompressed mesh over p
  inside := flap_inside S ε hε hsmall hβ hprim hcompressed p
  literal := label_steps S ε hε hsmall hβ hprim p

end Psc.H4FlapAlignment
