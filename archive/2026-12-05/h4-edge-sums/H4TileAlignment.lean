/- Physical-coordinate chains: every positive-real child core and every
   internal legal seam have the exact literal oriented target block. -/
import H4PartitionAssembly
set_option autoImplicit false
namespace Psc.H4TileAlignment
open Function Set Psc.BDCohomology
open Psc.H4Cech Psc.H4Cech.Cover Psc.H4OpenStars Psc.H4Subdivision
open Psc.H4PartitionNaturality Psc.H4AlignedBinding Psc.H4LocalTrace
open Psc.H4FlapAlignment (starLabel mem_starLabel)
open Psc.H4PartitionAssembly
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.H4GraphRealization Psc.H4Binding

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable (S : LengthSubst α) (ε : ℝ) (hε : 0<ε) (hsmall : ∀ a, 2*ε<S.ℓ a)
variable (hβ : 1<S.β) {e : ℕ} (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)
variable (hc : ∀ a, 2*(S.β*ε)<S.ℓ a)
noncomputable abbrev Q := collarPresentation S ε hε hsmall hβ hprim
noncomputable abbrev V := actualStars S ε hε hsmall hβ hprim 2
noncomputable abbrev label := starLabel S ε hε hsmall hβ hprim 2
noncomputable abbrev F := compressedBond S ε hε hβ hprim hc

noncomputable def physicalTime (a : α) (x : ℝ) : ℝ :=
  (x-S.β*ε)/(S.β*S.ℓ a-2*(S.β*ε))

noncomputable def trace (a : α) (x : ℝ) :=
  F S ε hε hβ hprim hc (cellProject S ε hβ hprim ⟨.inl a,unit (physicalTime S ε a x)⟩)

include hsmall in
theorem physical_den (a : α) : 0<S.β*S.ℓ a-2*(S.β*ε) := by
  have hh : 0<S.ℓ a-2*ε := by linarith [hsmall a]
  nlinarith [mul_pos S.β_pos hh]

include hsmall in
theorem physical_coordinate (a : α) (x : ℝ)
    (hx : S.β*ε≤x) (hx' : x≤S.β*S.ℓ a-S.β*ε) :
    S.β*tileParam S ε a (unit (physicalTime S ε a x))=x := by
  have hd := physical_den S ε hsmall a
  have hmem : physicalTime S ε a x ∈ Psc.H4CellularGeometry.I := by
    unfold physicalTime
    exact ⟨div_nonneg (by linarith) hd.le,(div_le_iff₀ hd).mpr (by linarith)⟩
  have hh : ((unit (physicalTime S ε a x)):ℝ)=physicalTime S ε a x := clamp_of_unit hmem
  rw [tileParam,hh,physicalTime]
  calc
    _ = S.β*ε + ((x-S.β*ε)/(S.β*S.ℓ a-2*(S.β*ε)))*(S.β*S.ℓ a-2*(S.β*ε)) := by ring
    _ = x := by rw [div_mul_cancel₀ _ hd.ne']; ring

section Affine
variable {Y : Type*} [TopologicalSpace Y]
variable (U : Cover Y) (g : ℝ → Y) (lab : ℕ → Fin U.n)
variable (l r : ℝ) (hlr : l<r)

/-- An affine traversal of one edge, split at its two mesh-2 vertices. -/
noncomputable def affineChain
    (inside : ∀ j : ℕ, j<3 → ∀ x : ℝ, l+(r-l)*(j:ℝ)/3<x →
      x<l+(r-l)*((j+1:ℕ):ℝ)/3 → g x ∈ U.sets (lab j) ∧ g x ∈ U.sets (lab (j+1))) :
    Chain U g l r (lab 0) (lab 3) where
  count := 3
  time j := l+(r-l)*(j:ℝ)/3
  label := lab
  start := by simp
  finish := by norm_num <;> ring
  first := rfl
  last := rfl
  strict := by
    intro i j hij hj
    have h : (i:ℝ)<j := by exact_mod_cast hij
    nlinarith [mul_pos (sub_pos.mpr hlr) (sub_pos.mpr h)]
  inside := inside
end Affine

theorem block_steps (f : Edge S) :
    walkSteps (label S ε hε hsmall hβ hprim f) 3 =
      block (ofSubst S) (Q S ε hε hsmall hβ hprim) f := by
  rfl

theorem block_no_pauses (f : Edge S) :
    erasePauses (block (ofSubst S) (Q S ε hε hsmall hβ hprim) f) =
      block (ofSubst S) (Q S ε hε hsmall hβ hprim) f := by
  let l := label S ε hε hsmall hβ hprim f
  have hne (i j : ℕ) (hi : i≤3) (hj : j≤3) (h : i≠j) : l i≠l j := by
    intro he
    apply h
    apply vertexAt_injective_on _ _ (Q S ε hε hsmall hβ hprim) 2 f i j hi hj
    exact (Fintype.equivFin _).injective he
  rw [←block_steps S ε hε hsmall hβ hprim f]
  simp [walkSteps,erasePauses,show l 0≠l 1 from hne 0 1 (by omega) (by omega) (by omega),
    show l 1≠l 2 from hne 1 2 (by omega) (by omega) (by omega),
    show l 2≠l 3 from hne 2 3 (by omega) (by omega) (by omega),l]

/-- Each literally placed child has a full target-tile interval, with
    no extraneous flap or reversal. -/
noncomputable def childChain (a b : α) (p : ℝ)
    (hp : (b,p) ∈ S.place (S.σ a) 0) :
    Chain (V S ε hε hsmall hβ hprim) (trace S ε hε hβ hprim hc a)
      (p+S.β*ε) (p+S.ℓ b-S.β*ε)
      (label S ε hε hsmall hβ hprim (.inl b) 0)
      (label S ε hε hsmall hβ hprim (.inl b) 3) := by
  have hbounds := S.place_mem_bounds hp
  rw [S.eigen] at hbounds
  refine affineChain _ _ _ _ _ (by linarith [hc b]) ?_
  intro j hj x hl hr
  let L := p+S.β*ε
  let R := p+S.ℓ b-S.β*ε
  have hden : 0<R-L := by dsimp [R,L]; linarith [hc b]
  have hj0 : 0≤(j:ℝ) := by positivity
  have hj1 : ((j+1:ℕ):ℝ)≤3 := by exact_mod_cast (show j+1≤3 by omega)
  have hxL : L<x := by
    change L+(R-L)*(j:ℝ)/3<x at hl
    nlinarith [mul_nonneg hden.le hj0]
  have hxR : x<R := by
    change x<L+(R-L)*((j+1:ℕ):ℝ)/3 at hr
    nlinarith [mul_nonneg hden.le (sub_nonneg.mpr hj1)]
  have hx0 : S.β*ε≤x := by dsimp [L] at hxL; dsimp at hbounds; linarith [hbounds.1]
  have hx1 : x≤S.β*S.ℓ a-S.β*ε := by dsimp [R] at hxR; dsimp at hbounds; linarith [hbounds.2]
  let r := unit (physicalTime S ε a x)
  have hcoord := physical_coordinate S ε hsmall a x hx0 hx1
  have ht : ε≤S.β*tileParam S ε a r-p := by
    rw [hcoord]
    dsimp [L] at hxL
    nlinarith [mul_pos (sub_pos.mpr hβ) hε]
  have ht' : S.β*tileParam S ε a r-p≤S.ℓ b-ε := by
    rw [hcoord]
    dsimp [R] at hxR
    nlinarith [mul_pos (sub_pos.mpr hβ) hε]
  unfold trace
  rw [show F S ε hε hβ hprim hc _ = _ from compressed_tile_child S ε hε hsmall hβ hprim hc a b p r hp ht ht',hcoord]
  have hrl : 0≤(x-L)/(R-L) := div_nonneg (sub_nonneg.mpr hxL.le) hden.le
  have hrr : (x-L)/(R-L)≤1 := (div_le_iff₀ hden).mpr (by linarith)
  have he : (x-p-S.β*ε)/(S.ℓ b-2*(S.β*ε))=(x-L)/(R-L) := by
    dsimp [L,R]
    congr 1 <;> ring
  have hcoord' : ((unit ((x-p-S.β*ε)/(S.ℓ b-2*(S.β*ε)))):ℝ)=(x-L)/(R-L) := by
    change Psc.H4CellularGeometry.clamp _ = _
    rw [he,clamp_of_unit ⟨hrl,hrr⟩]
  have hlo : (j:ℝ)<3*((x-L)/(R-L)) := by
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ hden).mpr
    change L+(R-L)*(j:ℝ)/3<x at hl
    nlinarith
  have hhi : 3*((x-L)/(R-L))<(j:ℝ)+1 := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).mpr
    change x<L+(R-L)*((j+1:ℕ):ℝ)/3 at hr
    push_cast at hr
    nlinarith
  constructor
  · apply mem_starLabel S ε hε hsmall hβ hprim 2 _ _ j (by omega)
    rw [hcoord',abs_lt]
    norm_num
    constructor <;> linarith
  · apply mem_starLabel S ε hε hsmall hβ hprim 2 _ _ (j+1) (by omega)
    rw [hcoord',abs_lt]
    push_cast
    norm_num
    constructor <;> linarith

theorem child_steps (a b : α) (p : ℝ) (hp : (b,p) ∈ S.place (S.σ a) 0) :
    erasePauses (walkSteps (childChain S ε hε hsmall hβ hprim hc a b p hp).label
      (childChain S ε hε hsmall hβ hprim hc a b p hp).count) =
      block (ofSubst S) (Q S ε hε hsmall hβ hprim) (.inl b) := by
  change erasePauses (walkSteps (label S ε hε hsmall hβ hprim (.inl b)) 3) = _
  rw [block_steps,block_no_pauses]

theorem label_left_seam (p : ↥(ofSubst S).L) :
    label S ε hε hsmall hβ hprim (.inl p.1.1) 3 =
      label S ε hε hsmall hβ hprim (.inr p) 0 := by
  simp [label,starLabel,vertexAt,bdSrc,bdTgt] <;> rfl

theorem label_right_seam (p : ↥(ofSubst S).L) :
    label S ε hε hsmall hβ hprim (.inr p) 3 =
      label S ε hε hsmall hβ hprim (.inl p.1.2) 0 := by
  simp [label,starLabel,vertexAt,bdSrc,bdTgt] <;> rfl

/- Far-to-near side of the internal seam: the clipped child ramp is
    constantly one; no target cochain increment occurs. -/
include hsmall in
theorem left_pause (a : α) (p : ↥(ofSubst S).L) (q x : ℝ)
    (hb : (p.1.1,q-S.ℓ p.1.1) ∈ S.place (S.σ a) 0)
    (ha : (p.1.2,q) ∈ S.place (S.σ a) 0)
    (hx : q-S.β*ε≤x) (hx' : x≤q-ε) :
    trace S ε hε hβ hprim hc a x =
      cellProject S ε hβ hprim ⟨.inl p.1.1,oneI⟩ := by
  have hbnd := S.place_mem_bounds hb
  have habnd := S.place_mem_bounds ha
  rw [S.eigen] at hbnd habnd
  have h0 : S.β*ε≤x := by
    have h := hc p.1.1
    dsimp at hbnd
    linarith [hbnd.1]
  have h1 : x≤S.β*S.ℓ a-S.β*ε := by
    dsimp at habnd
    nlinarith [habnd.2,hc p.1.2,mul_pos (sub_pos.mpr hβ) hε]
  let r := unit (physicalTime S ε a x)
  have hcoord := physical_coordinate S ε hsmall a x h0 h1
  have ht : ε≤S.β*tileParam S ε a r-(q-S.ℓ p.1.1) := by
    rw [hcoord]
    nlinarith [hc p.1.1,mul_pos (sub_pos.mpr hβ) hε]
  have ht' : S.β*tileParam S ε a r-(q-S.ℓ p.1.1)≤S.ℓ p.1.1-ε := by
    rw [hcoord]; linarith
  unfold trace
  rw [show F S ε hε hβ hprim hc _ = _ from compressed_tile_child S ε hε hsmall hβ hprim hc a p.1.1 _ r hb ht ht',hcoord]
  have hd : 0<S.ℓ p.1.1-2*(S.β*ε) := by linarith [hc p.1.1]
  have hh : ((unit ((x-(q-S.ℓ p.1.1)-S.β*ε)/(S.ℓ p.1.1-2*(S.β*ε)))):ℝ)=1 := by
    apply Psc.H4CellularGeometry.clamp_one
    exact (le_div_iff₀ hd).mpr (by linarith)
  exact congrArg (fun t : Psc.H4OpenStars.I => cellProject S ε hβ hprim ⟨.inl p.1.1,t⟩)
    (Subtype.ext hh)

/- Near-to-far side of the internal seam: the clipped child ramp is
    constantly zero. -/
include hsmall in
theorem right_pause (a : α) (p : ↥(ofSubst S).L) (q x : ℝ)
    (hb : (p.1.1,q-S.ℓ p.1.1) ∈ S.place (S.σ a) 0)
    (ha : (p.1.2,q) ∈ S.place (S.σ a) 0)
    (hx : q+ε≤x) (hx' : x≤q+S.β*ε) :
    trace S ε hε hβ hprim hc a x =
      cellProject S ε hβ hprim ⟨.inl p.1.2,zeroI⟩ := by
  have hbnd := S.place_mem_bounds hb
  have habnd := S.place_mem_bounds ha
  rw [S.eigen] at hbnd habnd
  have h0 : S.β*ε≤x := by dsimp at hbnd; nlinarith [hbnd.1,hc p.1.1,mul_pos (sub_pos.mpr hβ) hε]
  have h1 : x≤S.β*S.ℓ a-S.β*ε := by dsimp at habnd; linarith [habnd.2,hc p.1.2]
  let r := unit (physicalTime S ε a x)
  have hcoord := physical_coordinate S ε hsmall a x h0 h1
  have ht : ε≤S.β*tileParam S ε a r-q := by rw [hcoord]; linarith
  have ht' : S.β*tileParam S ε a r-q≤S.ℓ p.1.2-ε := by
    rw [hcoord]
    nlinarith [hc p.1.2,mul_pos (sub_pos.mpr hβ) hε]
  unfold trace
  rw [show F S ε hε hβ hprim hc _ = _ from compressed_tile_child S ε hε hsmall hβ hprim hc a p.1.2 q r ha ht ht',hcoord]
  have hd : 0<S.ℓ p.1.2-2*(S.β*ε) := by linarith [hc p.1.2]
  have hh : ((unit ((x-q-S.β*ε)/(S.ℓ p.1.2-2*(S.β*ε)))):ℝ)=0 := by
    apply Psc.H4CellularGeometry.clamp_zero
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  exact congrArg (fun t : Psc.H4OpenStars.I => cellProject S ε hβ hprim ⟨.inl p.1.2,t⟩)
    (Subtype.ext hh)

noncomputable def internalFlapChain (a : α) (p : ↥(ofSubst S).L) (q : ℝ)
    (hb : (p.1.1,q-S.ℓ p.1.1) ∈ S.place (S.σ a) 0)
    (ha : (p.1.2,q) ∈ S.place (S.σ a) 0) :
    Chain (V S ε hε hsmall hβ hprim) (trace S ε hε hβ hprim hc a)
      (q-ε) (q+ε) (label S ε hε hsmall hβ hprim (.inr p) 0)
      (label S ε hε hsmall hβ hprim (.inr p) 3) := by
  have hbnd := S.place_mem_bounds hb
  have habnd := S.place_mem_bounds ha
  rw [S.eigen] at hbnd habnd
  refine affineChain _ _ _ _ _ (by linarith) ?_
  intro j hj x hl hr
  have hj0 : 0≤(j:ℝ) := by positivity
  have hj1 : ((j+1:ℕ):ℝ)≤3 := by exact_mod_cast (show j+1≤3 by omega)
  have hxL : q-ε<x := by nlinarith [mul_nonneg hε.le hj0]
  have hxR : x<q+ε := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hj1)]
  have h0 : S.β*ε≤x := by dsimp at hbnd; nlinarith [hbnd.1,hc p.1.1,mul_pos (sub_pos.mpr hβ) hε]
  have h1 : x≤S.β*S.ℓ a-S.β*ε := by dsimp at habnd; nlinarith [habnd.2,hc p.1.2,mul_pos (sub_pos.mpr hβ) hε]
  let r := unit (physicalTime S ε a x)
  have hcoord := physical_coordinate S ε hsmall a x h0 h1
  have ht : -ε<S.β*tileParam S ε a r-q := by rw [hcoord]; linarith
  have ht' : S.β*tileParam S ε a r-q<ε := by rw [hcoord]; linarith
  unfold trace
  rw [show F S ε hε hβ hprim hc _ = _ from compressed_tile_flap S ε hε hsmall hβ hprim hc a p q r hb ha ht ht',hcoord]
  have hd : 0<2*ε := by linarith
  have hunit : (x-q+ε)/(2*ε) ∈ Psc.H4CellularGeometry.I :=
    ⟨div_nonneg (by linarith) hd.le,(div_le_iff₀ hd).mpr (by linarith)⟩
  have hcl : ((unit ((x-q+ε)/(2*ε))):ℝ)=(x-q+ε)/(2*ε) := clamp_of_unit hunit
  have hlo : (j:ℝ)<3*((x-q+ε)/(2*ε)) := by
    rw [←mul_div_assoc]
    apply (lt_div_iff₀ hd).mpr
    nlinarith
  have hhi : 3*((x-q+ε)/(2*ε))<(j:ℝ)+1 := by
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ hd).mpr
    push_cast at hr
    nlinarith
  constructor
  · apply mem_starLabel S ε hε hsmall hβ hprim 2 _ _ j (by omega)
    rw [hcl,abs_lt]; norm_num
    constructor <;> linarith
  · apply mem_starLabel S ε hε hsmall hβ hprim 2 _ _ (j+1) (by omega)
    rw [hcl,abs_lt]; push_cast; norm_num
    constructor <;> linarith

noncomputable def seamCert (a : α) (p : ↥(ofSubst S).L) (q : ℝ)
    (hb : (p.1.1,q-S.ℓ p.1.1) ∈ S.place (S.σ a) 0)
    (ha : (p.1.2,q) ∈ S.place (S.σ a) 0) :
    Cert (U:=V S ε hε hsmall hβ hprim) (g:=trace S ε hε hβ hprim hc a)
      (q-S.β*ε) (q+S.β*ε)
      (label S ε hε hsmall hβ hprim (.inl p.1.1) 3)
      (label S ε hε hsmall hβ hprim (.inl p.1.2) 0)
      (block (ofSubst S) (Q S ε hε hsmall hβ hprim) (.inr p)) := by
  let l := label S ε hε hsmall hβ hprim (.inr p) 0
  let r := label S ε hε hsmall hβ hprim (.inr p) 3
  have hL : label S ε hε hsmall hβ hprim (.inl p.1.1) 3=l :=
    label_left_seam S ε hε hsmall hβ hprim p
  have hR : r=label S ε hε hsmall hβ hprim (.inl p.1.2) 0 :=
    label_right_seam S ε hε hsmall hβ hprim p
  have hδ : ε<S.β*ε := by nlinarith [mul_pos (sub_pos.mpr hβ) hε]
  let A : Cert (U:=V S ε hε hsmall hβ hprim) (g:=trace S ε hε hβ hprim hc a)
    (q-S.β*ε) (q-ε) l l [] := certPause l (by linarith) (by
      intro x hl hr
      rw [left_pause S ε hε hsmall hβ hprim hc a p q x hb ha hl.le hr.le,←hL]
      exact mem_starLabel S ε hε hsmall hβ hprim 2 _ oneI 3 (by omega) (by norm_num [oneI]))
  let B : Cert (U:=V S ε hε hsmall hβ hprim) (g:=trace S ε hε hβ hprim hc a)
    (q-ε) (q+ε) l r (block (ofSubst S) (Q S ε hε hsmall hβ hprim) (.inr p)) :=
    ⟨internalFlapChain S ε hε hsmall hβ hprim hc a p q hb ha,by
      change erasePauses (walkSteps (label S ε hε hsmall hβ hprim (.inr p)) 3)=_
      rw [block_steps,block_no_pauses]⟩
  let C : Cert (U:=V S ε hε hsmall hβ hprim) (g:=trace S ε hε hβ hprim hc a)
    (q+ε) (q+S.β*ε) r r [] := certPause r (by linarith) (by
      intro x hl hr
      rw [right_pause S ε hε hsmall hβ hprim hc a p q x hb ha hl.le hr.le,hR]
      exact mem_starLabel S ε hε hsmall hβ hprim 2 _ zeroI 0 (by omega) (by norm_num [zeroI]))
  have out := certAppend (certAppend A B) C
  simpa only [List.nil_append,List.append_nil,←hL,hR] using out

/-- Structural recursion on the literal child word. At each step the
    next child's offset is the right endpoint of the preceding child.
    Membership and seam legality are restricted to suffixes, so no
    guessed adjacency or occurrence identification enters the chain. -/
noncomputable def wordCert (a : α) (w : List α) (p : ℝ) (hne : w≠[])
    (hplace : ∀ b q, (b,q) ∈ S.place w p → (b,q) ∈ S.place (S.σ a) 0)
    (hlegal : ∀ q∈pairs w, q ∈ (ofSubst S).L) :
    Cert (U:=V S ε hε hsmall hβ hprim) (g:=trace S ε hε hβ hprim hc a)
      (p+S.β*ε) (p+(w.map S.ℓ).sum-S.β*ε)
      (label S ε hε hsmall hβ hprim (.inl (w.head hne)) 0)
      (label S ε hε hsmall hβ hprim (.inl (w.getLast hne)) 3)
      ((H4LiteralWord.orderedWord w).flatMap (rawBlock (ofSubst S) (Q S ε hε hsmall hβ hprim))) := by
  cases w with
  | nil => contradiction
  | cons b w =>
    have hb : (b,p) ∈ S.place (S.σ a) 0 := hplace b p (by simp [LengthSubst.place])
    let A := childChain S ε hε hsmall hβ hprim hc a b p hb
    have Ac : Cert (U:=V S ε hε hsmall hβ hprim) (g:=trace S ε hε hβ hprim hc a)
      (p+S.β*ε) (p+S.ℓ b-S.β*ε)
      (label S ε hε hsmall hβ hprim (.inl b) 0)
      (label S ε hε hsmall hβ hprim (.inl b) 3)
      (block (ofSubst S) (Q S ε hε hsmall hβ hprim) (.inl b)) :=
      ⟨A,child_steps S ε hε hsmall hβ hprim hc a b p hb⟩
    cases w with
    | nil =>
      simpa [H4LiteralWord.orderedWord,rawBlock] using Ac
    | cons c rest =>
      let q := p+S.ℓ b
      have hp : (b,c) ∈ (ofSubst S).L := hlegal (b,c) (by simp [pairs])
      let f : ↥(ofSubst S).L := ⟨(b,c),hp⟩
      have hpb : (f.1.1,q-S.ℓ f.1.1) ∈ S.place (S.σ a) 0 := by
        change (b,p+S.ℓ b-S.ℓ b) ∈ _
        simpa using hb
      have hpc : (f.1.2,q) ∈ S.place (S.σ a) 0 := hplace c q (by simp [q,LengthSubst.place])
      let B := seamCert S ε hε hsmall hβ hprim hc a f q hpb hpc
      have htail : ∀ b' q', (b',q') ∈ S.place (c::rest) q →
          (b',q') ∈ S.place (S.σ a) 0 := by
        intro b' q' ht
        apply hplace
        exact List.mem_cons_of_mem _ ht
      have htaillegal : ∀ v∈pairs (c::rest), v∈(ofSubst S).L := by
        intro v hv
        exact hlegal v (List.mem_cons_of_mem _ hv)
      let C := wordCert a (c::rest) q (by simp) htail htaillegal
      have out := certAppend (certAppend Ac B) C
      have hp' : (b,c) ∈ Psc.PeriodicPartnerFixedPointHull.legalSeams S := hp
      simpa [q,f,add_assoc,H4LiteralWord.orderedWord,rawBlock,hp,hp'] using out

noncomputable def fullWordCert (a : α) :
    Cert (U:=V S ε hε hsmall hβ hprim) (g:=trace S ε hε hβ hprim hc a)
      (S.β*ε) (S.β*S.ℓ a-S.β*ε)
      (label S ε hε hsmall hβ hprim (.inl ((ofSubst S).first a)) 0)
      (label S ε hε hsmall hβ hprim (.inl ((ofSubst S).last a)) 3)
      (literalSubedges (ofSubst S) (Q S ε hε hsmall hβ hprim) (.inl a)) := by
  have h := wordCert S ε hε hsmall hβ hprim hc a (S.σ a) 0 (S.ne_nil a)
    (fun _ _ h => h) (fun p hp => (ofSubst S).interior a p hp)
  simpa [zero_add,S.eigen,literalSubedges,H4LiteralWord.imagePath,Data.first,Data.last] using h

include hsmall in
theorem tile_start_image (a : α) :
    F S ε hε hβ hprim hc (cellProject S ε hβ hprim ⟨.inl a,zeroI⟩) =
      cellProject S ε hβ hprim ⟨.inl ((ofSubst S).first a),zeroI⟩ := by
  let b := (ofSubst S).first a
  have hp : (b,0) ∈ S.place (S.σ a) 0 := place_head S (S.ne_nil a) 0
  have hcoord : S.β*tileParam S ε a zeroI=S.β*ε := by simp [tileParam,zeroI]
  have hδ : ε<S.β*ε := by nlinarith [mul_pos (sub_pos.mpr hβ) hε]
  have ht : ε ≤ S.β*tileParam S ε a zeroI-0 := by rw [hcoord]; linarith
  have ht' : S.β*tileParam S ε a zeroI-0 ≤ S.ℓ b-ε := by rw [hcoord]; linarith [hc b]
  rw [show F S ε hε hβ hprim hc _ = _ from
    compressed_tile_child S ε hε hsmall hβ hprim hc a b 0 zeroI hp ht ht',hcoord]
  congr 1
  congr 1
  apply Subtype.ext
  simp [unit,Psc.H4CellularGeometry.clamp,zeroI]

include hsmall in
theorem tile_end_image (a : α) :
    F S ε hε hβ hprim hc (cellProject S ε hβ hprim ⟨.inl a,oneI⟩) =
      cellProject S ε hβ hprim ⟨.inl ((ofSubst S).last a),oneI⟩ := by
  let b := (ofSubst S).last a
  let p := S.β*S.ℓ a-S.ℓ b
  have hp : (b,p) ∈ S.place (S.σ a) 0 := by
    have h := S.place_last (S.ne_nil a) 0
    rw [S.eigen] at h
    simpa [p,b,Data.last] using h
  have hcoord : S.β*tileParam S ε a oneI=S.β*S.ℓ a-S.β*ε := by
    simp [tileParam,oneI]
    ring
  have hδ : ε<S.β*ε := by nlinarith [mul_pos (sub_pos.mpr hβ) hε]
  have ht : ε ≤ S.β*tileParam S ε a oneI-p := by rw [hcoord]; dsimp [p]; linarith [hc b]
  have ht' : S.β*tileParam S ε a oneI-p ≤ S.ℓ b-ε := by rw [hcoord]; dsimp [p]; linarith
  rw [show F S ε hε hβ hprim hc _ = _ from
    compressed_tile_child S ε hε hsmall hβ hprim hc a b p oneI hp ht ht',hcoord]
  have hd : 0<S.ℓ b-2*(S.β*ε) := by linarith [hc b]
  congr 1
  congr 1
  apply Subtype.ext
  change Psc.H4CellularGeometry.clamp _ = 1
  rw [show (S.β*S.ℓ a-S.β*ε-p-S.β*ε)/(S.ℓ b-2*(S.β*ε))=1 by
    apply (div_eq_iff hd.ne').mpr
    dsimp [p]; ring]
  simp [Psc.H4CellularGeometry.clamp]

variable (mesh : ℕ)
variable (over : Over (V S ε hε hsmall hβ hprim) (actualStars S ε hε hsmall hβ hprim mesh)
  (F S ε hε hβ hprim hc))

theorem tile_first (a : α) :
    uniformWalk _ _ (Q S ε hε hsmall hβ hprim) _ (F S ε hε hβ hprim hc)
      mesh over (.inl a) 0 = label S ε hε hsmall hβ hprim (.inl ((ofSubst S).first a)) 0 := by
  have hs := mem_starLabel S ε hε hsmall hβ hprim mesh (.inl a) zeroI 0 (by omega) (by simp [zeroI])
  have hm := over.maps _ _ hs
  rw [tile_start_image S ε hε hsmall hβ hprim hc a] at hm
  apply source_vertex_star_unique _ _ (Q S ε hε hsmall hβ hprim) 2 (.inl ((ofSubst S).first a))
  · exact hm
  · exact mem_starLabel S ε hε hsmall hβ hprim 2 _ zeroI 0 (by omega) (by norm_num [zeroI])

theorem tile_last (a : α) :
    uniformWalk _ _ (Q S ε hε hsmall hβ hprim) _ (F S ε hε hβ hprim hc)
      mesh over (.inl a) (mesh+1) = label S ε hε hsmall hβ hprim (.inl ((ofSubst S).last a)) 3 := by
  have hs := mem_starLabel S ε hε hsmall hβ hprim mesh (.inl a) oneI (mesh+1) le_rfl (by simp [oneI])
  have hm := over.maps _ _ hs
  rw [tile_end_image S ε hε hsmall hβ hprim hc a] at hm
  apply target_vertex_star_unique _ _ (Q S ε hε hsmall hβ hprim) 2 (.inl ((ofSubst S).last a))
  · exact hm
  · exact mem_starLabel S ε hε hsmall hβ hprim 2 _ oneI 3 (by omega) (by norm_num [oneI])

/-- Normalize the actual physical word partition to the source tile
    parameter interval. The map is strictly increasing since βℓ(a)>2βε. -/
noncomputable def alignedTile (a : α) :
    AlignedEdge S ε hε hsmall hβ hprim hc mesh over (.inl a) := by
  let C := fullWordCert S ε hε hsmall hβ hprim hc a
  let A := C.1
  let d := S.β*S.ℓ a-2*(S.β*ε)
  have hd : 0<d := physical_den S ε hsmall a
  refine {
    steps := A.count
    positive := ?_
    time := fun j => physicalTime S ε a (A.time j)
    label := A.label
    strict := ?_
    start := ?_
    finish := ?_
    first := ?_
    last := ?_
    inside := ?_
    literal := C.2 }
  · by_contra h
    have h0 : A.count=0 := by omega
    have he := A.finish
    rw [h0,A.start] at he
    dsimp [d] at hd
    linarith
  · intro i j hij hj
    unfold physicalTime
    exact (div_lt_div_iff_of_pos_right hd).mpr (sub_lt_sub_right (A.strict i j hij hj) _)
  · rw [A.start]
    simp [physicalTime]
  · rw [A.finish]
    unfold physicalTime
    apply (div_eq_iff hd.ne').mpr
    ring
  · rw [A.first]
    exact tile_first S ε hε hsmall hβ hprim hc mesh over a
  · rw [A.last]
    exact tile_last S ε hε hsmall hβ hprim hc mesh over a
  · intro j hj x hl hr
    let y := S.β*ε+d*x
    have h1 := (div_lt_iff₀ hd).mp hl
    have h2 := (lt_div_iff₀ hd).mp hr
    have hlo : A.time j<y := by dsimp [y,d] at *; nlinarith
    have hhi : y<A.time (j+1) := by dsimp [y,d] at *; nlinarith
    have hy : physicalTime S ε a y=x := by
      unfold physicalTime
      apply (div_eq_iff hd.ne').mpr
      dsimp [y,d]; ring
    have hm := A.inside j hj y hlo hhi
    unfold trace at hm
    rw [hy] at hm
    exact hm

end Psc.H4TileAlignment
