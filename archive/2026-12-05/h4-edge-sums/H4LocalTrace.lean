/- Pointwise source-bound geometry of compressed inflation.
   No cochain equality or path certificate is assumed. -/
import H4AlignedBinding
import H4CollarInterop

set_option autoImplicit false

namespace Psc.H4LocalTrace
open Function Set Psc.BDCohomology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerFixedPointHull
open Psc.H4CollarHull Psc.H4GraphRealization Psc.H4CellularGeometry
open Psc.H4Binding

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable (S : LengthSubst α) (ε : ℝ) (hε : 0 < ε)
variable (hsmall : ∀ a, 2*ε < S.ℓ a)
variable (hβ : 1 < S.β) {e : ℕ}
variable (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)
variable (hcompressed : ∀ a, 2*(S.β*ε) < S.ℓ a)

noncomputable def unit (x : ℝ) : I := ⟨clamp x,clamp_mem x⟩

theorem clamp_of_unit {x : ℝ} (h : x ∈ I) : clamp x = x := by
  simp [clamp,min_eq_right h.2,max_eq_right h.1]

/- An actual placed tile in the collar core fixes the quotient point,
    including either of the closed core endpoints. -/
include hε hsmall in
theorem project_tile_coordinate (T : LocalHull S) (a : α) (t : ℝ)
    (ht : ε ≤ t) (ht' : t ≤ S.ℓ a-ε)
    (ha : (a,-t) ∈ T.toHull.1) :
    project S ε T = cellProject S ε hβ hprim
      ⟨.inl a,unit ((t-ε)/(S.ℓ a-2*ε))⟩ := by
  have hd : 0 < S.ℓ a-2*ε := by linarith [hsmall a]
  have hu : (t-ε)/(S.ℓ a-2*ε) ∈ I := by
    constructor
    · exact div_nonneg (by linarith) hd.le
    · exact (div_le_iff₀ hd).mpr (by linarith)
  have hcoord : tileParam S ε a (unit ((t-ε)/(S.ℓ a-2*ε)) : I) = t := by
    change ε+(S.ℓ a-2*ε)*clamp ((t-ε)/(S.ℓ a-2*ε))=t
    rw [clamp_of_unit hu]
    have hh := div_mul_cancel₀ (t-ε) hd.ne'
    linarith [mul_comm (S.ℓ a-2*ε) ((t-ε)/(S.ℓ a-2*ε))]
  change project S ε T = project S ε (cellHull S ε hβ hprim _)
  rw [project_eq_patch,cell_patch S ε hε hsmall hβ hprim]
  simp only [normalKey,keyPatch]
  rw [hcoord]
  exact tile_patch hε ht ht' ha

/- In the open flap the two placed labels and cut fix the quotient point.
    Boundary points are deliberately treated as tile endpoints instead. -/
include hε hsmall in
theorem project_flap_coordinate (T : LocalHull S) (p : ↥(ofSubst S).L) (t : ℝ)
    (ht : -ε < t) (ht' : t < ε)
    (hb : (p.1.1,-t-S.ℓ p.1.1) ∈ T.toHull.1)
    (ha : (p.1.2,-t) ∈ T.toHull.1) :
    project S ε T = cellProject S ε hβ hprim
      ⟨.inr p,unit ((t+ε)/(2*ε))⟩ := by
  have hd : 0 < 2*ε := by linarith
  have h0 : 0 < (t+ε)/(2*ε) := div_pos (by linarith) hd
  have h1 : (t+ε)/(2*ε) < 1 := (div_lt_iff₀ hd).mpr (by linarith)
  have hu : (t+ε)/(2*ε) ∈ I := ⟨h0.le,h1.le⟩
  have hcl : clamp ((t+ε)/(2*ε)) = (t+ε)/(2*ε) := clamp_of_unit hu
  have hcoord : seamParam ε (unit ((t+ε)/(2*ε)) : I) = t := by
    change -ε+2*ε*clamp ((t+ε)/(2*ε))=t
    rw [hcl]
    have hh := div_mul_cancel₀ (t+ε) hd.ne'
    linarith [mul_comm (2*ε) ((t+ε)/(2*ε))]
  change project S ε T = project S ε (cellHull S ε hβ hprim _)
  rw [project_eq_patch,cell_patch S ε hε hsmall hβ hprim]
  have hne0 : ((unit ((t+ε)/(2*ε)) : I) : ℝ) ≠ 0 := by
    change clamp ((t+ε)/(2*ε)) ≠ 0
    rw [hcl]
    exact h0.ne'
  have hne1 : ((unit ((t+ε)/(2*ε)) : I) : ℝ) ≠ 1 := by
    change clamp ((t+ε)/(2*ε)) ≠ 1
    rw [hcl]
    exact h1.ne
  simp only [normalKey,hne0,hne1,if_false,keyPatch]
  rw [hcoord]
  exact seam_patch hε hsmall ht ht' hb ha

/- The literal child list embeds in the inflated actual tile anchor.
    This is ordered placement, with its actual real start offset. -/
theorem inflated_tile_child (a b : α) (p : ℝ) (r : I)
    (hp : (b,p) ∈ S.place (S.σ a) 0) :
    (b,p-S.β*tileParam S ε a r) ∈
      (PeriodicPartnerLocalTopology.inflate S
        (cellHull S ε hβ hprim ⟨.inl a,r⟩)).toHull.1 := by
  let t := tileParam S ε a r
  let T := cellHull S ε hβ hprim ⟨.inl a,r⟩
  have ha : (a,-t) ∈ T.toHull.1 := by
    change (a,-t+t) ∈ (tileAnchor S hβ hprim a).1
    simpa using tileAnchor_mem S hβ hprim a
  change ∃ q ∈ T.toHull.1, (b,p-S.β*t) ∈ S.place (S.σ q.1) (S.β*q.2)
  refine ⟨(a,-t),ha,?_⟩
  rw [mul_neg,← zero_add (-(S.β*t)),S.place_add]
  exact List.mem_map.mpr ⟨(b,p),hp,by simp [sub_eq_add_neg]⟩

/- Compression on an arbitrary actual tile-core point. -/
include hsmall in
theorem deform_project_tile (T : LocalHull S) (a : α) (t : ℝ)
    (ht : ε ≤ t) (ht' : t ≤ S.ℓ a-ε) (ha : (a,-t) ∈ T.toHull.1) :
    deform S ε (S.β*ε) hε (by nlinarith [hε,hβ]) hcompressed hβ hprim i1
      (project S ε T) =
    cellProject S ε hβ hprim ⟨.inl a,unit ((t-S.β*ε)/(S.ℓ a-2*(S.β*ε)))⟩ := by
  have hq := project_tile_coordinate S ε hε hsmall hβ hprim T a t ht ht' ha
  have hd : 0 < S.ℓ a-2*ε := by linarith [hsmall a]
  have hu : (t-ε)/(S.ℓ a-2*ε) ∈ I := ⟨div_nonneg (by linarith) hd.le,
    (div_le_iff₀ hd).mpr (by linarith)⟩
  have hc : tileParam S ε a (unit ((t-ε)/(S.ℓ a-2*ε)) : I) = t := by
    change ε+(S.ℓ a-2*ε)*clamp ((t-ε)/(S.ℓ a-2*ε))=t
    rw [clamp_of_unit hu]
    have hh := div_mul_cancel₀ (t-ε) hd.ne'
    linarith [mul_comm (S.ℓ a-2*ε) ((t-ε)/(S.ℓ a-2*ε))]
  rw [hq,deform_on_cell]
  congr 1
  change deformCell S ε (S.β*ε) i1
      ⟨.inl a,unit ((t-ε)/(S.ℓ a-2*ε))⟩ =
    ⟨.inl a,unit ((t-S.β*ε)/(S.ℓ a-2*(S.β*ε)))⟩
  change tileParam S ε a (clamp ((t-ε)/(S.ℓ a-2*ε)))=t at hc
  simp [deformCell,mixedR,i1,hc,compressedR,unit]

/- The compressed trace on any child core is the actual target tile
    chart evaluated at the clipped ramp. -/
include hsmall in
theorem compressed_tile_child (a b : α) (p : ℝ) (r : I)
    (hp : (b,p) ∈ S.place (S.σ a) 0)
    (ht : ε ≤ S.β*tileParam S ε a r-p)
    (ht' : S.β*tileParam S ε a r-p ≤ S.ℓ b-ε) :
    compressedBond S ε hε hβ hprim hcompressed (cellProject S ε hβ hprim ⟨.inl a,r⟩) =
      cellProject S ε hβ hprim
        ⟨.inl b,unit ((S.β*tileParam S ε a r-p-S.β*ε)/(S.ℓ b-2*(S.β*ε)))⟩ := by
  let t := S.β*tileParam S ε a r-p
  let U := PeriodicPartnerLocalTopology.inflate S (cellHull S ε hβ hprim ⟨.inl a,r⟩)
  have hb : (b,-t) ∈ U.toHull.1 := by
    convert inflated_tile_child S ε hβ hprim a b p r hp using 2 <;> dsimp [t] <;> ring
  unfold compressedBond cellularBond
  rw [show cellProject S ε hβ hprim ⟨.inl a,r⟩ =
    project S ε (cellHull S ε hβ hprim ⟨.inl a,r⟩) from rfl,bond_project]
  exact deform_project_tile S ε hε hsmall hβ hprim hcompressed U b t ht ht' hb

/- The compressed trace on a genuine internal seam is the target flap
    (compression fixes flaps), not a guessed endpoint-compatible path. -/
include hsmall in
theorem compressed_tile_flap (a : α) (p : ↥(ofSubst S).L) (q : ℝ) (r : I)
    (hb : (p.1.1,q-S.ℓ p.1.1) ∈ S.place (S.σ a) 0)
    (ha : (p.1.2,q) ∈ S.place (S.σ a) 0)
    (ht : -ε < S.β*tileParam S ε a r-q)
    (ht' : S.β*tileParam S ε a r-q < ε) :
    compressedBond S ε hε hβ hprim hcompressed (cellProject S ε hβ hprim ⟨.inl a,r⟩) =
      cellProject S ε hβ hprim ⟨.inr p,unit ((S.β*tileParam S ε a r-q+ε)/(2*ε))⟩ := by
  let t := S.β*tileParam S ε a r-q
  let U := PeriodicPartnerLocalTopology.inflate S (cellHull S ε hβ hprim ⟨.inl a,r⟩)
  have hleft : (p.1.1,-t-S.ℓ p.1.1) ∈ U.toHull.1 := by
    convert inflated_tile_child S ε hβ hprim a p.1.1 (q-S.ℓ p.1.1) r hb using 2 <;>
      dsimp [t] <;> ring
  have hright : (p.1.2,-t) ∈ U.toHull.1 := by
    convert inflated_tile_child S ε hβ hprim a p.1.2 q r ha using 2 <;> dsimp [t] <;> ring
  have hq := project_flap_coordinate S ε hε hsmall hβ hprim U p t ht ht' hleft hright
  unfold compressedBond cellularBond
  rw [show cellProject S ε hβ hprim ⟨.inl a,r⟩ =
    project S ε (cellHull S ε hβ hprim ⟨.inl a,r⟩) from rfl,
    bond_project,hq,deform_on_cell]
  rfl

/- The actual two children at an inflated source flap, with the literal
    last/first labels supplied by the same substitution word. -/
theorem inflated_flap_children (p : ↥(ofSubst S).L) (r : I) :
    let t := S.β*seamParam ε r
    let b := (ofSubst S).last p.1.1
    let a := (ofSubst S).first p.1.2
    let U := PeriodicPartnerLocalTopology.inflate S (cellHull S ε hβ hprim ⟨.inr p,r⟩)
    (b,-t-S.ℓ b) ∈ U.toHull.1 ∧ (a,-t) ∈ U.toHull.1 := by
  let t := seamParam ε r
  let T := cellHull S ε hβ hprim ⟨Sum.inr p,r⟩
  have hanc := seamAnchor_mem S hβ hprim p
  have hb : (p.1.1,-t-S.ℓ p.1.1) ∈ T.toHull.1 := by
    change (p.1.1,-t-S.ℓ p.1.1+t) ∈ (seamAnchor S hβ hprim p).1
    convert hanc.1 using 2 <;> ring
  have ha : (p.1.2,-t) ∈ T.toHull.1 := by
    change (p.1.2,-t+t) ∈ (seamAnchor S hβ hprim p).1
    simpa using hanc.2
  have hchildb : (S.lastLetter p.1.1,-(S.β*t)-S.ℓ (S.lastLetter p.1.1)) ∈
      (PeriodicPartnerLocalTopology.inflate S T).toHull.1 := by
    refine ⟨_,hb,?_⟩
    have h := S.place_last (S.ne_nil p.1.1) (S.β*(-t-S.ℓ p.1.1))
    rw [S.eigen] at h
    convert h using 2
    · rfl
    · simp only [LengthSubst.lastLetter]; ring
  have hchilda : (S.firstLetter p.1.2,-(S.β*t)) ∈
      (PeriodicPartnerLocalTopology.inflate S T).toHull.1 := by
    refine ⟨_,ha,?_⟩
    simpa only [mul_neg, Psc.PeriodicPartnerFixedPointHull.firstLetter,
      Psc.PeriodicPartnerHull.LengthSubst.firstLetter] using
      place_head S (S.ne_nil p.1.2) (S.β*(-t))
  exact ⟨hchildb,hchilda⟩

noncomputable def imageFlap (p : ↥(ofSubst S).L) : ↥(ofSubst S).L :=
  ⟨((ofSubst S).last p.1.1,(ofSubst S).first p.1.2),(ofSubst S).flap p.1 p.2⟩

/- Central interval of a source flap: the actual target flap is traversed
    once, from left to right. -/
include hsmall in
theorem compressed_flap_middle (p : ↥(ofSubst S).L) (r : I)
    (ht : -ε < S.β*seamParam ε r) (ht' : S.β*seamParam ε r < ε) :
    compressedBond S ε hε hβ hprim hcompressed (cellProject S ε hβ hprim ⟨.inr p,r⟩) =
      cellProject S ε hβ hprim ⟨.inr (imageFlap S p),unit ((S.β*seamParam ε r+ε)/(2*ε))⟩ := by
  let U := PeriodicPartnerLocalTopology.inflate S (cellHull S ε hβ hprim ⟨.inr p,r⟩)
  have h := inflated_flap_children S ε hβ hprim p r
  have hq := project_flap_coordinate S ε hε hsmall hβ hprim U (imageFlap S p)
    (S.β*seamParam ε r) ht ht' h.1 h.2
  unfold compressedBond cellularBond
  rw [show cellProject S ε hβ hprim ⟨.inr p,r⟩ =
    project S ε (cellHull S ε hβ hprim ⟨.inr p,r⟩) from rfl,
    bond_project,hq,deform_on_cell]
  rfl

/- The portion before the target flap is a constant pause at the right
    endpoint of the last child tile, not an additional edge traversal. -/
include hsmall in
theorem compressed_flap_left_pause (p : ↥(ofSubst S).L) (r : I)
    (ht : S.β*seamParam ε r ≤ -ε) :
    compressedBond S ε hε hβ hprim hcompressed (cellProject S ε hβ hprim ⟨.inr p,r⟩) =
      cellProject S ε hβ hprim ⟨.inl ((ofSubst S).last p.1.1),i1⟩ := by
  let b := (ofSubst S).last p.1.1
  let t := S.β*seamParam ε r
  let U := PeriodicPartnerLocalTopology.inflate S (cellHull S ε hβ hprim ⟨.inr p,r⟩)
  have h := inflated_flap_children S ε hβ hprim p r
  have hb : (b,-(t+S.ℓ b)) ∈ U.toHull.1 := by
    convert h.1 using 2 <;> dsimp [b,t] <;> ring
  have hlow : -(S.β*ε) ≤ t := by
    dsimp [t]
    nlinarith [H4InflatedCells.seamParameter_bounds ε hε r,S.β_pos]
  have hleft : ε ≤ t+S.ℓ b := by nlinarith [hcompressed b,hβ,hε]
  have hright : t+S.ℓ b ≤ S.ℓ b-ε := by dsimp [t]; linarith
  unfold compressedBond cellularBond
  rw [show cellProject S ε hβ hprim ⟨.inr p,r⟩ =
    project S ε (cellHull S ε hβ hprim ⟨.inr p,r⟩) from rfl,bond_project,
    deform_project_tile S ε hε hsmall hβ hprim hcompressed U b (t+S.ℓ b) hleft hright hb]
  have hden : 0 < S.ℓ b-2*(S.β*ε) := by linarith [hcompressed b]
  have hcl := clamp_one ((le_div_iff₀ hden).mpr
    (show 1*(S.ℓ b-2*(S.β*ε)) ≤ t+S.ℓ b-S.β*ε by linarith))
  congr 1
  congr 1
  exact Subtype.ext hcl

/- The portion after the target flap is a constant pause at the left
    endpoint of the first child tile. -/
include hsmall in
theorem compressed_flap_right_pause (p : ↥(ofSubst S).L) (r : I)
    (ht : ε ≤ S.β*seamParam ε r) :
    compressedBond S ε hε hβ hprim hcompressed (cellProject S ε hβ hprim ⟨.inr p,r⟩) =
      cellProject S ε hβ hprim ⟨.inl ((ofSubst S).first p.1.2),i0⟩ := by
  let a := (ofSubst S).first p.1.2
  let t := S.β*seamParam ε r
  let U := PeriodicPartnerLocalTopology.inflate S (cellHull S ε hβ hprim ⟨.inr p,r⟩)
  have h := inflated_flap_children S ε hβ hprim p r
  have hhigh : t ≤ S.β*ε := by
    dsimp [t]
    nlinarith [H4InflatedCells.seamParameter_bounds ε hε r,S.β_pos]
  have hright : t ≤ S.ℓ a-ε := by nlinarith [hcompressed a,hβ,hε]
  unfold compressedBond cellularBond
  rw [show cellProject S ε hβ hprim ⟨.inr p,r⟩ =
    project S ε (cellHull S ε hβ hprim ⟨.inr p,r⟩) from rfl,bond_project,
    deform_project_tile S ε hε hsmall hβ hprim hcompressed U a t ht hright h.2]
  have hden : 0 < S.ℓ a-2*(S.β*ε) := by linarith [hcompressed a]
  have hcl := clamp_zero (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hhigh) hden.le)
  congr 1
  congr 1
  exact Subtype.ext hcl

end Psc.H4LocalTrace
