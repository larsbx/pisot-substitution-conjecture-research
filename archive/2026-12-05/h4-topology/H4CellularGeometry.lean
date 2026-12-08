/- The geometric collar bonding map is not cellular. This module builds the
   endpoint-fixed collar compression and proves homotopy invariance for its
   composition with actual inflation. -/
import H4CechHomotopy

set_option autoImplicit false

namespace Psc.H4CellularGeometry
open Function Set Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.H4CollarHull Psc.H4GraphRealization
open Psc.BDCohomology Psc.H4Cech Psc.H4Cech.Cover

abbrev I := Icc (0 : ℝ) 1
def i0 : I := ⟨0,by simp⟩
def i1 : I := ⟨1,by simp⟩

def clamp (r : ℝ) : ℝ := max 0 (min 1 r)
theorem clamp_mem (r : ℝ) : clamp r ∈ I := by
  constructor
  · exact le_max_left _ _
  · exact max_le zero_le_one (min_le_left _ _)

theorem clamp_zero {r : ℝ} (hr : r ≤ 0) : clamp r = 0 :=
  max_eq_left (le_trans (min_le_right _ _) hr)

theorem clamp_one {r : ℝ} (hr : 1 ≤ r) : clamp r = 1 := by
  simp [clamp,min_eq_left hr]

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable (S : LengthSubst α) (ε δ : ℝ)
variable (hε : 0 < ε) (hδ : ε ≤ δ) (hsmall : ∀ a : α, 2*δ < S.ℓ a)

noncomputable def compressedR (a : α) (t : ℝ) : ℝ := clamp ((t-δ)/(S.ℓ a-2*δ))

noncomputable def mixedR (a : α) (s r : I) : ℝ := (1-(s:ℝ))*(r:ℝ) + (s:ℝ)*compressedR S δ a (tileParam S ε a r)

theorem mixedR_mem (a : α) (s r : I) : mixedR S ε δ a s r ∈ I := by
  have hs := s.2
  have hr := r.2
  have hc := clamp_mem ((tileParam S ε a r-δ)/(S.ℓ a-2*δ))
  change 0 ≤ compressedR S δ a (tileParam S ε a r) ∧
    compressedR S δ a (tileParam S ε a r) ≤ 1 at hc
  constructor
  · unfold mixedR
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hr.1) (mul_nonneg hs.1 hc.1)
  · unfold mixedR
    have h1 := mul_le_mul_of_nonneg_left hr.2 (sub_nonneg.mpr hs.2)
    have h2 := mul_le_mul_of_nonneg_left hc.2 hs.1
    linarith

/-- Edgewise interpolation from identity to compression. -/
noncomputable def deformCell (s : I) (c : Cell S) : Cell S :=
  match c.1 with
  | .inl a => ⟨.inl a,⟨mixedR S ε δ a s c.2,mixedR_mem S ε δ a s c.2⟩⟩
  | .inr _ => c

noncomputable def keyAction (s : I) : Key α → Key α
  | .inl (a,t) => .inl (a,(1-(s:ℝ))*t + (s:ℝ)*tileParam S ε a (compressedR S δ a t))
  | .inr p => .inr p

include hδ hsmall in
theorem compressed_start (a : α) : compressedR S δ a ε = 0 := by
  apply clamp_zero
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hδ) (by linarith [hsmall a])

include hδ hsmall in
theorem compressed_end (a : α) : compressedR S δ a (S.ℓ a-ε) = 1 := by
  apply clamp_one
  exact (le_div_iff₀ (by linarith [hsmall a])).mpr (by linarith)

include hδ hsmall in
theorem normalKey_deform (s : I) (c : Cell S) :
    normalKey S ε (deformCell S ε δ s c) = keyAction S ε δ s (normalKey S ε c) := by
  classical
  rcases c with ⟨(a|p),r⟩
  · simp only [deformCell,normalKey,keyAction,Sum.inl.injEq,Prod.mk.injEq,true_and]
    unfold mixedR
    set v := compressedR S δ a (tileParam S ε a r)
    unfold tileParam
    ring
  · by_cases hr0 : (r:ℝ) = 0
    · simp [deformCell,normalKey,keyAction,hr0,compressed_end S ε δ hδ hsmall,tileParam]
      ring
    · by_cases hr1 : (r:ℝ) = 1
      · simp [deformCell,normalKey,keyAction,hr0,hr1,compressed_start S ε δ hδ hsmall,tileParam]
        ring
      · simp [deformCell,normalKey,keyAction,hr0,hr1]

theorem deformCell_zero (c : Cell S) : deformCell S ε δ i0 c = c := by
  rcases c with ⟨(a|p),r⟩
  · have he : (⟨mixedR S ε δ a i0 r,mixedR_mem S ε δ a i0 r⟩ : I) = r := by
      apply Subtype.ext
      simp [mixedR,i0]
    change (⟨.inl a,⟨mixedR S ε δ a i0 r,mixedR_mem S ε δ a i0 r⟩⟩ : Cell S) = _
    rw [he]
  · rfl

theorem deformCell_continuous : Continuous (fun q : I × Cell S => deformCell S ε δ q.1 q.2) := by
  let E := (Homeomorph.prodComm I (Cell S)).trans
    (Homeomorph.sigmaProdDistrib (X := fun _ : Edge S => I) : Cell S × I ≃ₜ Σ _ : Edge S, I × I)
  change Continuous ((fun q : Σ _ : Edge S, I × I => deformCell S ε δ q.2.2 ⟨q.1,q.2.1⟩) ∘ E)
  apply Continuous.comp _ E.continuous
  apply continuous_sigma
  intro edge
  cases edge with
  | inl a =>
    change Continuous (fun q : I × I => (⟨.inl a,⟨mixedR S ε δ a q.2 q.1,
      mixedR_mem S ε δ a q.2 q.1⟩⟩ : Cell S))
    apply Continuous.comp continuous_sigmaMk
    apply Continuous.subtype_mk
    unfold mixedR compressedR tileParam clamp
    fun_prop
  | inr p => exact continuous_sigmaMk.comp continuous_fst

variable (hβ : 1 < S.β) {e : ℕ} (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)

include hδ hsmall in
theorem small_ε : ∀ a : α, 2*ε < S.ℓ a := fun a => by linarith [hsmall a]

/-- Descend the edgewise deformation to the actual collar quotient. -/
noncomputable def deform (s : I) (z : Collar S ε) : Collar S ε :=
  cellProject S ε hβ hprim (deformCell S ε δ s
    ((cellProject_surjective S ε hε (small_ε S ε δ hδ hsmall) hβ hprim z).choose))

theorem deform_on_cell (s : I) (c : Cell S) :
    deform S ε δ hε hδ hsmall hβ hprim s (cellProject S ε hβ hprim c) =
      cellProject S ε hβ hprim (deformCell S ε δ s c) := by
  let u := (cellProject_surjective S ε hε (small_ε S ε δ hδ hsmall) hβ hprim
    (cellProject S ε hβ hprim c)).choose
  have hu : cellProject S ε hβ hprim u = cellProject S ε hβ hprim c :=
    (cellProject_surjective S ε hε (small_ε S ε δ hδ hsmall) hβ hprim _).choose_spec
  have he := (cell_fibre_iff S ε hε (small_ε S ε δ hδ hsmall) hβ hprim u c).mp hu
  change cellProject S ε hβ hprim (deformCell S ε δ s u) = _
  apply (cell_fibre_iff S ε hε (small_ε S ε δ hδ hsmall) hβ hprim _ _).mpr
  rw [normalKey_deform S ε δ hδ hsmall,normalKey_deform S ε δ hδ hsmall,he]

theorem deform_continuous : Continuous (fun q : I × Collar S ε =>
    deform S ε δ hε hδ hsmall hβ hprim q.1 q.2) := by
  let cp := cellProject S ε hβ hprim
  let qmap : I × Cell S → I × Collar S ε := Prod.map id cp
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : CompactSpace (Cell S) := inferInstance
  have hcont : Continuous qmap := continuous_id.prodMap (cellProject_continuous S ε hβ hprim)
  have hs : Surjective qmap := Function.Surjective.prodMap surjective_id
    (cellProject_surjective S ε hε (small_ε S ε δ hδ hsmall) hβ hprim)
  apply (IsQuotientMap.of_surjective_continuous hs hcont).continuous_iff.mpr
  have he : (fun q : I × Collar S ε => deform S ε δ hε hδ hsmall hβ hprim q.1 q.2) ∘ qmap =
      (fun q : I × Cell S => cp (deformCell S ε δ q.1 q.2)) := by
    funext q
    exact deform_on_cell S ε δ hε hδ hsmall hβ hprim q.1 q.2
  rw [he]
  exact (cellProject_continuous S ε hβ hprim).comp (deformCell_continuous S ε δ)

theorem deform_zero (z : Collar S ε) : deform S ε δ hε hδ hsmall hβ hprim i0 z = z := by
  obtain ⟨c,rfl⟩ := cellProject_surjective S ε hε (small_ε S ε δ hδ hsmall) hβ hprim z
  rw [deform_on_cell,deformCell_zero]

/-- The cellular replacement (with constant pauses) is obtained by the
endpoint-fixed compression after the geometric bonding map. -/
noncomputable def cellularBond (z : Collar S ε) : Collar S ε :=
  deform S ε δ hε hδ hsmall hβ hprim i1 (bond S hε.le hβ.le z)

theorem cellularBond_continuous : Continuous (cellularBond S ε δ hε hδ hsmall hβ hprim) :=
  (deform_continuous S ε δ hε hδ hsmall hβ hprim).comp
    (continuous_const.prodMk (bond_continuous S hε.le hβ.le))

theorem cellularBond_cech : pullCech (cellularBond S ε δ hε hδ hsmall hβ hprim)
    (cellularBond_continuous S ε δ hε hδ hsmall hβ hprim) =
    pullCech (bond S hε.le hβ.le) (bond_continuous S hε.le hβ.le) := by
  let H (q : I × Collar S ε) := deform S ε δ hε hδ hsmall hβ hprim q.1 (bond S hε.le hβ.le q.2)
  have hH : Continuous H := (deform_continuous S ε δ hε hδ hsmall hβ hprim).comp
    (continuous_fst.prodMk ((bond_continuous S hε.le hβ.le).comp continuous_snd))
  letI : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Icc
  letI : CompactSpace (LocalHull S) := Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  have he : (fun z => H (i0,z)) = bond S hε.le hβ.le := by
    funext z; exact deform_zero S ε δ hε hδ hsmall hβ hprim _
  exact (pullCech_homotopy H hH i0 i1).trans (pullCech_congr _ _ he)

end Psc.H4CellularGeometry
