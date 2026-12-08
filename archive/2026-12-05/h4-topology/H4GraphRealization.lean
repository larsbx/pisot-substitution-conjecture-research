/- H4 candidate: the finite labelled interval graph is exactly the open
   collar quotient of the ordinary hull, including collar endpoints. -/
import H4CollarHull

set_option autoImplicit false

namespace Psc.H4GraphRealization
open Function Set Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerFixedPointHull
open Psc.BDCohomology Psc.H4CollarHull

variable {α : Type*} {S : LengthSubst α}

def collarPatch (S : LengthSubst α) (ε : ℝ) (T : S.Hull) : Set (α × ℝ) :=
  {p ∈ T.1 | (S.supp p ∩ Ioo (-ε) ε).Nonempty}

theorem project_eq_patch {ε : ℝ} {T U : LocalHull S} :
    project S ε T = project S ε U ↔ collarPatch S ε T.toHull = collarPatch S ε U.toHull := by
  rw [project_eq_iff]
  constructor
  · intro h
    ext p
    exact ⟨fun hp => ⟨(h p hp.2).mp hp.1,hp.2⟩, fun hp => ⟨(h p hp.2).mpr hp.1,hp.2⟩⟩
  · intro h p hp
    have he := Set.ext_iff.mp h p
    change (p ∈ T.toHull.1 ∧ (S.supp p ∩ Ioo (-ε) ε).Nonempty) ↔
      (p ∈ U.toHull.1 ∧ (S.supp p ∩ Ioo (-ε) ε).Nonempty) at he
    simpa only [hp,and_true] using he

/-- A placed family covering the collar and meeting it is its entire patch. -/
theorem patch_of_cover {ε : ℝ} {T : S.Hull} {P : Set (α × ℝ)}
    (hP : P ⊆ T.1) (hmeet : ∀ p ∈ P, (S.supp p ∩ Ioo (-ε) ε).Nonempty)
    (hcov : ∀ z ∈ Ioo (-ε) ε, ∃ p ∈ P, z ∈ S.supp p) : collarPatch S ε T = P := by
  ext p
  constructor
  · rintro ⟨hp,⟨z,hzp,hzw⟩⟩
    obtain ⟨q,hq,hzq⟩ := hcov z hzw
    have he := (T.2.1 z).unique ⟨hp,hzp⟩ ⟨hP hq,hzq⟩
    exact he ▸ hq
  · intro hp
    exact ⟨hP hp,hmeet p hp⟩

theorem tile_patch {ε t : ℝ} (hε : 0 < ε) {T : S.Hull} {a : α}
    (ht : ε ≤ t) (ht' : t ≤ S.ℓ a - ε) (ha : (a,-t) ∈ T.1) :
    collarPatch S ε T = {(a,-t)} := by
  apply patch_of_cover (singleton_subset_iff.mpr ha)
  · intro p hp
    rw [mem_singleton_iff.mp hp]
    exact ⟨0,⟨by dsimp; linarith,by dsimp; linarith⟩,by constructor <;> linarith⟩
  · intro z hz
    exact ⟨(a,-t),rfl,⟨by dsimp; linarith [hz.1],by dsimp; linarith [hz.2]⟩⟩

theorem seam_patch {ε t : ℝ} (hε : 0 < ε) (hsmall : ∀ a : α, 2*ε < S.ℓ a)
    {T : S.Hull} {b a : α} (ht : -ε < t) (ht' : t < ε)
    (hb : (b,-t-S.ℓ b) ∈ T.1) (ha : (a,-t) ∈ T.1) :
    collarPatch S ε T = {(b,-t-S.ℓ b),(a,-t)} := by
  apply patch_of_cover (pair_subset hb ha)
  · intro p hp
    rcases mem_insert_iff.mp hp with h | h
    · subst p
      refine ⟨(-ε-t)/2,⟨?_,?_⟩,?_⟩
      · dsimp; linarith [hsmall b]
      · dsimp; linarith
      · constructor <;> linarith
    · rw [mem_singleton_iff.mp h]
      exact ⟨-t,⟨le_rfl,by dsimp; linarith [S.ℓ_pos a]⟩,by constructor <;> linarith⟩
  · intro z hz
    by_cases h : z < -t
    · exact ⟨(b,-t-S.ℓ b),by simp,⟨by dsimp; linarith [hsmall b,hz.1],by dsimp; linarith⟩⟩
    · exact ⟨(a,-t),by simp,⟨by dsimp; linarith,by dsimp; linarith [hsmall a,hz.2]⟩⟩

/-- A key remembers the actual coordinate along a tile (inclusive ends),
or an open seam coordinate and its two labels. -/
abbrev Key (α : Type*) := (α × ℝ) ⊕ ((α × α) × ℝ)

def keyPatch (S : LengthSubst α) : Key α → Set (α × ℝ)
  | .inl (a,t) => {(a,-t)}
  | .inr ((b,a),t) => {(b,-t-S.ℓ b),(a,-t)}

/-- Two ordered seam tiles are determined by their placed patch; in particular
an apparent reversal cannot be hidden by treating the patch as a set. -/
theorem keyPatch_injective (S : LengthSubst α) : Injective (keyPatch S) := by
  rintro (⟨a,t⟩ | ⟨⟨b,a⟩,t⟩) (⟨a',t'⟩ | ⟨⟨b',a'⟩,t'⟩) h
  · simp only [keyPatch,singleton_eq_singleton_iff,Prod.mk.injEq,neg_inj] at h
    rcases h with ⟨rfl,rfl⟩; rfl
  · have h₁ : (b',-t'-S.ℓ b') ∈ keyPatch S (.inl (a,t)) := h ▸ (by simp [keyPatch])
    have h₂ : (a',-t') ∈ keyPatch S (.inl (a,t)) := h ▸ (by simp [keyPatch])
    simp only [keyPatch,mem_singleton_iff,Prod.mk.injEq] at h₁ h₂
    exfalso; linarith [h₁.2,h₂.2,S.ℓ_pos b']
  · have h₁ : (b,-t-S.ℓ b) ∈ keyPatch S (.inl (a',t')) := h ▸ (by simp [keyPatch])
    have h₂ : (a,-t) ∈ keyPatch S (.inl (a',t')) := h ▸ (by simp [keyPatch])
    simp only [keyPatch,mem_singleton_iff,Prod.mk.injEq] at h₁ h₂
    exfalso; linarith [h₁.2,h₂.2,S.ℓ_pos b]
  · simp only [keyPatch,pair_eq_pair_iff,Prod.mk.injEq] at h
    rcases h with ⟨⟨hb,_⟩,⟨ha,ht⟩⟩ | ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩
    · have he : t = t' := by linarith
      subst b'; subst a'; subst t'; rfl
    · exfalso; linarith [S.ℓ_pos b,S.ℓ_pos b']

variable [Fintype α] [DecidableEq α] [Nonempty α]
variable (S : LengthSubst α) (ε : ℝ)

abbrev Edge := BDEdge (ofSubst S)
abbrev Cell := Σ _ : Edge S, Icc (0 : ℝ) 1

def tileParam (a : α) (r : ℝ) : ℝ := ε + (S.ℓ a - 2*ε)*r
def seamParam (r : ℝ) : ℝ := -ε + 2*ε*r

/-- The gluing is exactly the two endpoint identifications of the BD graph.
An endpoint of a flap is represented by the matching endpoint of its tile.
All other coordinates retain their edge identity. -/
noncomputable def normalKey (c : Cell S) : Key α := by
  classical
  exact match c.1 with
  | .inl a => .inl (a,tileParam S ε a c.2)
  | .inr p =>
    if (c.2 : ℝ) = 0 then .inl (p.1.1,S.ℓ p.1.1-ε)
    else if (c.2 : ℝ) = 1 then .inl (p.1.2,ε)
    else .inr (p.1,seamParam ε c.2)

abbrev Graph (S : LengthSubst α) (ε : ℝ) := Quotient (Setoid.ker (normalKey S ε))

variable (hε : 0 < ε) (hsmall : ∀ a : α, 2*ε < S.ℓ a)
variable (hβ : 1 < S.β) {e : ℕ} (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)

noncomputable def tileAnchor (a : α) : S.Hull := (tile_realized S hβ hprim a).choose

theorem tileAnchor_mem (a : α) : (a,0) ∈ (tileAnchor S hβ hprim a).1 :=
  (tile_realized S hβ hprim a).choose_spec

noncomputable def seamAnchor (p : ↥(ofSubst S).L) : S.Hull :=
  (seam_realized S hβ hprim p.property).choose

theorem seamAnchor_mem (p : ↥(ofSubst S).L) :
    (p.1.1,-S.ℓ p.1.1) ∈ (seamAnchor S hβ hprim p).1 ∧
      (p.1.2,0) ∈ (seamAnchor S hβ hprim p).1 :=
  (seam_realized S hβ hprim p.property).choose_spec

noncomputable def cellHull (c : Cell S) : LocalHull S :=
  match c.1 with
  | .inl a => PeriodicPartnerLocalTopology.translate S (tileParam S ε a c.2)
    ⟨tileAnchor S hβ hprim a⟩
  | .inr p => PeriodicPartnerLocalTopology.translate S (seamParam ε c.2)
    ⟨seamAnchor S hβ hprim p⟩

noncomputable def cellProject (c : Cell S) : Collar S ε :=
  project S ε (cellHull S ε hβ hprim c)

theorem cellProject_continuous : Continuous (cellProject S ε hβ hprim) := by
  unfold cellProject
  apply (project_continuous S ε).comp
  apply continuous_sigma
  intro edge
  cases edge with
  | inl a =>
    change Continuous (fun r : Icc (0:ℝ) 1 => PeriodicPartnerLocalTopology.translate S
      (tileParam S ε a r) ⟨tileAnchor S hβ hprim a⟩)
    have ht : Continuous (fun r : Icc (0:ℝ) 1 => tileParam S ε a r) := by
      unfold tileParam; fun_prop
    exact (continuous_translate S).comp (ht.prodMk
      (continuous_const : Continuous (fun _ : Icc (0:ℝ) 1 => ⟨tileAnchor S hβ hprim a⟩)))
  | inr p =>
    change Continuous (fun r : Icc (0:ℝ) 1 => PeriodicPartnerLocalTopology.translate S
      (seamParam ε r) ⟨seamAnchor S hβ hprim p⟩)
    have ht : Continuous (fun r : Icc (0:ℝ) 1 => seamParam ε r) := by
      unfold seamParam; fun_prop
    exact (continuous_translate S).comp (ht.prodMk
      (continuous_const : Continuous (fun _ : Icc (0:ℝ) 1 => ⟨seamAnchor S hβ hprim p⟩)))

include hε hsmall in
theorem cell_patch (c : Cell S) :
    collarPatch S ε (cellHull S ε hβ hprim c).toHull = keyPatch S (normalKey S ε c) := by
  classical
  rcases c with ⟨(a|p),r⟩
  · let t := tileParam S ε a r
    have ht : ε ≤ t := by dsimp [t,tileParam]; nlinarith [r.2.1,hsmall a]
    have ht' : t ≤ S.ℓ a - ε := by
      dsimp [t,tileParam]; nlinarith [r.2.2,hsmall a,mul_nonneg (sub_nonneg.mpr r.2.2)
        (sub_nonneg.mpr (hsmall a).le)]
    have ha : (a,-t) ∈ (cellHull S ε hβ hprim ⟨.inl a,r⟩).toHull.1 := by
      change (a,-t+t) ∈ (tileAnchor S hβ hprim a).1
      simpa using tileAnchor_mem S hβ hprim a
    exact tile_patch hε ht ht' ha
  · let t := seamParam ε r
    have h := seamAnchor_mem S hβ hprim p
    have hb : (p.1.1,-t-S.ℓ p.1.1) ∈ (cellHull S ε hβ hprim ⟨.inr p,r⟩).toHull.1 := by
      change (p.1.1,-t-S.ℓ p.1.1+t) ∈ (seamAnchor S hβ hprim p).1
      convert h.1 using 2 <;> ring
    have ha : (p.1.2,-t) ∈ (cellHull S ε hβ hprim ⟨.inr p,r⟩).toHull.1 := by
      change (p.1.2,-t+t) ∈ (seamAnchor S hβ hprim p).1
      simpa using h.2
    by_cases h0 : (r : ℝ) = 0
    · have ht : t = -ε := by simp [t,seamParam,h0]
      have hb' : (p.1.1,-(S.ℓ p.1.1-ε)) ∈ (cellHull S ε hβ hprim ⟨.inr p,r⟩).toHull.1 := by
        rw [ht] at hb; convert hb using 2 <;> ring
      have hpatch := tile_patch hε (show ε ≤ S.ℓ p.1.1-ε by linarith [hsmall p.1.1]) le_rfl hb'
      simpa [normalKey,keyPatch,h0] using hpatch
    · by_cases h1 : (r : ℝ) = 1
      · have ht : t = ε := by simp [t,seamParam,h1]; ring
        have ha' : (p.1.2,-ε) ∈ (cellHull S ε hβ hprim ⟨.inr p,r⟩).toHull.1 := by rwa [ht] at ha
        have hpatch := tile_patch hε le_rfl (show ε ≤ S.ℓ p.1.2-ε by linarith [hsmall p.1.2]) ha'
        simpa [normalKey,keyPatch,h0,h1] using hpatch
      · have hr0 : 0 < (r : ℝ) := lt_of_le_of_ne r.2.1 (Ne.symm h0)
        have hr1 : (r : ℝ) < 1 := lt_of_le_of_ne r.2.2 h1
        have hlt : -ε < t := by dsimp [t,seamParam]; nlinarith [mul_pos hε hr0]
        have hgt : t < ε := by dsimp [t,seamParam]; nlinarith [mul_pos hε (sub_pos.mpr hr1)]
        simpa [normalKey,keyPatch,h0,h1,t] using seam_patch hε hsmall hlt hgt hb ha

include hε hsmall in
theorem cell_fibre_iff (c d : Cell S) :
    cellProject S ε hβ hprim c = cellProject S ε hβ hprim d ↔
      normalKey S ε c = normalKey S ε d := by
  unfold cellProject
  rw [project_eq_patch,cell_patch S ε hε hsmall hβ hprim,cell_patch S ε hε hsmall hβ hprim]
  exact ⟨fun h => keyPatch_injective S h,congrArg (keyPatch S)⟩

include hε hsmall in
theorem cellProject_surjective : Surjective (cellProject S ε hβ hprim) := by
  intro z
  obtain ⟨T,rfl⟩ := project_surjective S ε z
  obtain ⟨⟨a,x⟩,⟨ha,hx⟩,_⟩ := T.toHull.2.1 0
  have hx0 : x ≤ 0 := hx.1
  have hxend : 0 < x + S.ℓ a := hx.2
  let t := -x
  by_cases ht : ε ≤ t ∧ t ≤ S.ℓ a - ε
  · let r := (t-ε)/(S.ℓ a-2*ε)
    have hd : 0 < S.ℓ a-2*ε := by linarith [hsmall a]
    have hr : r ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le,
      (div_le_iff₀ hd).mpr (by linarith [ht.2])⟩
    let c : Cell S := ⟨.inl a,⟨r,hr⟩⟩
    have hparam : tileParam S ε a r = t := by
      dsimp [tileParam,r]
      rw [mul_comm (S.ℓ a-2*ε), div_mul_cancel₀ _ hd.ne']
      ring
    refine ⟨c,?_⟩
    unfold cellProject
    rw [project_eq_patch,cell_patch S ε hε hsmall hβ hprim]
    simpa [c,normalKey,keyPatch,hparam,t] using (tile_patch hε ht.1 ht.2 (by simpa [t] using ha)).symm
  · have hseam : ∃ (b a' : α) (v : ℝ), (b,a') ∈ legalSeams S ∧
        -ε < v ∧ v < ε ∧ (b,-v-S.ℓ b) ∈ T.toHull.1 ∧ (a',-v) ∈ T.toHull.1 := by
      by_cases hleft : t < ε
      · obtain ⟨b,hb⟩ := endsAt_of_startsAt_finite (T := T.toHull) (y := x) (b := a) ha
        have hlegal : (b,a) ∈ legalSeams S := by
          apply mem_legalSeams_of_origin S (T := LengthSubst.translate x T.toHull)
          · change (b,-S.ℓ b+x) ∈ T.toHull.1
            change (b,x-S.ℓ b) ∈ T.toHull.1 at hb
            convert hb using 2 <;> ring
          · change (a,0+x) ∈ T.toHull.1
            simpa using ha
        exact ⟨b,a,t,hlegal,by dsimp [t]; linarith, hleft,by simpa [t,EndsAt] using hb,
          by simpa [t] using ha⟩
      · have hright : S.ℓ a - ε < t := by by_contra! hn; exact ht ⟨le_of_not_gt hleft,hn⟩
        let y := x + S.ℓ a
        have hend : EndsAt T.toHull y a := by
          unfold EndsAt; convert ha using 2; dsimp [y]; ring
        obtain ⟨b,hb⟩ := startsAt_of_endsAt (T := T.toHull) (y := y) (b := a) hend
        have hlegal : (a,b) ∈ legalSeams S := by
          apply mem_legalSeams_of_origin S (T := LengthSubst.translate y T.toHull)
          · change (a,-S.ℓ a+y) ∈ T.toHull.1
            convert ha using 2 <;> dsimp [y] <;> ring
          · change (b,0+y) ∈ T.toHull.1
            change (b,y) ∈ T.toHull.1 at hb
            simpa using hb
        refine ⟨a,b,-y,hlegal,by dsimp [y,t] at *; linarith,by dsimp [y]; linarith,
          ?_,by simpa only [neg_neg] using (show (b,y) ∈ T.toHull.1 from hb)⟩
        convert ha using 2; dsimp [y]; ring
    obtain ⟨b,a',v,hlegal,hv,hv',hb,ha'⟩ := hseam
    let r := (v+ε)/(2*ε)
    have hd : 0 < 2*ε := by linarith
    have hr0 : 0 < r := div_pos (by linarith) hd
    have hr1 : r < 1 := (div_lt_iff₀ hd).mpr (by linarith)
    let c : Cell S := ⟨.inr ⟨(b,a'),hlegal⟩,⟨r,hr0.le,hr1.le⟩⟩
    have hparam : seamParam ε r = v := by dsimp [seamParam,r]; field_simp; ring
    refine ⟨c,?_⟩
    unfold cellProject
    rw [project_eq_patch,cell_patch S ε hε hsmall hβ hprim]
    simpa [c,normalKey,keyPatch,ne_of_gt hr0,ne_of_lt hr1,hparam] using
      (seam_patch hε hsmall hv hv' hb ha').symm

/-- The map from the source-bound finite graph to the collar quotient. -/
noncomputable def graphToCollar : Graph S ε → Collar S ε :=
  Quotient.lift (cellProject S ε hβ hprim) (fun a b h =>
    (cell_fibre_iff S ε hε hsmall hβ hprim a b).mpr h)

theorem graphToCollar_continuous : Continuous (graphToCollar S ε hε hsmall hβ hprim) :=
  (cellProject_continuous S ε hβ hprim).quotient_lift _

theorem graphToCollar_bijective : Bijective (graphToCollar S ε hε hsmall hβ hprim) := by
  constructor
  · intro a b hab
    obtain ⟨a,rfl⟩ := Quotient.exists_rep a
    obtain ⟨b,rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound ((cell_fibre_iff S ε hε hsmall hβ hprim a b).mp hab)
  · intro x
    obtain ⟨c,hc⟩ := cellProject_surjective S ε hε hsmall hβ hprim x
    exact ⟨Quotient.mk _ c,hc⟩

/-- The collar quotient is the geometric realization of the same tile and
legal-flap graph as `ofSubst S`. No arbitrary extra seams are admitted. -/
noncomputable def graphHomeomorph : Graph S ε ≃ₜ Collar S ε := by
  letI : CompactSpace (Icc (0:ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : CompactSpace (Cell S) := inferInstance
  exact (graphToCollar_continuous S ε hε hsmall hβ hprim).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (graphToCollar_bijective S ε hε hsmall hβ hprim))

end Psc.H4GraphRealization
