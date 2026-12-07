import C4PhaseDetectionBinding
import H4GraphRealization

namespace Psc.C4AffineCollarCharts
open Function Set Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.PeriodicPartnerLocalRealization
open Psc.H4CollarHull Psc.H4GraphRealization Psc.BDCohomology
open Psc.C4StackRelation Psc.C4CollarStackLink Psc.C4ChainFibreBinding
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))
variable (ε : ℝ) (hβ : 1<S.β) {e : ℕ}
variable (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)

abbrev Mark (S : LengthSubst (Fin 3)) := BDEdge (ofSubst S)

def lo : Mark S → ℝ
  | .inl _ => ε
  | .inr _ => -ε

def hi : Mark S → ℝ
  | .inl a => S.ℓ a-ε
  | .inr _ => ε

def interval (m : Mark S) := Icc (lo ε m) (hi ε m)

noncomputable def markAnchor (m : Mark S) : LocalHull S :=
  match m with
  | .inl a => ⟨tileAnchor S hβ hprim a⟩
  | .inr p => ⟨seamAnchor S hβ hprim p⟩

noncomputable def markHull (m : Mark S) (t : ℝ) : LocalHull S :=
  PeriodicPartnerLocalTopology.translate S t (markAnchor hβ hprim m)

noncomputable def markProject (m : Mark S) (t : ℝ) : Collar S ε :=
  project S ε (markHull hβ hprim m t)

theorem markProject_continuous (m : Mark S) :
    Continuous (markProject ε hβ hprim m) :=
  (project_continuous S ε).comp ((continuous_translate S).comp
    (continuous_id.prodMk continuous_const))

theorem markHull_tile {a : Fin 3} (t : ℝ) :
    (a,-t) ∈ (markHull hβ hprim (.inl a) t).toHull.1 := by
  change (a,-t+t) ∈ (tileAnchor S hβ hprim a).1
  simpa using tileAnchor_mem S hβ hprim a

theorem markHull_seam (p : ↥(ofSubst S).L) (t : ℝ) :
    (p.1.1,-t-S.ℓ p.1.1) ∈ (markHull hβ hprim (.inr p) t).toHull.1 ∧
    (p.1.2,-t) ∈ (markHull hβ hprim (.inr p) t).toHull.1 := by
  have h := seamAnchor_mem S hβ hprim p
  constructor
  · change (p.1.1,-t-S.ℓ p.1.1+t) ∈ (seamAnchor S hβ hprim p).1
    convert h.1 using 2 <;> ring
  · change (p.1.2,-t+t) ∈ (seamAnchor S hβ hprim p).1
    simpa using h.2

/-- The chart origin is a raw start plus a correction chosen from one
finite set of tile lengths. This also covers both flap endpoints. -/
theorem markOrigin_offset (hε : 0<ε) (hsmall : ∀ a : Fin 3, 2*ε<S.ℓ a)
    (m : Mark S) {t : ℝ} (ht : t∈interval ε m) :
    ∃ k ∈ ({0} : Set ℝ) ∪ range S.ℓ,
      (origin (markHull hβ hprim m t).toHull).2 = -t-k := by
  cases m with
  | inl a =>
    have hta : ε≤t ∧ t≤S.ℓ a-ε := ht
    have h := tileAt_eq (markHull_tile hβ hprim (a:=a) t)
      (show 0∈S.supp (a,-t) from ⟨by dsimp; linarith,by dsimp; linarith⟩)
    refine ⟨0,Or.inl rfl,?_⟩
    change (tileAt _ 0).2=_
    rw [h]
    simp
  | inr p =>
    have hta : -ε≤t ∧ t≤ε := ht
    have h := markHull_seam hβ hprim p t
    by_cases ht0 : 0≤t
    · have he := tileAt_eq h.2 (show 0∈S.supp (p.1.2,-t) from
          ⟨by dsimp; linarith,by dsimp; linarith [hsmall p.1.2]⟩)
      refine ⟨0,Or.inl rfl,?_⟩
      change (tileAt _ 0).2=_
      rw [he]; simp
    · have he := tileAt_eq h.1 (show 0∈S.supp (p.1.1,-t-S.ℓ p.1.1) from
          ⟨by dsimp; linarith [hsmall p.1.1],by dsimp; linarith⟩)
      refine ⟨S.ℓ p.1.1,Or.inr (mem_range_self _),?_⟩
      change (tileAt _ 0).2=_
      rw [he]

/-- Actual projected direct links occur at finitely many physical offsets
across the finite marked cell charts. -/
theorem directLink_offsets (hε : 0<ε) (hsmall : ∀ a : Fin 3, 2*ε<S.ℓ a) :
    ∃ D : Set ℝ, D.Finite ∧ ∀ m n : Mark S, ∀ t∈interval ε m, ∀ s∈interval ε n,
      CollarLink P hR ε (markProject ε hβ hprim m t) (markProject ε hβ hprim n s) →
      s-t∈D := by
  obtain ⟨D₀,hD₀,hgap⟩ := finite_overlap_offsets P hR hβ
  let K : Set ℝ := {0}∪range S.ℓ
  have hK : K.Finite := (finite_singleton _).union (finite_range _)
  let D := image2 (·+·) D₀ (image2 (·-·) K K)
  refine ⟨D,hD₀.image2 _ (hK.image2 _ hK),fun m n t ht s hs h => ?_⟩
  obtain ⟨A,B,hAB,ha,hb⟩ := h
  have ha' := origin_eq_of_positive_agree hε (project_eq_iff.mp ha)
  have hb' := origin_eq_of_positive_agree hε (project_eq_iff.mp hb)
  obtain ⟨k,hk,hkt⟩ := markOrigin_offset ε hβ hprim hε hsmall m ht
  obtain ⟨l,hl,hls⟩ := markOrigin_offset ε hβ hprim hε hsmall n hs
  have hf : torusRealize P hR A.toHull=torusRealize P hR B.toHull :=
    congrArg (fun z : Solenoid S => z.1 0) hAB.1
  have hp := tileAt_spec A.toHull 0
  have hq := tileAt_spec B.toHull 0
  have hd := hgap A.toHull B.toHull (origin A.toHull) (origin B.toHull) hf hp.1 hq.1 ⟨0,hp.2,hq.2⟩
  refine ⟨(origin A.toHull).2-(origin B.toHull).2,hd,k-l,⟨k,hk,l,hl,rfl⟩,?_⟩
  rw [ha',hb',hkt,hls]
  ring

/-- A collar representative at an interior marked point retains precisely
the tiles needed to slide it to any other interior point of the same cell. -/
theorem markProject_slide (hε : 0<ε) (hsmall : ∀ a : Fin 3, 2*ε<S.ℓ a)
    (m : Mark S) {t s : ℝ} (ht : t∈Ioo (lo ε m) (hi ε m))
    (hs : s∈Ioo (lo ε m) (hi ε m)) {A : LocalHull S}
    (hA : project S ε A=markProject ε hβ hprim m t) :
    project S ε (PeriodicPartnerLocalTopology.translate S (s-t) A)=
      markProject ε hβ hprim m s := by
  have hag := project_eq_iff.mp hA
  cases m with
  | inl a =>
    have ht' : ε<t ∧ t<S.ℓ a-ε := ht
    have hs' : ε<s ∧ s<S.ℓ a-ε := hs
    have hm := markHull_tile hβ hprim (a:=a) t
    have hmeet : (S.supp (a,-t)∩Ioo (-ε) ε).Nonempty :=
      ⟨0,⟨by dsimp; linarith,by dsimp; linarith⟩,by constructor <;> linarith⟩
    have ha := (hag _ hmeet).mpr hm
    have hnew : (a,-s)∈(PeriodicPartnerLocalTopology.translate S (s-t) A).toHull.1 := by
      change (a,-s+(s-t))∈A.toHull.1
      convert ha using 2 <;> ring
    apply project_eq_patch.mpr
    rw [tile_patch hε hs'.1.le hs'.2.le hnew,tile_patch hε hs'.1.le hs'.2.le (markHull_tile hβ hprim s)]
  | inr p =>
    have ht' : -ε<t ∧ t<ε := ht
    have hs' : -ε<s ∧ s<ε := hs
    have hm := markHull_seam hβ hprim p t
    have hmeet₁ : (S.supp (p.1.1,-t-S.ℓ p.1.1)∩Ioo (-ε) ε).Nonempty := by
      refine ⟨(-ε-t)/2,⟨?_,?_⟩,?_⟩
      · dsimp; linarith [hsmall p.1.1]
      · dsimp; linarith
      · constructor <;> linarith
    have hmeet₂ : (S.supp (p.1.2,-t)∩Ioo (-ε) ε).Nonempty :=
      ⟨-t,⟨le_rfl,by dsimp; linarith [S.ℓ_pos p.1.2]⟩,by constructor <;> linarith⟩
    have ha := (hag _ hmeet₁).mpr hm.1
    have hb := (hag _ hmeet₂).mpr hm.2
    have hnew₁ : (p.1.1,-s-S.ℓ p.1.1)∈(PeriodicPartnerLocalTopology.translate S (s-t) A).toHull.1 := by
      change (p.1.1,-s-S.ℓ p.1.1+(s-t))∈A.toHull.1
      convert ha using 2 <;> ring
    have hnew₂ : (p.1.2,-s)∈(PeriodicPartnerLocalTopology.translate S (s-t) A).toHull.1 := by
      change (p.1.2,-s+(s-t))∈A.toHull.1
      convert hb using 2 <;> ring
    have htarget := markHull_seam hβ hprim p s
    apply project_eq_patch.mpr
    rw [seam_patch hε hsmall hs'.1 hs'.2 hnew₁ hnew₂,
      seam_patch hε hsmall hs'.1 hs'.2 htarget.1 htarget.2]

theorem directLink_slide (hε : 0<ε) (hsmall : ∀ a : Fin 3, 2*ε<S.ℓ a)
    (m n : Mark S) {t s w : ℝ}
    (ht : t∈Ioo (lo ε m) (hi ε m)) (hs : s∈Ioo (lo ε n) (hi ε n))
    (ht' : t+w∈Ioo (lo ε m) (hi ε m)) (hs' : s+w∈Ioo (lo ε n) (hi ε n))
    (h : CollarLink P hR ε (markProject ε hβ hprim m t) (markProject ε hβ hprim n s)) :
    CollarLink P hR ε (markProject ε hβ hprim m (t+w)) (markProject ε hβ hprim n (s+w)) := by
  obtain ⟨A,B,hAB,ha,hb⟩ := h
  have ha' := markProject_slide ε hβ hprim hε hsmall m ht ht' ha
  have hb' := markProject_slide ε hβ hprim hε hsmall n hs hs' hb
  rw [show t+w-t=w by ring] at ha'
  rw [show s+w-s=w by ring] at hb'
  exact ⟨PeriodicPartnerLocalTopology.translate S w A,PeriodicPartnerLocalTopology.translate S w B,
    stack_translate P hR hβ w hAB,ha',hb'⟩

end Psc.C4AffineCollarCharts
