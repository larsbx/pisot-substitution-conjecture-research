/- Literal whole-tile paths, never fractional raw letters. -/
import C4RawCutBinding
import C4CollaredSpectrum

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Psc.C4WholeTilePaths

open Function Set Matrix Module
open Psc.C4OrientedTrace Psc.C4ActualFlowPaths Psc.C4ActualBondPaths
open Psc.C4AffineGraph Psc.C4AffineCollarCharts Psc.C4AffineSegments Psc.C4AffineSubdivision
open Psc.C4ActualAffineGraph Psc.C4RawCutBinding
open Psc.C4StackBindingEndpoint Psc.C4StackRelation Psc.C4StackInverseLimit
open Psc.C4LengthGrid Psc.C4CommonCutWords Psc.C4ActualEigenphases
open Psc.C4CollaredSpectrum
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.H4CollarHull Psc.H4GraphRealization Psc.BDCohomology
open Psc.H4OpenStars Psc.PeriodicPartnerFixedPointHull

section Traces
variable {V E K : Type*} {s t : E→V} {vp : V→K}
  {cell : E→I→K} {g : ℝ→K}

theorem trace_append {a b c : ℝ} {v w z : V} {p q : List E}
    (hp : Trace s t vp cell g a b v w p)
    (hq : Trace s t vp cell g b c w z q) :
    Trace s t vp cell g a c v z (p++q) := by
  induction hp with
  | nil => exact hq
  | cons edge hab hpar ht ih => exact .cons edge hab hpar (ih hq)

/-- An actual oriented trace is unique from its physical parametrized
path. A nominated first edge or merely equal edge counts are not enough. -/
theorem trace_unique
    (h0 : ∀ e,cell e zeroI=vp (s e))
    (h1 : ∀ e,cell e oneI=vp (t e))
    (hinterior : ∀ e (u:I), 0<(u:ℝ) → (u:ℝ)<1 → cell e u∉range vp)
    (hmid : Injective (fun e=>cell e ⟨(1/2:ℝ),by norm_num⟩))
    {a b : ℝ} {v w : V} {p q : List E}
    (hp : Trace s t vp cell g a b v w p)
    (hq : Trace s t vp cell g a b v w q) : p=q := by
  induction hp generalizing q with
  | nil a v h =>
    cases hq with
    | nil => rfl
    | cons e hlt hpar ht => exact False.elim (not_lt_of_ge ht.order hlt)
  | @cons a b c v path e hab hpar ht ih =>
    cases hq with
    | nil => exact False.elim (not_lt_of_ge ht.order hab)
    | @cons _ d _ _ word f had hpar' ht' =>
      have hbd : b=d := by
        rcases lt_trichotomy b d with hlt|he|hgt
        · let u : ℝ := (b-a)/(d-a)
          have hu : u∈Ioo (0:ℝ) 1 :=
            ⟨div_pos (sub_pos.mpr hab) (sub_pos.mpr had),
              (div_lt_iff₀ (sub_pos.mpr had)).mpr (by linarith)⟩
          have he : a+(d-a)*u=b := by
            dsimp [u]; rw [mul_comm (d-a),div_mul_cancel₀ _ (sub_pos.mpr had).ne']; ring
          have hcell := hpar' ⟨u,hu.1.le,hu.2.le⟩
          rw [he,(ht.ends h0 h1).1] at hcell
          exact False.elim (hinterior f _ hu.1 hu.2 ⟨t e,hcell⟩)
        · exact he
        · let u : ℝ := (d-a)/(b-a)
          have hu : u∈Ioo (0:ℝ) 1 :=
            ⟨div_pos (sub_pos.mpr had) (sub_pos.mpr hab),
              (div_lt_iff₀ (sub_pos.mpr hab)).mpr (by linarith)⟩
          have he : a+(b-a)*u=d := by
            dsimp [u]; rw [mul_comm (b-a),div_mul_cancel₀ _ (sub_pos.mpr hab).ne']; ring
          have hcell := hpar ⟨u,hu.1.le,hu.2.le⟩
          rw [he,(ht'.ends h0 h1).1] at hcell
          exact False.elim (hinterior e _ hu.1 hu.2 ⟨t f,hcell⟩)
      subst d
      have hef : e=f := hmid ((hpar ⟨(1/2:ℝ),by norm_num⟩).symm.trans
        (hpar' ⟨(1/2:ℝ),by norm_num⟩))
      subst f
      exact congrArg (List.cons e) (ih ht')

end Traces

variable {S : LengthSubst (Fin 3)} {P : PisotData S}
  {hR : Bijective (inflateH (S:=S))} {hβ : 1<S.β}
  {k : ℕ} {hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c k}

/-- A legal central tile occurrence includes its actual two neighbors
at the specified physical positions, not two independent seam flags. -/
def Occurs (c : Triple (Fin 3)) (T : LocalHull S) (a : ℝ) : Prop :=
  (c.1,a-S.ℓ c.1)∈T.toHull.1 ∧ (c.2.1,a)∈T.toHull.1 ∧
    (c.2.2,a+S.ℓ c.2.1)∈T.toHull.1

def LegalTriple (S : LengthSubst (Fin 3)) : Set (Triple (Fin 3)) :=
  {c | ∃ (T : LocalHull S) (a : ℝ), Occurs c T a}

theorem left_legal {c : Triple (Fin 3)} {T : LocalHull S} {a : ℝ}
    (h : Occurs c T a) : leftSeam c∈(ofSubst S).L := by
  apply mem_legalSeams_of_origin S (T:=LengthSubst.translate a T.toHull)
  · change (c.1,-S.ℓ c.1+a)∈T.toHull.1
    convert h.1 using 2 <;> ring
  · change (c.2.1,0+a)∈T.toHull.1
    simpa using h.2.1

theorem right_legal {c : Triple (Fin 3)} {T : LocalHull S} {a : ℝ}
    (h : Occurs c T a) : rightSeam c∈(ofSubst S).L := by
  apply mem_legalSeams_of_origin S (T:=LengthSubst.translate (a+S.ℓ c.2.1) T.toHull)
  · change (c.2.1,-S.ℓ c.2.1+(a+S.ℓ c.2.1))∈T.toHull.1
    convert h.2.1 using 2 <;> ring
  · change (c.2.2,0+(a+S.ℓ c.2.1))∈T.toHull.1
    simpa using h.2.2

variable (A : RawCutBinding P hR hβ hprim)

noncomputable abbrev rawFlow := flow P hR A.base.ε
noncomputable abbrev edgeLen := edgeLength P hR A.base.ε hβ hprim

/-- Every raw start is a vertex in the new actual stack subdivision. -/
theorem raw_start_vertex (T : LocalHull S) {a : Fin 3} {x : ℝ}
    (ha : (a,x)∈T.toHull.1) :
    rawFlow A T x ∈ vertices (l:=lo A.base.ε) (r:=hi A.base.ε)
      (F:=A.base.graph.F) (quotientMark P hR A.base.ε hβ hprim) := by
  obtain ⟨b,hb⟩ := endsAt_of_startsAt_finite (T:=T.toHull) (y:=x) (b:=a) ha
  have hlegal : (b,a)∈(ofSubst S).L := by
    apply mem_legalSeams_of_origin S (T:=LengthSubst.translate x T.toHull)
    · change (b,-S.ℓ b+x)∈T.toHull.1
      convert hb using 2 <;> ring
    · change (a,0+x)∈T.toHull.1
      simpa using ha
  let p : ↥(ofSubst S).L := ⟨(b,a),hlegal⟩
  have h := flow_seam P hR A.base.ε hβ hprim A.base.positive A.base.small T p hb ha
    (u:=0) ⟨by linarith [A.base.positive],A.base.positive.le⟩
  rw [add_zero] at h
  rw [h]
  exact A.rawVertices p

/-- For the same three-letter collar, the whole central tile's
physical flow is independent of the choice of actual occurrence. -/
theorem whole_tile_flow_same {c : Triple (Fin 3)} {T U : LocalHull S}
    {x y : ℝ} (hT : Occurs c T x) (hU : Occurs c U y)
    {r : ℝ} (hr : r∈Icc 0 (S.ℓ c.2.1)) :
    rawFlow A T (x+r)=rawFlow A U (y+r) := by
  let ε := A.base.ε
  have hε := A.base.positive
  have hs := A.base.small
  let p : ↥(ofSubst S).L := ⟨leftSeam c,left_legal hT⟩
  let q : ↥(ofSubst S).L := ⟨rightSeam c,right_legal hT⟩
  by_cases hleft : r≤ε
  · have hu : r∈Icc (-ε) ε := ⟨by linarith [hr.1],hleft⟩
    exact (flow_seam P hR ε hβ hprim hε hs T p hT.1 hT.2.1 hu).trans
      (flow_seam P hR ε hβ hprim hε hs U p hU.1 hU.2.1 hu).symm
  · by_cases hcore : r≤S.ℓ c.2.1-ε
    · have hu : r∈Icc ε (S.ℓ c.2.1-ε) := ⟨le_of_lt (lt_of_not_ge hleft),hcore⟩
      exact (flow_tile P hR ε hβ hprim hε T hT.2.1 hu).trans
        (flow_tile P hR ε hβ hprim hε U hU.2.1 hu).symm
    · let u := r-S.ℓ c.2.1
      have hu : u∈Icc (-ε) ε := ⟨by dsimp [u]; linarith,by dsimp [u]; linarith [hr.2]⟩
      have hT' : (c.2.1,x+S.ℓ c.2.1-S.ℓ c.2.1)∈T.toHull.1 := by simpa using hT.2.1
      have hU' : (c.2.1,y+S.ℓ c.2.1-S.ℓ c.2.1)∈U.toHull.1 := by simpa using hU.2.1
      have ht := flow_seam P hR ε hβ hprim hε hs T q hT' hT.2.2 hu
      have hv := flow_seam P hR ε hβ hprim hε hs U q hU' hU.2.2 hu
      rw [show x+S.ℓ c.2.1+u=x+r by dsimp [u]; ring] at ht
      rw [show y+S.ℓ c.2.1+u=y+r by dsimp [u]; ring] at hv
      exact ht.trans hv.symm

/-- The two real raw endpoints are actual stack vertices and the
whole central letter is traced by a positive occurrence path. -/
theorem occurrence_path {c : Triple (Fin 3)} {T : LocalHull S} {a : ℝ}
    (h : Occurs c T a) :
    ∃ (v w : A.base.graph.V) (p : List A.base.graph.E),
      Trace A.base.graph.source A.base.graph.target Subtype.val A.base.graph.cell
        (rawFlow A T) a (a+S.ℓ (middle c)) v w p ∧
      (p.map (edgeLen A)).sum=S.ℓ (middle c) := by
  let v : A.base.graph.V := ⟨_,raw_start_vertex A T h.2.1⟩
  let w : A.base.graph.V := ⟨_,raw_start_vertex A T h.2.2⟩
  obtain ⟨p,hp,hl⟩ := flow_path P hR A.base.ε hβ hprim A.base.positive
    A.base.small A.base.graph.binding T (a:=a) (b:=a+S.ℓ (middle c))
    (by linarith [S.ℓ_pos (middle c)]) v w rfl rfl
  refine ⟨v,w,p,hp,?_⟩
  linarith

section LengthLabels

/-- Use the actual independent raw lengths as rational coordinates. -/
noncomputable def lengthMap (S : LengthSubst (Fin 3)) :
    (Fin 3→ℚ)→ₗ[ℚ]ℝ := Fintype.linearCombination ℚ S.ℓ

theorem lengthMap_injective (P : PisotData S) (hi : Irreducible (incidenceQ S).charpoly) :
    Injective (lengthMap S) :=
  linearIndependent_iff_injective_fintypeLinearCombination.mp (length_independent P hi)

theorem grid_in_length_range {d : ℕ} (hd : 0<d) {x : ℝ} (hx : x∈grid S d) :
    ∃ v : Fin 3→ℚ,lengthMap S v=x := by
  obtain ⟨v,hv,hℓ⟩ := hx
  choose z hz using hv
  let u (i : Fin 3) : ℚ := (z i:ℚ)/(d:ℚ)
  have hd' : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  refine ⟨u,?_⟩
  apply mul_left_cancel₀ hd'
  calc
    (d:ℝ)*lengthMap S u = S.ℓ ⬝ᵥ v := by
      rw [lengthMap,Fintype.linearCombination_apply,Finset.mul_sum,dotProduct]
      apply Finset.sum_congr rfl
      intro i _
      simp only [u,Rat.smul_def,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
      rw [← hz i]
      field_simp
      <;> ring
    _ = _ := hℓ

noncomputable def edgeVector (f : A.base.graph.E) : Fin 3→ℚ :=
  (grid_in_length_range A.denomPos (A.edgeGrid f)).choose

theorem edgeVector_length (f : A.base.graph.E) :
    lengthMap S (edgeVector A f)=edgeLen A f :=
  (grid_in_length_range A.denomPos (A.edgeGrid f)).choose_spec

theorem lengthMap_incidence (v : Fin 3→ℚ) :
    lengthMap S ((incidenceQ S)*ᵥv)=S.β*lengthMap S v := by
  have hlen (u : Fin 3→ℚ) : lengthMap S u=S.ℓ ⬝ᵥ (fun i=>(u i:ℝ)) := by
    simp only [lengthMap,Fintype.linearCombination_apply,dotProduct,Rat.smul_def]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have he : (fun i : Fin 3=>(((incidenceQ S)*ᵥv) i:ℝ))=
      (mat S)*ᵥ(fun i=>(v i:ℝ)) := by
    funext i
    simp [Matrix.mulVec,dotProduct,incidenceQ,mat,Rat.cast_sum,Rat.cast_mul]
  rw [hlen,he,dot_mat_mulVec,← hlen]

/-- Literal stack inflation preserves the degree-one coordinates. -/
theorem edgeVector_inflate (hi : Irreducible (incidenceQ S).charpoly)
    (f : A.base.graph.E) :
    (((A.base.graph.pathMap A.base.small).word f).map (edgeVector A)).sum =
      (incidenceQ S)*ᵥ(edgeVector A f) := by
  apply lengthMap_injective (P:=P) hi
  rw [map_list_sum,List.map_map,lengthMap_incidence,edgeVector_length]
  simp only [Function.comp_apply,edgeVector_length]
  exact A.base.graph.pathMap_length A.base.small f

/-- A whole raw letter has precisely its original basis vector after
summing degree-one labels along the stack occurrence path. -/
theorem whole_tile_degree_one (hi : Irreducible (incidenceQ S).charpoly)
    (a : Fin 3) (p : List A.base.graph.E)
    (hlen : (p.map (edgeLen A)).sum=S.ℓ a) :
    (p.map (edgeVector A)).sum=Pi.single a 1 := by
  apply lengthMap_injective (P:=P) hi
  rw [map_list_sum,List.map_map,lengthMap,Fintype.linearCombination_apply_single,one_smul]
  change _=S.ℓ a
  simpa [Function.comp_def,edgeVector_length] using hlen

end LengthLabels
end Psc.C4WholeTilePaths
