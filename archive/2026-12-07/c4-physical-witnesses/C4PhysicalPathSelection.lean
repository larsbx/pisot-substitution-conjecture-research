/- Select a single literal whole-tile path using actual legal triple
occurrences. The proof does not choose paths by their edge counts. -/
import C4ActualLegalCollars
import C4LiteralTrace
import PscVerif.PeriodicPartnerFixedPointHull

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Psc.C4PhysicalPathSelection
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerFixedPointHull
open Psc.C4CollaredSpectrum Psc.C4ActualLegalCollars
open Psc.C4OrientedTrace Psc.C4LiteralTrace Psc.H4OpenStars

variable {α : Type*} (S : LengthSubst α)

/-- The translated three-tile occurrence has exactly these placed
tiles, at offsets from a point in the central tile. -/
theorem translated_triple {T : LocalHull S} {c : Triple α} {a : ℝ}
    (h : Occurs S c T.toHull.1 a) (u : ℝ) :
    ∀ z ∈ S.place [c.1,middle c,c.2.2] (-u-S.ℓ c.1),
      z∈(Psc.PeriodicPartnerLocalTopology.translate S (a+u) T).toHull.1 := by
  intro z hz
  have he : S.place [c.1,middle c,c.2.2] (-u-S.ℓ c.1)=
      [(c.1,-u-S.ℓ c.1),(middle c,-u),(c.2.2,-u+S.ℓ (middle c))] := by
    simp only [place,sub_add_cancel]
  rw [he] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · change (c.1,-u-S.ℓ c.1+(a+u))∈T.toHull.1
    convert h.1 using 2 <;> ring
  · change (middle c,-u+(a+u))∈T.toHull.1
    convert h.2.1 using 2 <;> ring
  · change (c.2.2,-u+S.ℓ (middle c)+(a+u))∈T.toHull.1
    convert h.2.2 using 2 <;> ring

/-- The actual open collar is occurrence-independent at every
relative coordinate of the closed central tile, including both seams.
Every point in the collar is covered by the placed triple; uniqueness
of the tiling, not the global stack relation, proves equality. -/
theorem triple_agree {ε : ℝ} (hsmall : ∀ b, ε≤S.ℓ b)
    {T U : LocalHull S} {c : Triple α} {a b u : ℝ}
    (hT : Occurs S c T.toHull.1 a) (hU : Occurs S c U.toHull.1 b)
    (hu : u∈Icc 0 (S.ℓ (middle c))) :
    Agree ε (Psc.PeriodicPartnerLocalTopology.translate S (a+u) T).toHull
      (Psc.PeriodicPartnerLocalTopology.translate S (b+u) U).toHull := by
  let X := (Psc.PeriodicPartnerLocalTopology.translate S (a+u) T).toHull
  let Y := (Psc.PeriodicPartnerLocalTopology.translate S (b+u) U).toHull
  change S.AgreeOn (Ioo (-ε) ε) X.1 Y.1
  intro p hp
  obtain ⟨x,hxp,hx⟩ := hp
  have hw : x∈Ico (-u-S.ℓ c.1)
      (-u-S.ℓ c.1+(([c.1,middle c,c.2.2] : List α).map S.ℓ).sum) := by
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact ⟨by linarith [hsmall c.1,hu.1,hx.1],
      by linarith [hsmall c.2.2,hu.2,hx.2]⟩
  obtain ⟨q,hq,hxq⟩ := S.place_cover hw
  have hqX : q∈X.1 := translated_triple S hT u q hq
  have hqY : q∈Y.1 := translated_triple S hU u q hq
  constructor
  · intro h
    have he := (X.2.1 x).unique ⟨h,hxp⟩ ⟨hqX,hxq⟩
    exact he.symm ▸ hqY
  · intro h
    have he := (Y.2.1 x).unique ⟨h,hxp⟩ ⟨hqY,hxq⟩
    exact he.symm ▸ hqX

/-- Ordinary open collars at a seam remember the preceding label.
Thus a center-only occurrence certificate does not justify transport
of the ordinary collar through the left endpoint. This does *not*
claim different patches must give different stack-quotient points. -/
theorem left_label_of_seam_agree {ε : ℝ} (hε : 0<ε)
    (hsmall : ∀ z,ε≤S.ℓ z)
    {c d : Triple α} {T U : LocalHull S} {a b : ℝ}
    (hT : Occurs S c T.toHull.1 a) (hU : Occurs S d U.toHull.1 b)
    (ha : Agree ε (Psc.PeriodicPartnerLocalTopology.translate S a T).toHull
      (Psc.PeriodicPartnerLocalTopology.translate S b U).toHull) :
    c.1=d.1 := by
  let X := (Psc.PeriodicPartnerLocalTopology.translate S a T).toHull
  let Y := (Psc.PeriodicPartnerLocalTopology.translate S b U).toHull
  let p := (c.1,-S.ℓ c.1)
  let q := (d.1,-S.ℓ d.1)
  let x := -ε/2
  have hp : p∈X.1 := by
    change (c.1,-S.ℓ c.1+a)∈T.toHull.1
    convert hT.1 using 2 <;> ring
  have hq : q∈Y.1 := by
    change (d.1,-S.ℓ d.1+b)∈U.toHull.1
    convert hU.1 using 2 <;> ring
  have hxp : x∈S.supp p := by
    change -S.ℓ c.1≤-ε/2 ∧ -ε/2< -S.ℓ c.1+S.ℓ c.1
    exact ⟨by linarith [hsmall c.1],by linarith⟩
  have hxq : x∈S.supp q := by
    change -S.ℓ d.1≤-ε/2 ∧ -ε/2< -S.ℓ d.1+S.ℓ d.1
    exact ⟨by linarith [hsmall d.1],by linarith⟩
  have hx : x∈Ioo (-ε) ε := by
    dsimp [x]
    constructor <;> linarith
  have hp' : p∈Y.1 := (ha p ⟨x,hxp,hx⟩).mp hp
  have he : p=q := (Y.2.1 x).unique ⟨hp',hxp⟩ ⟨hq,hxq⟩
  exact congrArg (fun z : α×ℝ=>z.1) he

/-- Both ends of the actual whole-tile occurrence are actual legal
seams, not just pairs whose letters independently occur. -/
theorem raw_seams_legal [Fintype α] {c : Triple α} {T : LocalHull S} {a : ℝ}
    (h : Occurs S c T.toHull.1 a) :
    (c.1,middle c)∈legalSeams S ∧ (middle c,c.2.2)∈legalSeams S := by
  let b := a+S.ℓ (middle c)
  constructor
  · apply mem_legalSeams_of_origin S (T:=LengthSubst.translate a T.toHull)
    · change (c.1,-S.ℓ c.1+a)∈T.toHull.1
      convert h.1 using 2 <;> ring
    · change (middle c,0+a)∈T.toHull.1
      simpa using h.2.1
  · apply mem_legalSeams_of_origin S (T:=LengthSubst.translate b T.toHull)
    · change (middle c,-S.ℓ (middle c)+b)∈T.toHull.1
      convert h.2.1 using 2 <;> dsimp [b] <;> ring
    · change (c.2.2,0+b)∈T.toHull.1
      simpa [b] using h.2.2

section Selection

variable {V E K : Type*} {s t : E→V} {vp : V→K}
variable {cell : E→I→K} (flow : LocalHull S→ℝ→K) (edgeLength : E→ℝ)
variable {ε : ℝ} (hsmall : ∀ b, ε≤S.ℓ b)
variable (hflow : ∀ (T U : LocalHull S) (x y : ℝ),
  Agree ε (Psc.PeriodicPartnerLocalTopology.translate S x T).toHull
    (Psc.PeriodicPartnerLocalTopology.translate S y U).toHull →
    flow T x=flow U y)

include hsmall hflow

/-- Transport an already chosen literal trace to another occurrence of
the same collar. No global periodicity or endpoint-name convention is
used. All edge occurrences and their orientation are retained. -/
theorem transport {c : Triple α} {T U : LocalHull S} {a b : ℝ}
    (hT : Occurs S c T.toHull.1 a) (hU : Occurs S c U.toHull.1 b)
    {v w : V} {p : List E}
    (hp : Trace s t vp cell (flow T) a (a+S.ℓ (middle c)) v w p) :
    Trace s t vp cell (flow U) b (b+S.ℓ (middle c)) v w p := by
  have ht := affine_forward hp (b-a) 1 zero_lt_one
  simp only [one_mul,div_one] at ht
  have hstart : b-a+a=b := by ring
  have hend : b-a+(a+S.ℓ (middle c))=b+S.ℓ (middle c) := by ring
  rw [hstart,hend] at ht
  apply replace ht
  intro x hx
  let u := x-b
  have hu : u∈Icc 0 (S.ℓ (middle c)) := by
    dsimp [u]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have he := hflow U T (b+u) (a+u) (triple_agree S hsmall hU hT hu)
  dsimp [u] at he
  rw [show b+(x-b)=x by ring,show a+(x-b)=x-(b-a) by ring] at he
  exact he

/-- A single ordered path for every legal collar, chosen from one
actual occurrence and transported to every other actual occurrence.
The real length equality is carried with the chosen word. -/
theorem select
    (hvertices : ∀ (c : ↥(LegalTriple S)) (T : LocalHull S) (a : ℝ),
      Occurs S c.val T.toHull.1 a →
      flow T a∈range vp ∧ flow T (a+S.ℓ (middle c.val))∈range vp)
    (hpath : ∀ (T : LocalHull S) (a b : ℝ) (v w : V), a≤b →
      flow T a=vp v → flow T b=vp w →
      ∃ p : List E,Trace s t vp cell (flow T) a b v w p ∧
        (p.map edgeLength).sum=b-a) :
    ∃ q : ↥(LegalTriple S)→List E,
      (∀ (c : ↥(LegalTriple S)) (T : LocalHull S) (a : ℝ),
        Occurs S c.val T.toHull.1 a →
        ∃ v w : V,Trace s t vp cell (flow T) a
          (a+S.ℓ (middle c.val)) v w (q c)) ∧
      ∀ c,((q c).map edgeLength).sum=S.ℓ (middle c.val) := by
  classical
  have hex (c : ↥(LegalTriple S)) :
      ∃ p : List E,
        (∀ T a,Occurs S c.val T.toHull.1 a →
          ∃ v w : V,Trace s t vp cell (flow T) a
            (a+S.ℓ (middle c.val)) v w p) ∧
        (p.map edgeLength).sum=S.ℓ (middle c.val) := by
    obtain ⟨T,a,hT⟩ := c.property
    obtain ⟨⟨v,hv⟩,⟨w,hw⟩⟩ := hvertices c T a hT
    obtain ⟨p,hp,hlen⟩ := hpath T a (a+S.ℓ (middle c.val)) v w
      (by linarith [S.ℓ_pos (middle c.val)]) hv.symm hw.symm
    refine ⟨p,?_,?_⟩
    · intro U b hU
      exact ⟨v,w,transport S flow hsmall hflow hT hU hp⟩
    · rw [hlen]; ring
  choose q hq using hex
  exact ⟨q,fun c=> (hq c).1,fun c=>(hq c).2⟩

end Selection
end Psc.C4PhysicalPathSelection
