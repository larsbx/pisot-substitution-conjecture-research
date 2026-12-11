/- Literal geometric realization of the two word tracks.
The placement and inflation equations are constructed; legality as
raw hull points, injective pair recovery and the stable relation
remain separate geometric premises. -/
import C4ActualPoweredCounting

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Psc.C4LiteralTrackPlacement

open Function Set Polynomial
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerEvenTails Psc.StrictSystem
open Psc.C4StrictLiteralBinding Psc.C4PoweredStrictCofactor
open Psc.C4CollaredSpectrum Psc.C4ActualPoweredCounting

section Placement

variable {A B : Type*} (S : LengthSubst A) (D : LengthSubst B)
variable (words : B → List A)

/-- Replace each physical carrier interval by its original ordered
word, with the same left position. -/
def placedTrack (X : Set (B × ℝ)) : Set (A × ℝ) :=
  {q | ∃ p ∈ X, q ∈ S.place (words p.1) p.2}

variable (hlen : ∀ b, D.ℓ b = ((words b).map S.ℓ).sum)
include hlen

/-- Literal concatenation and placement preserve every interval and
every occurrence at its physical offset. -/
theorem place_expand (w : List B) (x : ℝ) (q : A × ℝ) :
    q ∈ S.place (w.flatMap words) x ↔
      ∃ p ∈ D.place w x, q ∈ S.place (words p.1) p.2 := by
  induction w generalizing x with
  | nil => simp [LengthSubst.place]
  | cons a w ih =>
    rw [List.flatMap_cons, LengthSubst.place_append, List.mem_append, ← hlen a, ih]
    simp only [LengthSubst.place, List.mem_cons]
    constructor
    · rintro (ha | ⟨p,hp,hq⟩)
      · exact ⟨(a,x),Or.inl rfl,ha⟩
      · exact ⟨p,Or.inr hp,hq⟩
    · rintro ⟨p,hp,hq⟩
      rcases hp with rfl | hp
      · exact Or.inl hq
      · exact Or.inr ⟨p,hp,hq⟩

/-- Equal physical word lengths ensure the expanded track is a
genuine tiling, not just a collection of labelled vertices. -/
theorem placedTrack_isTiling {X : Set (B × ℝ)} (hX : D.IsTiling X) :
    S.IsTiling (placedTrack S words X) := by
  intro z
  obtain ⟨p,hp,hu⟩ := hX z
  have hz : z ∈ Ico p.2 (p.2 + ((words p.1).map S.ℓ).sum) := by
    simpa only [LengthSubst.supp,hlen] using hp.2
  obtain ⟨q,hq,hzq⟩ := S.place_cover hz
  refine ⟨q,⟨⟨p,hp.1,hq⟩,hzq⟩,?_⟩
  rintro r ⟨⟨p',hp',hr⟩,hzr⟩
  have hz' : z ∈ D.supp p' := by
    simpa only [LengthSubst.supp,hlen] using S.supp_subset_of_mem_place hr hzr
  have he := hu p' ⟨hp',hz'⟩
  subst p'
  exact S.place_unique hr hq hzr hzq

/-- Exact semiconjugacy of tile sets, obtained from the literal
child-word equality and the common dilation. -/
theorem placedTrack_inflate (hβ : D.β = S.β)
    (hword : ∀ b, (D.σ b).flatMap words = (words b).flatMap S.σ)
    (X : Set (B × ℝ)) :
    placedTrack S words (D.inflate X) = S.inflate (placedTrack S words X) := by
  ext q
  constructor
  · rintro ⟨c,⟨p,hp,hc⟩,hq⟩
    have hx := (place_expand S D words hlen (D.σ p.1) (D.β*p.2) q).2 ⟨c,hc,hq⟩
    rw [hword, hβ] at hx
    obtain ⟨r,hr,hrq⟩ := (mem_place_flatMap (L:=S)).1 hx
    exact ⟨r,⟨p,hp,hr⟩,hrq⟩
  · rintro ⟨r,⟨p,hp,hr⟩,hrq⟩
    have hx := (mem_place_flatMap (L:=S)).2 ⟨r,hr,hrq⟩
    rw [← hword, ← hβ] at hx
    obtain ⟨c,hc,hq⟩ := (place_expand S D words hlen (D.σ p.1) (D.β*p.2) q).1 hx
    exact ⟨c,⟨p,hp,hc⟩,hq⟩

omit hlen

/-- Passing to a substitution power does not change the physical
placement of a given word. -/
theorem placedTrack_pow (P : ℕ) (X : Set (B × ℝ)) :
    placedTrack (S.pow P) words X = placedTrack S words X := by
  ext q
  simp only [placedTrack,Set.mem_ofPred_eq,place_pow]

end Placement

section Powered

variable {C : Finset Psc.C4StrictLiteralBinding.Pair}
variable (S : LengthSubst (Fin 3)) (P : ℕ)
variable (strict : StrictSystem (S.pow P).σ C)
local notation "D" => carrier (S.pow P) strict

abbrev topWord (p : States C) : List (Fin 3) := p.val.1
abbrev bottomWord (p : States C) : List (Fin 3) := p.val.2

-- The two tracks have the same physical length by balance, with
-- no rational-independence or common-vertex premise needed here.
include strict in
theorem bottom_length (p : States C) :
    (D).ℓ p = ((bottomWord p).map S.ℓ).sum := by
  change (p.val.1.map S.ℓ).sum = (p.val.2.map S.ℓ).sum
  exact ((Psc.Reduction.equiv1_iff_perm.mp
    (strict.isBlock p p.property).2.1).map S.ℓ).sum_eq

theorem top_placement_inflate (X : Set (States C × ℝ)) :
    placedTrack S topWord ((D).inflate X) =
      S.inflate^[P] (placedTrack S topWord X) := by
  have he := placedTrack_inflate (S.pow P) D topWord (fun _=>rfl) rfl
    (child_top strict) X
  simpa only [placedTrack_pow,inflate_pow] using he

theorem bottom_placement_inflate (X : Set (States C × ℝ)) :
    placedTrack S bottomWord ((D).inflate X) =
      S.inflate^[P] (placedTrack S bottomWord X) := by
  have he := placedTrack_inflate (S.pow P) D bottomWord (bottom_length S P strict) rfl
    (child_bottom strict) X
  simpa only [placedTrack_pow,inflate_pow] using he

/-- The actual top hull map, once legality of the placed raw tiling
has been proved. Tiling and semiconjugacy themselves are derived. -/
def topTrack (legal : ∀ X : (D).Hull, S.Legal (placedTrack S topWord X.val)) :
    (D).Hull → S.Hull :=
  fun X => ⟨placedTrack S topWord X.val,
    placedTrack_isTiling S D topWord (fun _=>rfl) X.property.1,legal X⟩

/-- The actual bottom hull map uses the same length record. -/
def bottomTrack (legal : ∀ X : (D).Hull, S.Legal (placedTrack S bottomWord X.val)) :
    (D).Hull → S.Hull :=
  fun X => ⟨placedTrack S bottomWord X.val,
    placedTrack_isTiling S D bottomWord (bottom_length S P strict) X.property.1,legal X⟩

variable [Nonempty (States C)]

theorem topTrack_semiconj (legal : ∀ X : (D).Hull, S.Legal (placedTrack S topWord X.val)) :
    Semiconj (topTrack S P strict legal) (inflateH (S:=D)) ((inflateH (S:=S))^[P]) := by
  intro X
  apply Subtype.ext
  rw [hull_iterate_val]
  exact top_placement_inflate S P strict X.val

theorem bottomTrack_semiconj (legal : ∀ X : (D).Hull, S.Legal (placedTrack S bottomWord X.val)) :
    Semiconj (bottomTrack S P strict legal) (inflateH (S:=D)) ((inflateH (S:=S))^[P]) := by
  intro X
  apply Subtype.ext
  rw [hull_iterate_val]
  exact bottom_placement_inflate S P strict X.val

/-- A literal top collision with no abstract semiconjugacy hypothesis.
Only the remaining raw-track legality is supplied here. -/
theorem literal_periodic_collision (hP : 0<P) (hβ : 1<S.β)
    (hi : Irreducible (wordMatrix (S.pow P).σ).charpoly)
    (hn : 1< |(wordMatrix S.σ).det|)
    (legal : ∀ X : (D).Hull, S.Legal (placedTrack S topWord X.val)) :
    ∃ n : ℕ, 0<n ∧
      ¬Injective (Psc.C4ActualPeriodicCounting.fixedTrack (topTrack S P strict legal)
        P n (topTrack_semiconj S P strict legal)) :=
  actual_periodic_collision S P strict hP hβ hi hn (topTrack S P strict legal)
    (topTrack_semiconj S P strict legal)

end Powered

end Psc.C4LiteralTrackPlacement
