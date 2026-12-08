/- Actual literal strict-system carrier geometry.
   The incidence-independent premise ExactLengths is the precise interface
   proved from the rationally injective length evaluation in #700.
   Seed legality on both tracks remains explicit. -/
import C4TrackPairRecovery
import PscVerif.StrictSystemCore

set_option autoImplicit false
namespace Psc.C4StrictTrackRealization
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.Binomial Psc.Reduction Psc.StrictSystem
open Psc.C4TrackExpansion Psc.C4TrackPairRecovery

variable {A : Type*} [DecidableEq A] (S : LengthSubst A)

abbrev Words := List A × List A
abbrev States (C : Finset (Words (A := A))) := ↥(C : Set (Words (A := A)))

/-- The count-to-length implication, and only it, is required for the
common cut. The reverse direction is separately proved by permutation. -/
def ExactLengths : Prop :=
  ∀ u v : List A, (u.map S.ℓ).sum = (v.map S.ℓ).sum → Equiv1 u v

variable {C : Finset (Words (A := A))} (h : StrictSystem S.σ C)

/-- This is the same attached literal occurrence list as the merged
C4StrictLiteralBinding.children (unfolding restrictedWord). -/
def children (p : States C) : List (States C) :=
  (red (subst S.σ p.val.1) (subst S.σ p.val.2)).attach.map
    (fun c => ⟨c.val,h.closed p.val p.property c.val c.property⟩)

theorem children_literal (p : States C) :
    (children S h p).map Subtype.val =
      red (subst S.σ p.val.1) (subst S.σ p.val.2) := by
  rw [children,List.map_map]
  let w := red (subst S.σ p.val.1) (subst S.σ p.val.2)
  change w.attach.map (fun x : {q // q ∈ w} => x.val) = w
  simpa only [id_eq,List.map_id] using (List.attach_map_val (l := w) (f := id))

def topWord (p : States C) : List A := p.val.1
def bottomWord (p : States C) : List A := p.val.2

theorem child_top (p : States C) :
    (children S h p).flatMap topWord = (topWord p).flatMap S.σ := by
  change ((children S h p).map (Prod.fst ∘ Subtype.val)).flatten =
    (p.val.1.map S.σ).flatten
  rw [← List.map_map,children_literal]
  exact red_top (equiv1_subst S.σ (h.isBlock p p.property).2.1).length_eq

theorem child_bottom (p : States C) :
    (children S h p).flatMap bottomWord = (bottomWord p).flatMap S.σ := by
  change ((children S h p).map (Prod.snd ∘ Subtype.val)).flatten =
    (p.val.2.map S.σ).flatten
  rw [← List.map_map,children_literal]
  exact red_bot (equiv1_subst S.σ (h.isBlock p p.property).2.1).length_eq

theorem children_ne (p : States C) : children S h p ≠ [] := by
  intro he
  have ht := child_top S h p
  rw [he,List.flatMap_nil] at ht
  obtain ⟨a,w,hw⟩ := List.exists_cons_of_ne_nil (h.isBlock p p.property).1
  rw [topWord,hw,List.flatMap_cons] at ht
  exact S.ne_nil a (List.append_eq_nil_iff.mp ht.symm).1

include h in
theorem balanced_width (p : States C) :
    ((topWord p).map S.ℓ).sum = ((bottomWord p).map S.ℓ).sum := by
  have hp := List.perm_iff_count.mpr (h.equiv1 p p.property)
  exact (hp.map S.ℓ).sum_eq

omit [DecidableEq A] in
theorem sum_flatMap {B : Type*} (f : B → List A) (xs : List B) :
    ((xs.flatMap f).map S.ℓ).sum = (xs.map (fun c => ((f c).map S.ℓ).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons c xs ih => simp [List.flatMap_cons,ih]

omit [DecidableEq A] in
theorem sum_inflate (u : List A) :
    ((u.flatMap S.σ).map S.ℓ).sum = S.β * (u.map S.ℓ).sum := by
  induction u with
  | nil => simp
  | cons a u ih => simp [List.flatMap_cons,S.eigen,ih,mul_add]

/-- The carrier length substitution has the actual literal children
and the actual common length of its two tracks. -/
def derived : LengthSubst (States C) where
  σ := children S h
  ne_nil := children_ne S h
  ℓ p := ((topWord p).map S.ℓ).sum
  ℓ_pos p := S.sum_pos (h.isBlock p p.property).1
  β := S.β
  eigen p := by
    rw [← sum_flatMap S topWord,child_top S h p,sum_inflate S]

theorem bottom_width (p : States C) :
    ((bottomWord p).map S.ℓ).sum = (derived S h).ℓ p :=
  (balanced_width S h p).symm

omit [DecidableEq A] in
/-- Convert actual positions in the repository's place list to prefix
indices; both tracks may initially use different indices. -/
theorem place_index {u : List A} {o : ℝ} {q : A × ℝ}
    (hq : q ∈ S.place u o) :
    ∃ i : ℕ,i < u.length ∧ u[i]? = some q.1 ∧
      q.2 = o + ((u.take i).map S.ℓ).sum := by
  induction u generalizing o with
  | nil => simp [LengthSubst.place] at hq
  | cons a u ih =>
    simp only [LengthSubst.place,List.mem_cons] at hq
    rcases hq with rfl|hq
    · exact ⟨0,by simp,by simp,by simp⟩
    · obtain ⟨i,hi,hl,hx⟩ := ih hq
      refine ⟨i+1,by simp;omega,?_,?_⟩
      · simpa using hl
      · simp only [List.take_succ_cons,List.map_cons,List.sum_cons]
        linarith

include h in
/-- Exact common prefixes of a strict block can only have index zero
when both indices refer to the start of an actual tile. -/
theorem common_indices_zero (hex : ExactLengths S) (p : States C)
    {i j : ℕ} (hi : i < (topWord p).length) (hj : j < (bottomWord p).length)
    (he : (((topWord p).take i).map S.ℓ).sum =
          (((bottomWord p).take j).map S.ℓ).sum) : i = 0 ∧ j = 0 := by
  have hb := hex _ _ he
  have hlen := hb.length_eq
  rw [List.length_take,List.length_take,Nat.min_eq_left hi.le,Nat.min_eq_left hj.le] at hlen
  subst j
  by_cases hz : i = 0
  · exact ⟨hz,hz⟩
  · exact False.elim ((h.isBlock p p.property).2.2 i (by omega) hi hb)

include h in
theorem local_common_start (hex : ExactLengths S) :
    CommonStart S (topWord (C:=C)) bottomWord := by
  rintro p o z ⟨a,ha⟩ ⟨b,hb⟩
  obtain ⟨i,hi,_,hix⟩ := place_index S ha
  obtain ⟨j,hj,_,hjx⟩ := place_index S hb
  have hz := common_indices_zero S h hex p hi hj (by simp only at hix hjx; linarith)
  simpa [hz.1] using hix

include h in
/-- No labelled tile lies on both expanded tracks of any literal
strict block; equal labels at the initial position are also forbidden. -/
theorem local_disjoint (hex : ExactLengths S) (p : States C) (o : ℝ) (q : A × ℝ) :
    q ∈ S.place (topWord p) o → q ∉ S.place (bottomWord p) o := by
  intro hq hq'
  obtain ⟨i,hi,hl,hx⟩ := place_index S hq
  obtain ⟨j,hj,hl',hx'⟩ := place_index S hq'
  have hz := common_indices_zero S h hex p hi hj (by linarith)
  have hp := h.isBlock p p.property
  obtain ⟨a,u,hu⟩ := List.exists_cons_of_ne_nil hp.1
  have hvne := (hp.2.1.tracks_ne_nil (h.noncoincident p p.property)).2
  obtain ⟨b,v,hv⟩ := List.exists_cons_of_ne_nil hvne
  have hne : a ≠ b := by
    apply heads_ne
    · simpa [hu,hv] using hp.2.1
    · simpa [hu,hv] using hp.2.2
    · simpa [hu,hv] using h.noncoincident p p.property
  simp [topWord,hu,hz.1] at hl
  simp [bottomWord,hv,hz.2] at hl'
  exact hne (hl.trans hl'.symm)

omit [DecidableEq A] in
theorem labels_injective : Injective (fun p : States C => (topWord p,bottomWord p)) := by
  intro p q he
  exact Subtype.ext he

/-- Actual maps between the legal carrier hull and the raw hull. -/
def topTrack (hseed : SeedLegal S (topWord (C:=C))) :
    (derived S h).Hull → S.Hull :=
  track S (derived S h) topWord (fun _ => rfl) rfl (child_top S h) hseed

def bottomTrack (hseed : SeedLegal S (bottomWord (C:=C))) :
    (derived S h).Hull → S.Hull :=
  track S (derived S h) bottomWord (bottom_width S h) rfl (child_bottom S h) hseed

theorem actual_pair_injective (hex : ExactLengths S)
    (ht : SeedLegal S (topWord (C:=C))) (hb : SeedLegal S (bottomWord (C:=C))) :
    Injective (fun T : (derived S h).Hull => (topTrack S h ht T,bottomTrack S h hb T)) := by
  intro T U he
  apply Subtype.ext
  apply pair_set_recovery S (derived S h) topWord bottomWord (fun _ => rfl)
    (bottom_width S h) (local_common_start S h hex) labels_injective T.property.1 U.property.1
  · exact congrArg Subtype.val (congrArg Prod.fst he)
  · exact congrArg Subtype.val (congrArg Prod.snd he)

theorem actual_disjoint (hex : ExactLengths S)
    (ht : SeedLegal S (topWord (C:=C))) (hb : SeedLegal S (bottomWord (C:=C)))
    (T : (derived S h).Hull) :
    Disjoint (topTrack S h ht T).val (bottomTrack S h hb T).val := by
  rw [Set.disjoint_left]
  exact fun r hr => no_shared_track_tile S (derived S h) topWord bottomWord
    (fun _ => rfl) (bottom_width S h) (local_disjoint S h hex) T.property.1 r hr

end Psc.C4StrictTrackRealization
