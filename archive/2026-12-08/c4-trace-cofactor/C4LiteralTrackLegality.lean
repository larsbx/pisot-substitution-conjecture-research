/- Raw-track legality follows from legality of the finitely many
literal state words, not from an arbitrary assertion about hull maps.
The legal-state construction and the pair/fibre geometry remain
explicit obligations in the C4 assembly. -/
import C4LiteralTrackPlacement

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Psc.C4LiteralTrackLegality

open Function Set Polynomial
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerEvenTails Psc.StrictSystem
open Psc.C4StrictLiteralBinding Psc.C4PoweredStrictCofactor
open Psc.C4CollaredSpectrum Psc.C4ActualPoweredCounting Psc.C4LiteralTrackPlacement

section General
variable {A B : Type*} (S : LengthSubst A) (D : LengthSubst B)
variable (words : B → List A)

/-- A literal state word has a placed occurrence in one actual raw
supertile. No independent permission of its individual letters. -/
def seedLegal (w : List A) : Prop :=
  ∃ a n t, ∀ q ∈ S.place w 0, (q.1,q.2+t) ∈ S.supertile a n

theorem inflate_iterate_shift (n : ℕ) (t : ℝ) (X : Set (A × ℝ)) :
    S.inflate^[n] (shift t X) = shift (S.β^n*t) (S.inflate^[n] X) := by
  simpa only [inflate_pow,show (S.pow n).β = S.β^n from rfl] using (S.pow n).inflate_shift t X

theorem inflate_mono : Monotone S.inflate := by
  intro X Y h q hq
  obtain ⟨p,hp,hp'⟩ := hq
  exact ⟨p,h hp,hp'⟩

/-- Legal carrier patches expand inside literal raw supertiles.
The proof tracks the initial seed-word placement, its scaled offset
and the actual powered iterate P*n. -/
theorem placedTrack_legal (hlen : ∀ b, D.ℓ b = ((words b).map S.ℓ).sum)
    (P : ℕ) (hcomm : Semiconj (placedTrack S words) D.inflate (S.inflate^[P]))
    (hseed : ∀ b, seedLegal S (words b))
    {X : Set (B × ℝ)} (hX : D.Legal X) :
    S.Legal (placedTrack S words X) := by
  intro R
  obtain ⟨a,n,t,hpatch⟩ := hX R
  obtain ⟨b,k,u,hword⟩ := hseed a
  have hbase : placedTrack S words ({(a,0)} : Set (B × ℝ)) ⊆
      shift u (S.supertile b k) := by
    rintro q ⟨p,hp,hq⟩
    have he : p = (a,0) := Set.mem_singleton_iff.mp hp
    subst p
    exact hword q hq
  have hit := hcomm.iterate_right n ({(a,0)} : Set (B × ℝ))
  rw [← Function.iterate_mul] at hit
  change placedTrack S words (D.supertile a n) =
    S.inflate^[P*n] (placedTrack S words ({(a,0)} : Set (B × ℝ))) at hit
  have hinc := ((inflate_mono S).iterate (P*n)) hbase
  have hsub : placedTrack S words (D.supertile a n) ⊆
      shift (S.β^(P*n)*u) (S.supertile b (P*n+k)) := by
    rw [hit]
    have he : S.inflate^[P*n] (shift u (S.supertile b k)) =
        shift (S.β^(P*n)*u) (S.supertile b (P*n+k)) := by
      rw [inflate_iterate_shift]
      simp only [LengthSubst.supertile, Function.iterate_add_apply]
    exact he ▸ hinc
  refine ⟨b,P*n+k,t+S.β^(P*n)*u,?_⟩
  rintro q ⟨p,hp,hq⟩ ⟨z,hz,hwin⟩
  have hz' : z ∈ D.supp p := by
    simpa only [LengthSubst.supp,hlen] using S.supp_subset_of_mem_place hq hz
  have hp' := hpatch p hp ⟨z,hz',hwin⟩
  have hq' : (q.1,q.2+t) ∈ S.place (words p.1) (p.2+t) := by
    rw [S.place_add]
    exact List.mem_map.mpr ⟨q,hq,rfl⟩
  have hm := hsub (show (q.1,q.2+t) ∈ placedTrack S words (D.supertile a n) from
    ⟨(p.1,p.2+t),hp',hq'⟩)
  simpa only [shift,Set.mem_ofPred_eq,add_assoc] using hm

end General

section Powered
variable {C : Finset Psc.C4StrictLiteralBinding.Pair}
variable (S : LengthSubst (Fin 3)) (P : ℕ)
variable (strict : StrictSystem (S.pow P).σ C)
local notation "D" => carrier (S.pow P) strict

/-- Actual literal top legality needs only legal raw top state words. -/
theorem top_legal_of_words (hseed : ∀ c : States C, seedLegal S (topWord c))
    (X : (D).Hull) : S.Legal (placedTrack S topWord X.val) :=
  placedTrack_legal S D topWord (fun _=>rfl) P (top_placement_inflate S P strict)
    hseed X.property.2

theorem bottom_legal_of_words (hseed : ∀ c : States C, seedLegal S (bottomWord c))
    (X : (D).Hull) : S.Legal (placedTrack S bottomWord X.val) :=
  placedTrack_legal S D bottomWord (bottom_length S P strict) P
    (bottom_placement_inflate S P strict) hseed X.property.2

variable [Nonempty (States C)]

/-- The collision now uses the actual placed top track and the
finite state-word legality hypothesis, with no supplied abstract
hull-map or semiconjugacy axiom. -/
theorem literal_collision_of_words (hP : 0<P) (hβ : 1<S.β)
    (hi : Irreducible (wordMatrix (S.pow P).σ).charpoly)
    (hn : 1< |(wordMatrix S.σ).det|)
    (hseed : ∀ c : States C, seedLegal S (topWord c)) :
    ∃ n : ℕ, 0<n ∧ ¬Injective (Psc.C4ActualPeriodicCounting.fixedTrack
      (topTrack S P strict (top_legal_of_words S P strict hseed)) P n
      (topTrack_semiconj S P strict (top_legal_of_words S P strict hseed))) :=
  literal_periodic_collision S P strict hP hβ hi hn (top_legal_of_words S P strict hseed)

/-- A genuine fork at one common raw exponent. The actual pair
realization and the intended stable relation are still premises. -/
theorem literal_fork_of_words (hP : 0<P) (hβ : 1<S.β)
    (hi : Irreducible (wordMatrix (S.pow P).σ).charpoly)
    (hn : 1< |(wordMatrix S.σ).det|)
    (ht : ∀ c : States C, seedLegal S (topWord c))
    (hb : ∀ c : States C, seedLegal S (bottomWord c))
    (rel : S.Hull → S.Hull → Prop)
    (hpair : Injective (fun x =>
      (topTrack S P strict (top_legal_of_words S P strict ht) x,
       bottomTrack S P strict (bottom_legal_of_words S P strict hb) x)))
    (hrel : ∀ x, rel (topTrack S P strict (top_legal_of_words S P strict ht) x)
      (bottomTrack S P strict (bottom_legal_of_words S P strict hb) x)) :
    ∃ n : ℕ, 0<n ∧ ∃ A B E : ↥(fixedPoints ((inflateH (S:=S))^[P*n])),
      rel A.val B.val ∧ rel A.val E.val ∧ B.val≠E.val :=
  actual_periodic_fork S P strict hP hβ hi hn
    (topTrack S P strict (top_legal_of_words S P strict ht))
    (bottomTrack S P strict (bottom_legal_of_words S P strict hb))
    (topTrack_semiconj S P strict (top_legal_of_words S P strict ht))
    (bottomTrack_semiconj S P strict (bottom_legal_of_words S P strict hb)) rel hpair hrel

end Powered
end Psc.C4LiteralTrackLegality
