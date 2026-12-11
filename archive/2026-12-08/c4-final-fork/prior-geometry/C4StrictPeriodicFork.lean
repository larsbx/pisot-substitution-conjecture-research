/- Compose actual literal tracks, exact pair recovery and full periodic
solenoid equality. Top noninjectivity is a separate spectral/counting
obligation, and same-fibre disjoint-partner uniqueness is a separate
Twin/ordinary-hull obligation. -/
import C4StrictTrackRealization
import C4PeriodicTrackFibre

set_option autoImplicit false
namespace Psc.C4StrictPeriodicFork
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization
open Psc.Binomial Psc.Reduction Psc.StrictSystem
open Psc.C4TrackExpansion Psc.C4StrictTrackRealization Psc.C4PeriodicTrackFibre

variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
variable {S : LengthSubst A}
variable {C : Finset (Words (A:=A))}
variable (h : StrictSystem S.σ C)
variable [Nonempty (States C)]
variable (ht : SeedLegal S (topWord (C:=C))) (hb : SeedLegal S (bottomWord (C:=C)))

omit [Fintype A] in
theorem top_semiconj :
    Semiconj (topTrack S h ht) (inflateH (S:=derived S h)) (inflateH (S:=S)) :=
  track_semiconj S (derived S h) topWord (fun _ => rfl) rfl (child_top S h) ht

omit [Fintype A] in
theorem bottom_semiconj :
    Semiconj (bottomTrack S h hb) (inflateH (S:=derived S h)) (inflateH (S:=S)) :=
  track_semiconj S (derived S h) bottomWord (bottom_width S h) rfl (child_bottom S h) hb

theorem iterate_disjoint (hex : ExactLengths S) (T : (derived S h).Hull) (n : ℕ) :
    Disjoint (((inflateH (S:=S))^[n] (topTrack S h ht T)).val)
      (((inflateH (S:=S))^[n] (bottomTrack S h hb T)).val) := by
  rw [← (top_semiconj h ht).iterate_right n T,← (bottom_semiconj h hb).iterate_right n T]
  exact actual_disjoint S h hex ht hb _

variable (P : PisotData S) (hR : Bijective (inflateH (S:=S)))

theorem strict_periodic_partner_same_fibre (T : (derived S h).Hull)
    {n : ℕ} (hn : 0 < n) (hT : (inflateH (S:=derived S h))^[n] T = T) :
    realize P hR (topTrack S h ht T) = realize P hR (bottomTrack S h hb T) :=
  periodic_tracks_same_fibre P hR (derived S h) topWord bottomWord
    (fun _ => rfl) (bottom_width S h) rfl (child_top S h) (child_bottom S h)
    ht hb T hn hT

/-- The fixed carrier points as actual hull objects, not symbolic seeds. -/
abbrev PeriodicCarrier (n : ℕ) :=
  {T : (derived S h).Hull // (inflateH (S:=derived S h))^[n] T = T}

include hb in
/-- Distinct periodic carrier points with equal top produce a genuine
fork with three raw periodic tilings, all in one complete solenoid
fibre. Both partners are never-coincident with the common top at every
forward inflation iterate. -/
theorem periodic_fork_of_collision (hex : ExactLengths S) {n : ℕ} (hn : 0 < n)
    {X Y : PeriodicCarrier h n} (hne : X ≠ Y)
    (he : topTrack S h ht X.val = topTrack S h ht Y.val) :
    ∃ T U V : S.Hull, U ≠ V ∧
      (inflateH (S:=S))^[n] T = T ∧ (inflateH (S:=S))^[n] U = U ∧
      (inflateH (S:=S))^[n] V = V ∧
      realize P hR T = realize P hR U ∧ realize P hR T = realize P hR V ∧
      (∀ k : ℕ, Disjoint (((inflateH (S:=S))^[k] T).val)
        (((inflateH (S:=S))^[k] U).val)) ∧
      (∀ k : ℕ, Disjoint (((inflateH (S:=S))^[k] T).val)
        (((inflateH (S:=S))^[k] V).val)) := by
  refine ⟨topTrack S h ht X.val,bottomTrack S h hb X.val,bottomTrack S h hb Y.val,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro hb'
    exact hne (Subtype.ext (actual_pair_injective S h hex ht hb (Prod.ext he hb')))
  · simpa only [X.property] using ((top_semiconj h ht).iterate_right n X.val).symm
  · simpa only [X.property] using ((bottom_semiconj h hb).iterate_right n X.val).symm
  · simpa only [Y.property] using ((bottom_semiconj h hb).iterate_right n Y.val).symm
  · exact strict_periodic_partner_same_fibre h ht hb P hR X.val hn X.property
  · rw [he]
    exact strict_periodic_partner_same_fibre h ht hb P hR Y.val hn Y.property
  · exact iterate_disjoint h ht hb hex X.val
  · rw [he]
    exact iterate_disjoint h ht hb hex Y.val

include hb in
/-- Only uniqueness of same-fibre disjoint partners is used. Existence,
continuity, and the eventual-range properties of a twin involution are
not silently assumed. This is the exact conditional TT injectivity input. -/
theorem periodic_top_injective_of_partner_unique (hex : ExactLengths S)
    (huniq : ∀ T U V : S.Hull,
      realize P hR T = realize P hR U → realize P hR T = realize P hR V →
      Disjoint T.val U.val → Disjoint T.val V.val → U = V)
    {n : ℕ} (hn : 0 < n) :
    Injective (fun X : PeriodicCarrier h n => topTrack S h ht X.val) := by
  intro X Y he
  by_contra hn'
  obtain ⟨T,U,V,hne,_,_,_,hTU,hTV,hdU,hdV⟩ :=
    periodic_fork_of_collision h ht hb P hR hex hn hn' he
  exact hne (huniq T U V hTU hTV (by simpa using hdU 0) (by simpa using hdV 0))

end Psc.C4StrictPeriodicFork
