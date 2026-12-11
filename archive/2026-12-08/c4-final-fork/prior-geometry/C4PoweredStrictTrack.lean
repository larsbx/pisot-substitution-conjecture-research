/- The actual P-step carrier maps into the base hull. The counting
   consumer receives the same raw period P*n and the same top states. -/
import C4StrictPeriodicFork
import C4PoweredTrackFibre

set_option autoImplicit false
namespace Psc.C4PoweredStrictTrack
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization
open Psc.Binomial Psc.Reduction Psc.StrictSystem
open Psc.C4TrackExpansion Psc.C4StrictTrackRealization
open Psc.C4StrictPeriodicFork Psc.C4PoweredTrackFibre

variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
variable (S : LengthSubst A) (k : ℕ)
variable {C : Finset (Words (A:=A))} (h : StrictSystem (S.pow k).σ C)
variable [Nonempty (States C)]
variable (ht : SeedLegal (S.pow k) (topWord (C:=C)))
variable (hb : SeedLegal (S.pow k) (bottomWord (C:=C)))

def baseTop : (derived (S.pow k) h).Hull → S.Hull :=
  toBase S k ∘ topTrack (S.pow k) h ht

def baseBottom : (derived (S.pow k) h).Hull → S.Hull :=
  toBase S k ∘ bottomTrack (S.pow k) h hb

theorem baseTop_semiconj :
    Semiconj (baseTop S k h ht) (inflateH (S:=derived (S.pow k) h))
      ((inflateH (S:=S))^[k]) := by
  intro T
  change toBase S k (topTrack (S.pow k) h ht (inflateH T)) =
    ((inflateH (S:=S))^[k]) (toBase S k (topTrack (S.pow k) h ht T))
  rw [top_semiconj h ht T]
  exact toBase_semiconj S k _

theorem baseBottom_semiconj :
    Semiconj (baseBottom S k h hb) (inflateH (S:=derived (S.pow k) h))
      ((inflateH (S:=S))^[k]) := by
  intro T
  change toBase S k (bottomTrack (S.pow k) h hb (inflateH T)) =
    ((inflateH (S:=S))^[k]) (toBase S k (bottomTrack (S.pow k) h hb T))
  rw [bottom_semiconj h hb T]
  exact toBase_semiconj S k _

omit [Fintype A] [Nonempty A] [Nonempty (States C)] in
theorem base_pair_injective (hex : ExactLengths S) :
    Injective (fun T : (derived (S.pow k) h).Hull =>
      (baseTop S k h ht T,baseBottom S k h hb T)) := by
  intro T U he
  apply actual_pair_injective (S.pow k) h (show ExactLengths (S.pow k) from hex) ht hb
  exact Prod.ext (toBase_injective S k (congrArg Prod.fst he))
    (toBase_injective S k (congrArg Prod.snd he))

omit [Fintype A] [Nonempty A] [Nonempty (States C)] in
theorem base_disjoint (hex : ExactLengths S) (T : (derived (S.pow k) h).Hull) :
    Disjoint (baseTop S k h ht T).val (baseBottom S k h hb T).val :=
  actual_disjoint (S.pow k) h (show ExactLengths (S.pow k) from hex) ht hb T

variable (P : PisotData S) (hR : Bijective (inflateH (S:=S)))

theorem base_periodic_same_fibre (hk : 0 < k)
    (T : (derived (S.pow k) h).Hull) {n : ℕ} (hn : 0 < n)
    (hT : (inflateH (S:=derived (S.pow k) h))^[n] T = T) :
    realize P hR (baseTop S k h ht T) = realize P hR (baseBottom S k h hb T) :=
  powered_tracks_same_base_fibre S P hR k hk (derived (S.pow k) h)
    topWord bottomWord (fun _ => rfl) (bottom_width (S.pow k) h) rfl
    (child_top (S.pow k) h) (child_bottom (S.pow k) h) ht hb T hn hT

include hb in
/-- Exactly the top-track injection required by the actual periodic
counting lemma, under same-base-fibre disjoint-partner uniqueness. -/
theorem powered_top_injective_of_unique (hex : ExactLengths S) (hk : 0 < k)
    (huniq : ∀ T U V : S.Hull,
      realize P hR T = realize P hR U → realize P hR T = realize P hR V →
      Disjoint T.val U.val → Disjoint T.val V.val → U = V)
    {n : ℕ} (hn : 0 < n) :
    Injective (fun X : PeriodicCarrier h n => baseTop S k h ht X.val) := by
  intro X Y he
  change baseTop S k h ht X.val = baseTop S k h ht Y.val at he
  apply Subtype.ext
  apply base_pair_injective S k h ht hb hex
  refine Prod.ext he (huniq (baseTop S k h ht X.val) _ _ ?_ ?_ ?_ ?_)
  · exact base_periodic_same_fibre S k h ht hb P hR hk X.val hn X.property
  · change realize P hR (baseTop S k h ht X.val) = realize P hR (baseBottom S k h hb Y.val)
    rw [he]
    exact base_periodic_same_fibre S k h ht hb P hR hk Y.val hn Y.property
  · exact base_disjoint S k h ht hb hex X.val
  · change Disjoint (baseTop S k h ht X.val).val (baseBottom S k h hb Y.val).val
    rw [he]
    exact base_disjoint S k h ht hb hex Y.val

end Psc.C4PoweredStrictTrack
