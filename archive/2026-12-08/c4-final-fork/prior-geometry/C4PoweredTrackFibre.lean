/- Power-to-base hull transport: using a powered carrier does not change
the raw period name or replace the raw solenoid by an unrelated one. -/
import C4PeriodicTrackFibre
import PscVerif.PeriodicPartnerEvenTails

set_option autoImplicit false
namespace Psc.C4PoweredTrackFibre
open Function Set Matrix
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerEvenTails Psc.PeriodicPartnerRealization
open Psc.C4TrackExpansion Psc.C4PeriodicTrackFibre

variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
variable (S : LengthSubst A)

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem supertile_pow (k n : ℕ) (a : A) :
    (S.pow k).supertile a n = S.supertile a (k*n) := by
  unfold LengthSubst.supertile
  have he : (S.pow k).inflate = S.inflate^[k] := funext (inflate_pow (L:=S) k)
  rw [he,← iterate_mul]

/-- A legal tiling for a power is a legal tiling for the original
substitution, using the identical labelled tiles and positions. -/
def toBase (k : ℕ) (T : (S.pow k).Hull) : S.Hull := by
  refine ⟨T.val,T.property.1,?_⟩
  intro R
  obtain ⟨a,n,t,ht⟩ := T.property.2 R
  refine ⟨a,k*n,t,fun p hp hw => ?_⟩
  rw [← supertile_pow S k n a]
  exact ht p hp hw

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem toBase_injective (k : ℕ) : Injective (toBase S k) := by
  intro T U he
  exact Subtype.ext (congrArg (fun V : S.Hull => V.val) he)

theorem toBase_semiconj (k : ℕ) :
    Semiconj (toBase S k) (inflateH (S:=S.pow k)) ((inflateH (S:=S))^[k]) := by
  intro T
  apply Subtype.ext
  change (S.pow k).inflate T.val = (((inflateH (S:=S))^[k]) (toBase S k T)).val
  rw [hull_iterate_val,inflate_pow]
  rfl

theorem toBase_periodic (k n : ℕ) (T : (S.pow k).Hull)
    (hp : (inflateH (S:=S.pow k))^[n] T = T) :
    (inflateH (S:=S))^[k*n] (toBase S k T) = toBase S k T := by
  have he := (toBase_semiconj S k).iterate_right n T
  rw [hp,← iterate_mul] at he
  exact he.symm

theorem toBase_origin (k : ℕ) (T : (S.pow k).Hull) :
    (origin (toBase S k T)).2 = (origin T).2 := by
  have h : origin (toBase S k T) = origin T := by
    apply tileAt_eq
    · exact (tileAt_spec T 0).1
    · exact (tileAt_spec T 0).2
  exact congrArg Prod.snd h

variable (P : PisotData S) (hR : Bijective (inflateH (S:=S)))

/-- The two tracks of an actual power-carrier periodic point have
equal base solenoid histories at raw period k*n. No recognizability
or PisotData for the powered hull is required in this transport. -/
theorem powered_tracks_same_base_fibre {C : Type*} [Nonempty C]
    (k : ℕ) (hk : 0 < k) (D : LengthSubst C) (f g : C → List A)
    (hf : ∀ c, ((f c).map (S.pow k).ℓ).sum = D.ℓ c)
    (hg : ∀ c, ((g c).map (S.pow k).ℓ).sum = D.ℓ c)
    (hβ : D.β = (S.pow k).β)
    (hfw : ∀ c, (D.σ c).flatMap f = (f c).flatMap (S.pow k).σ)
    (hgw : ∀ c, (D.σ c).flatMap g = (g c).flatMap (S.pow k).σ)
    (hfs : SeedLegal (S.pow k) f) (hgs : SeedLegal (S.pow k) g)
    (T : D.Hull) {n : ℕ} (hn : 0 < n)
    (hT : (inflateH (S:=D))^[n] T = T) :
    realize P hR (toBase S k (track (S.pow k) D f hf hβ hfw hfs T)) =
      realize P hR (toBase S k (track (S.pow k) D g hg hβ hgw hgs T)) := by
  have hfper := (track_semiconj (S.pow k) D f hf hβ hfw hfs).iterate_right n T
  have hgper := (track_semiconj (S.pow k) D g hg hβ hgw hgs).iterate_right n T
  rw [hT] at hfper hgper
  obtain ⟨v,hv,hpos⟩ := origin_difference_of_tracks (S:=S.pow k) D f g hf hg hβ hfw hgw hfs hgs T
  apply Eq.symm
  apply same_realize_of_periodic_lattice_difference P hR (Nat.mul_pos hk hn)
    (toBase_periodic S k n _ hfper.symm) (toBase_periodic S k n _ hgper.symm) hv
  rw [toBase_origin,toBase_origin]
  exact hpos

end Psc.C4PoweredTrackFibre
