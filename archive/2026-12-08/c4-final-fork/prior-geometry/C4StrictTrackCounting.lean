/- The actual powered strict-carrier counting consumer.
   The archived literal child list and derived geometry are identified
   occurrence by occurrence. -/
import C4TrackControls
import C4ActualPeriodicCounting

set_option autoImplicit false
namespace Psc.C4StrictTrackCounting
open Function Set Matrix
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization
open Psc.PeriodicPartnerFixedPointHull
open Psc.Binomial Psc.Reduction Psc.StrictSystem
open Psc.C4TrackExpansion Psc.C4StrictTrackRealization Psc.C4PoweredStrictTrack
open Psc.C4TrackControls

variable (S : LengthSubst (Fin 3)) (k : ℕ)
variable {C : Finset (List (Fin 3) × List (Fin 3))}
variable (h : StrictSystem (S.pow k).σ C)

theorem literal_children_eq (p : States C) :
    (derived (S.pow k) h).σ p = Psc.C4StrictLiteralBinding.children h p := by
  exact (children_source_unique (S.pow k) h p _
    (Psc.C4StrictLiteralBinding.children_literal h p)).symm

theorem literal_incidence_eq (p q : States C) :
    (derived (S.pow k) h).incidence p q =
      (Psc.C4StrictLiteralBinding.children h q).count p := by
  unfold LengthSubst.incidence
  rw [literal_children_eq S k h q]
  simp only [List.count_eq_countP]
  congr 1
  funext a
  simp

variable [Nonempty (States C)]
variable (ht : SeedLegal (S.pow k) (topWord (C:=C)))
variable (hb : SeedLegal (S.pow k) (bottomWord (C:=C)))
variable (P : PisotData S) (hR : Bijective (inflateH (S:=S)))

include ht hb in
/-- The geometric input to TT is now the actual literal powered
carrier, rather than a hypothetical track map. The remaining
hypotheses are explicit. -/
theorem actual_powered_surplus_of_unique (hex : ExactLengths S)
    (hk : 0 < k) (hβ : 1 < S.β)
    (huniq : ∀ T U V : S.Hull,
      realize P hR T = realize P hR U → realize P hR T = realize P hR V →
      Disjoint T.val U.val → Disjoint T.val V.val → U = V)
    {n : ℕ} (hn : 0 < n) :
    ((derived (S.pow k) h).incidence^n).trace ≤
      (S.incidence^(k*n)).trace + 2*Fintype.card (States C) + 9 := by
  have hβD : 1 < (derived (S.pow k) h).β :=
    one_lt_pow₀ hβ (Nat.ne_of_gt hk)
  have hcomm := baseTop_semiconj S k h ht
  have hinj : Injective (Psc.C4ActualPeriodicCounting.fixedTrack
      (baseTop S k h ht) k n hcomm) := by
    intro X Y he
    apply powered_top_injective_of_unique S k h ht hb P hR hex hk huniq hn
    exact congrArg Subtype.val he
  simpa [Fintype.card_fin] using
    Psc.C4ActualPeriodicCounting.actual_surplus_bound
      (baseTop S k h ht) k n hk hn hβD hβ hcomm hinj

end Psc.C4StrictTrackCounting
