/- Actual fixed-tiling classification supplies the endpoint corrections
in TT. The derived-carrier track realization and the analytic
power-sum-to-root bound remain explicit separate dependencies. -/
import PscVerif.PeriodicPartnerFixedPointClassification
import C4PeriodicForkGate
import C4StrictLiteralBinding

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Psc.C4ActualPeriodicCounting
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerFixedPointParity Psc.PeriodicPartnerFixedPointHull
open Psc.PeriodicPartnerFixedPointClassification Psc.C4PeriodicForkGate

/-- Use the actual source-bound classification, not an upper bound on
a symbolic window approximation. Applies to any finite nonempty
alphabet, including the carrier alphabet. -/
theorem hull_fixed_bounds {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (S : LengthSubst α) (hβ : 1<S.β) {n : ℕ} (hn : 0<n) :
    (S.incidence^n).trace≤Nat.card (fixedPoints ((inflateH (S:=S))^[n]))+2*Fintype.card α ∧
    Nat.card (fixedPoints ((inflateH (S:=S))^[n]))≤(S.incidence^n).trace+
      Fintype.card α*Fintype.card α := by
  exact fixed_count_bounds _ _ _ _ _ _ (hull_count (S:=S) hβ hn)
    (Finset.card_le_univ _) (Finset.card_le_univ _)
    (by simpa [Fintype.card_prod] using
      (Finset.card_le_univ
        (fixedSeams S.lastLetter (PeriodicPartnerFixedPointHull.firstLetter S) (legalSeams S) n)))

variable {α C : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype C] [DecidableEq C] [Nonempty C]
variable {S : LengthSubst α} {D : LengthSubst C}

/-- A carrier period n maps to the *same actual power P*n* of the raw
inflation. No appeal to symbolic fixed words or equal period names. -/
def fixedTrack (track : D.Hull→S.Hull) (P n : ℕ)
    (h : Semiconj track (inflateH (S:=D)) ((inflateH (S:=S))^[P])) :
    ↥(fixedPoints ((inflateH (S:=D))^[n]))→
      ↥(fixedPoints ((inflateH (S:=S))^[P*n])) :=
  fun x=>⟨track x.val,by
    have he := h.iterate_right n x.val
    rw [← Function.iterate_mul] at he
    exact he.symm.trans (congrArg track x.property)⟩

/-- TT's finite counting step using the genuine fixed-point sets of
the two length substitutions. The only track premise is injectivity
on these actual periodic points. -/
theorem actual_surplus_bound (track : D.Hull→S.Hull)
    (P n : ℕ) (hP : 0<P) (hn : 0<n)
    (hβD : 1<D.β) (hβS : 1<S.β)
    (hcomm : Semiconj track (inflateH (S:=D)) ((inflateH (S:=S))^[P]))
    (hinj : Injective (fixedTrack track P n hcomm)) :
    (D.incidence^n).trace≤(S.incidence^(P*n)).trace+
      2*Fintype.card C+Fintype.card α*Fintype.card α := by
  let eD := classify (S:=D) hβD hn
  let eS := classify (S:=S) hβS (Nat.mul_pos hP hn)
  letI : Finite (fixedPoints ((inflateH (S:=D))^[n])) :=
    Finite.of_equiv (FixedSeed D n) eD.symm
  letI : Finite (fixedPoints ((inflateH (S:=S))^[P*n])) :=
    Finite.of_equiv (FixedSeed S (P*n)) eS.symm
  letI := Fintype.ofFinite (fixedPoints ((inflateH (S:=D))^[n]))
  letI := Fintype.ofFinite (fixedPoints ((inflateH (S:=S))^[P*n]))
  apply trace_surplus_bound (fixedTrack track P n hcomm) hinj
  · simpa only [Nat.card_eq_fintype_card] using (hull_fixed_bounds D hβD hn).1
  · simpa only [Nat.card_eq_fintype_card] using
      (hull_fixed_bounds S hβS (Nat.mul_pos hP hn)).2

theorem actual_collision_of_surplus (track : D.Hull→S.Hull)
    (P n : ℕ) (hP : 0<P) (hn : 0<n)
    (hβD : 1<D.β) (hβS : 1<S.β)
    (hcomm : Semiconj track (inflateH (S:=D)) ((inflateH (S:=S))^[P]))
    (hs : (S.incidence^(P*n)).trace+2*Fintype.card C+
      Fintype.card α*Fintype.card α<(D.incidence^n).trace) :
    ¬Injective (fixedTrack track P n hcomm) :=
  fun hi=>not_le_of_gt hs (actual_surplus_bound track P n hP hn hβD hβS hcomm hi)

end Psc.C4ActualPeriodicCounting
