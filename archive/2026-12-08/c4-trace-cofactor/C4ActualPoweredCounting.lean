/- Actual fixed-hull counts applied to the constructed literal
powered carrier. A top collision and a genuine geometric fork are
different assertions; the latter also needs ordered-pair realization
and the relation on the realized tracks. -/
import C4PoweredStrictCofactor

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Psc.C4ActualPoweredCounting

open Function Set Polynomial
open Psc.StrictSystem Psc.C4StrictLiteralBinding Psc.C4CollaredSpectrum
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.C4PoweredStrictCofactor Psc.C4ActualPeriodicCounting Psc.C4PeriodicForkGate

variable {C : Finset Psc.C4StrictLiteralBinding.Pair}
variable (S : LengthSubst (Fin 3)) (P : ℕ)
variable (strict : StrictSystem (S.pow P).σ C)

local notation "D" => carrier (S.pow P) strict

-- This instance is supplied by carrier_nonempty from strict.nonempty.
variable [Nonempty (States C)]

/-- Actual classification plus the exact cofactor spectral obstruction
forces a collision on a genuine fixed-point set of the literal
carrier. The track must commute with the same raw P-th inflation. -/
theorem actual_periodic_collision (hP : 0<P) (hβ : 1<S.β)
    (hi : Irreducible (wordMatrix (S.pow P).σ).charpoly)
    (hn : 1< |(wordMatrix S.σ).det|)
    (track : (D).Hull → S.Hull)
    (hcomm : Semiconj track (inflateH (S:=D)) ((inflateH (S:=S))^[P])) :
    ∃ n : ℕ, 0<n ∧ ¬Injective (fixedTrack track P n hcomm) := by
  let K : ℕ := 2*Fintype.card (States C)+Fintype.card (Fin 3)*Fintype.card (Fin 3)
  obtain ⟨n,hn',hs⟩ := powered_surplus_unbounded S P hP strict hi hn (K:ℝ)
  have hnat : (S.incidence^(P*n)).trace + K < ((D).incidence^n).trace := by
    exact_mod_cast hs
  have hβD : 1<(D).β := by
    change 1<S.β^P
    exact one_lt_pow₀ hβ hP.ne'
  refine ⟨n,hn',actual_collision_of_surplus track P n hP hn' hβD hβ hcomm ?_⟩
  simpa only [K,add_assoc] using hnat

/-- A true periodic fork requires the injective ordered pair and the
geometric relation. Unlike a redundant carrier parametrization,
the two resulting bottom tilings really are different. Both tracks
are fixed at the same raw exponent P*n. -/
theorem actual_periodic_fork (hP : 0<P) (hβ : 1<S.β)
    (hi : Irreducible (wordMatrix (S.pow P).σ).charpoly)
    (hn : 1< |(wordMatrix S.σ).det|)
    (top bottom : (D).Hull → S.Hull)
    (hTop : Semiconj top (inflateH (S:=D)) ((inflateH (S:=S))^[P]))
    (hBottom : Semiconj bottom (inflateH (S:=D)) ((inflateH (S:=S))^[P]))
    (rel : S.Hull → S.Hull → Prop)
    (hpair : Injective (fun x => (top x,bottom x)))
    (hrel : ∀ x, rel (top x) (bottom x)) :
    ∃ n : ℕ, 0<n ∧
      ∃ A B E : ↥(fixedPoints ((inflateH (S:=S))^[P*n])),
        rel A.val B.val ∧ rel A.val E.val ∧ B.val≠E.val := by
  obtain ⟨n,hpos,hni⟩ := actual_periodic_collision S P strict hP hβ hi hn top hTop
  let t := fixedTrack top P n hTop
  let b := fixedTrack bottom P n hBottom
  have hinj : Injective (fun x => (t x,b x)) := by
    intro x y hxy
    apply Subtype.ext
    apply hpair
    exact Prod.ext (congrArg (fun p => p.1.val) hxy) (congrArg (fun p => p.2.val) hxy)
  obtain ⟨A,B,E,hAB,hAE,hBE⟩ := fork_of_noninjective_top
    (fun a b => rel a.val b.val) t b hinj (fun x => hrel x.val) hni
  exact ⟨n,hpos,A,B,E,hAB,hAE,fun he => hBE (Subtype.ext he)⟩

end Psc.C4ActualPoweredCounting
