/- Expose the complete trace identity for the actual powered and
literal incidence matrices in one theorem, including the rational
kernel identification. -/
import C4PoweredStrictCofactor

set_option autoImplicit false
namespace Psc.C4PoweredTraceIdentity
open Polynomial Matrix
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.StrictSystem Psc.C4StrictLiteralBinding Psc.C4CollaredSpectrum
open Psc.C4PoweredStrictCofactor Psc.C4IntegralCofactor Psc.ParikhRank

theorem powered_cofactor_trace {C : Finset Psc.C4StrictLiteralBinding.Pair}
    (S : LengthSubst (Fin 3)) (P : ℕ) (strict : StrictSystem (S.pow P).σ C)
    (hi : Irreducible (wordMatrix (S.pow P).σ).charpoly) :
    ∃ f : ℤ[X], f.Monic ∧
      ((carrier (S.pow P) strict).incidence.map (Nat.cast : ℕ → ℤ)).charpoly =
        ((S.incidence^P).map (Nat.cast : ℕ → ℤ)).charpoly * f ∧
      f.map (Int.castRingHom ℚ) =
        (Psc.KernelCofactor.kerRestrict
          (pcQ_ncQ (strict.toChildSystem (S.pow P).ne_nil))).charpoly ∧
      ∀ n : ℕ, ((f.map (Int.castRingHom ℂ)).roots.map (fun z=>z^n)).sum =
        (((carrier (S.pow P) strict).incidence^n).trace:ℂ)-
          ((S.incidence^(P*n)).trace:ℂ) := by
  obtain ⟨f,hf,hfactor,hkernel⟩ := carrier_cofactor (S.pow P) strict hi
  refine ⟨f,hf,?_,hkernel,?_⟩
  · rw [← powered_incidence S P]
    exact hfactor
  · intro n
    have ht := cofactor_trace (S.pow P).incidence (carrier (S.pow P) strict).incidence
      f hf hfactor n
    rw [powered_incidence,← pow_mul] at ht
    exact ht

end Psc.C4PoweredTraceIdentity
