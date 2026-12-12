/- Conditional nonhomeomorphism consumer for actual ordinary legal hulls.
   Retains archived H4's expansion, common all-letter placed primitivity and
   bijective-inflation (recognizability) hypotheses for both substitutions. -/
import H4CechHomeomorphism
import H4Closure

set_option autoImplicit false

namespace Psc.H4Nonhomeomorphism

open Function Module
open Psc.BDCohomology Psc.H4Cech
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology

variable {α γ : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype γ] [DecidableEq γ] [Nonempty γ]

/-- No homeomorphism of the actual ordinary legal hulls can exist when the
    respective H3 model dimensions differ and H4's hypotheses are satisfied.
    The finite rank calculations themselves are separate obligations. -/
theorem no_homeomorph_of_BDH1_finrank_ne
    (S : LengthSubst α) (T : LengthSubst γ)
    (hβS : 1 < S.β) (hβT : 1 < T.β)
    {i j : ℕ}
    (hprimS : ∀ a c, ∃ t, (a,t) ∈ S.supertile c i)
    (hprimT : ∀ a c, ∃ t, (a,t) ∈ T.supertile c j)
    (hRS : Bijective (inflateH (S:=S)))
    (hRT : Bijective (inflateH (S:=T)))
    (hne : finrank ℚ (BDH1 (ofSubst S)) ≠ finrank ℚ (BDH1 (ofSubst T))) :
    ¬ Nonempty (LocalHull S ≃ₜ LocalHull T) :=
  no_homeomorph_of_model_finrank_ne
    (Psc.H4Closure.h4 S hβS hprimS hRS)
    (Psc.H4Closure.h4 T hβT hprimT hRT) hne

end Psc.H4Nonhomeomorphism
