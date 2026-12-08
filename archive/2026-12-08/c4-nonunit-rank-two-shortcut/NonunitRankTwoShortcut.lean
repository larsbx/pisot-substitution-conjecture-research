/- Candidate only, outside the governed proof bank. Composes #702's actual rank-two
   constructors with #692's rectangle origin through the determinant discharge. -/
import NonunitRankTwoBridge
import C4RankTwoNonunitAssembly

set_option autoImplicit false
namespace Psc.NonunitRankTwoShortcut
open Function Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.C4RankTwoNonunitAssembly Psc.NonunitRankTwoBridge

/-- At #702's exact scope, actual coincidence rank two does not occur. -/
theorem not_rankTwo_nonunit (S : LengthSubst (Fin 3)) (data : PisotData S)
    (hR : Bijective (inflateH (S := S))) (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a, t) ∈ S.supertile c e)
    (hi : Irreducible (Psc.C4CollaredSpectrum.wordMatrix S.σ).charpoly)
    (hn : 1 < |(Psc.C4CollaredSpectrum.wordMatrix S.σ).det|) :
    ¬ RankTwo S data hR :=
  not_of_twin_eventualRange hβ hi (twin_rankTwo_nonunit S data hR hβ hprim hi hn)
    (rankTwo_eventualRange S data hR hβ hprim hi hn)

end Psc.NonunitRankTwoShortcut
