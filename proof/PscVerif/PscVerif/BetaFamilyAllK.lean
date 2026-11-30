import PscVerif.BetaFamilyUniform
import PscVerif.BetaFamilyBalancedPairsK1

/-!
# The balanced-pair certificate for every `k ≥ 1`

`certificate_all` of `PscVerif.BetaFamilyUniform` covers `k ≥ 2`; the indexed certificate of
`PscVerif.BetaFamilyBalancedPairsK1` covers `k = 1`. KLOSW Lemma 8 and Theorem 9 remain
external.

Source decision: `docs/beta-klosw-balanced-pairs-stop-go-2026-11-29.md`.
-/

set_option autoImplicit false

namespace Psc.BetaFamilyUniform

open Psc.BetaFamilyBalancedPairs

/-- The balanced-pair certificate holds for every `k ≥ 1`. -/
theorem certificate_pos (k : Nat) (hk : 1 ≤ k) :
    ∃ G, Certificate k ([0] ++ yk k, yk k ++ [0]) G := by
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | h2
  · exact ⟨_, K1.certificate1⟩
  · exact certificate_all k h2

end Psc.BetaFamilyUniform
