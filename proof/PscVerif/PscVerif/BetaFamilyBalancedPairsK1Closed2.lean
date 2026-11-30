import PscVerif.BetaFamilyBalancedPairsK1Closed0

/-!
# Closedness of the `σ_1²` certificate, part 2

Chunks 2, 6, 25, 26 of the closedness check of
`PscVerif.BetaFamilyBalancedPairsK1`, by kernel evaluation (`decide +kernel`). Comparing
children of length up to 4872 needs a raised `maxRecDepth`. The parts are separate modules in
two import chains (even and odd parts), so that two build in parallel, each in its own process.

Source decision: `docs/beta-klosw-balanced-pairs-stop-go-2026-11-29.md`.
-/

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace Psc.BetaFamilyBalancedPairs.K1

theorem closed_2 : (List.range' 205 39).all closedAt = true := by
  decide +kernel

theorem closed_6 : (List.range' 326 21).all closedAt = true := by
  decide +kernel

theorem closed_25 : (List.range' 493 5).all closedAt = true := by
  decide +kernel

theorem closed_26 : (List.range' 498 4).all closedAt = true := by
  decide +kernel

end Psc.BetaFamilyBalancedPairs.K1
