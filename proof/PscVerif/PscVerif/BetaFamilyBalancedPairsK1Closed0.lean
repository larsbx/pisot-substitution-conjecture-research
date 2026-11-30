import PscVerif.BetaFamilyBalancedPairsK1Data

/-!
# Closedness of the `σ_1²` certificate, part 0

Chunks 0, 3, 11, 14, 31 of the closedness check of
`PscVerif.BetaFamilyBalancedPairsK1`, by kernel evaluation (`decide +kernel`). Comparing
children of length up to 4872 needs a raised `maxRecDepth`. The parts are separate modules in
two import chains (even and odd parts), so that two build in parallel, each in its own process.

Source decision: `docs/beta-klosw-balanced-pairs-stop-go-2026-11-29.md`.
-/

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace Psc.BetaFamilyBalancedPairs.K1

theorem closed_0 : (List.range' 0 157).all closedAt = true := by
  decide +kernel

theorem closed_3 : (List.range' 244 24).all closedAt = true := by
  decide +kernel

theorem closed_11 : (List.range' 410 2).all closedAt = true := by
  decide +kernel

theorem closed_14 : (List.range' 438 8).all closedAt = true := by
  decide +kernel

theorem closed_31 : (List.range' 511 3).all closedAt = true := by
  decide +kernel

end Psc.BetaFamilyBalancedPairs.K1
