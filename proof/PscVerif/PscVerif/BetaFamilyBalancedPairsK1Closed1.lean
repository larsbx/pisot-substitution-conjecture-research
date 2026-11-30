import PscVerif.BetaFamilyBalancedPairsK1Data

/-!
# Closedness of the `σ_1²` certificate, part 1

Chunks 1, 9, 17, 21, 32 of the closedness check of
`PscVerif.BetaFamilyBalancedPairsK1`, by kernel evaluation (`decide +kernel`). Comparing
children of length up to 4872 needs a raised `maxRecDepth`. The parts are separate modules in
two import chains (even and odd parts), so that two build in parallel, each in its own process.

Source decision: `docs/beta-klosw-balanced-pairs-stop-go-2026-11-29.md`.
-/

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace Psc.BetaFamilyBalancedPairs.K1

theorem closed_1 : (List.range' 157 48).all closedAt = true := by
  decide +kernel

theorem closed_9 : (List.range' 389 14).all closedAt = true := by
  decide +kernel

theorem closed_17 : (List.range' 452 6).all closedAt = true := by
  decide +kernel

theorem closed_21 : (List.range' 481 5).all closedAt = true := by
  decide +kernel

theorem closed_32 : (List.range' 514 1).all closedAt = true := by
  decide +kernel

end Psc.BetaFamilyBalancedPairs.K1
