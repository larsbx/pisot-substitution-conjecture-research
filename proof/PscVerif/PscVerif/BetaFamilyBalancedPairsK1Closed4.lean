import PscVerif.BetaFamilyBalancedPairsK1Closed2

/-!
# Closedness of the `σ_1²` certificate, part 4

Chunks 8, 12, 13, 15, 24 of the closedness check of
`PscVerif.BetaFamilyBalancedPairsK1`, by kernel evaluation (`decide +kernel`). Comparing
children of length up to 4872 needs a raised `maxRecDepth`. The parts are separate modules in
two import chains (even and odd parts), so that two build in parallel, each in its own process.

Source decision: `docs/beta-klosw-balanced-pairs-stop-go-2026-11-29.md`.
-/

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace Psc.BetaFamilyBalancedPairs.K1

theorem closed_8 : (List.range' 369 20).all closedAt = true := by
  decide +kernel

theorem closed_12 : (List.range' 412 14).all closedAt = true := by
  decide +kernel

theorem closed_13 : (List.range' 426 12).all closedAt = true := by
  decide +kernel

theorem closed_15 : (List.range' 446 4).all closedAt = true := by
  decide +kernel

theorem closed_24 : (List.range' 492 1).all closedAt = true := by
  decide +kernel

end Psc.BetaFamilyBalancedPairs.K1
