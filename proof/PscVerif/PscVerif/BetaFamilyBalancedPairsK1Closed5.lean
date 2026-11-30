import PscVerif.BetaFamilyBalancedPairsK1Closed3

/-!
# Closedness of the `σ_1²` certificate, part 5

Chunks 10, 19, 28, 29, 30 of the closedness check of
`PscVerif.BetaFamilyBalancedPairsK1`, by kernel evaluation (`decide +kernel`). Comparing
children of length up to 4872 needs a raised `maxRecDepth`. The parts are separate modules in
two import chains (even and odd parts), so that two build in parallel, each in its own process.

Source decision: `docs/beta-klosw-balanced-pairs-stop-go-2026-11-29.md`.
-/

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace Psc.BetaFamilyBalancedPairs.K1

theorem closed_10 : (List.range' 403 7).all closedAt = true := by
  decide +kernel

theorem closed_19 : (List.range' 466 7).all closedAt = true := by
  decide +kernel

theorem closed_28 : (List.range' 504 3).all closedAt = true := by
  decide +kernel

theorem closed_29 : (List.range' 507 2).all closedAt = true := by
  decide +kernel

theorem closed_30 : (List.range' 509 2).all closedAt = true := by
  decide +kernel

end Psc.BetaFamilyBalancedPairs.K1
