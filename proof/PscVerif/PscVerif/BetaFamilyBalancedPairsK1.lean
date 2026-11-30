import PscVerif.BetaFamilyBalancedPairsK1Closed0
import PscVerif.BetaFamilyBalancedPairsK1Closed1
import PscVerif.BetaFamilyBalancedPairsK1Closed2
import PscVerif.BetaFamilyBalancedPairsK1Closed3
import PscVerif.BetaFamilyBalancedPairsK1Closed4
import PscVerif.BetaFamilyBalancedPairsK1Closed5
import PscVerif.BetaFamilyBalancedPairsK1Closed6
import PscVerif.BetaFamilyBalancedPairsK1Closed7

/-!
# The balanced-pair certificate for `σ_1²`

For `k = 1` the KLOSW balanced-pair algorithm on the seed `(0y, y0)`, `y = 121`, closes after
515 pairs (`PscVerif.BetaFamilyBalancedPairsK1Data`). The membership checkers of
`PscVerif.BetaFamilyBalancedPairsData` do not scale to this size, so the certificate is checked
with the indexed checkers of `PscVerif.BetaFamilyIndexed`: closedness in 33 chunks of pairs,
spread over the modules `PscVerif.BetaFamilyBalancedPairsK1Closed0` to `…Closed7`, the other
conditions here, all by kernel evaluation (`decide +kernel`).

Lemma 8 of Kebis–Luca–Ouaknine–Scoones–Worrell and Theorem 9 remain external.

Source decision: `docs/beta-klosw-balanced-pairs-stop-go-2026-11-29.md`.
-/

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace Psc.BetaFamilyBalancedPairs.K1

open Psc.BetaFamilyBalancedPairs

theorem range_chunks : List.range 515 =
    List.range' 0 157 ++
    List.range' 157 48 ++
    List.range' 205 39 ++
    List.range' 244 24 ++
    List.range' 268 38 ++
    List.range' 306 20 ++
    List.range' 326 21 ++
    List.range' 347 22 ++
    List.range' 369 20 ++
    List.range' 389 14 ++
    List.range' 403 7 ++
    List.range' 410 2 ++
    List.range' 412 14 ++
    List.range' 426 12 ++
    List.range' 438 8 ++
    List.range' 446 4 ++
    List.range' 450 2 ++
    List.range' 452 6 ++
    List.range' 458 8 ++
    List.range' 466 7 ++
    List.range' 473 8 ++
    List.range' 481 5 ++
    List.range' 486 5 ++
    List.range' 491 1 ++
    List.range' 492 1 ++
    List.range' 493 5 ++
    List.range' 498 4 ++
    List.range' 502 2 ++
    List.range' 504 3 ++
    List.range' 507 2 ++
    List.range' 509 2 ++
    List.range' 511 3 ++
    List.range' 514 1 := by decide

theorem length_cert1 : cert1.length = 515 := by decide +kernel

theorem closedIdx_cert1 : closedIdxB 1 cert1 cS = true := by
  have h : (List.range 515).all closedAt = true := by
    rw [range_chunks]
    simp only [List.all_append, closed_0, closed_1, closed_2, closed_3, closed_4, closed_5, closed_6, closed_7,
      closed_8, closed_9, closed_10, closed_11, closed_12, closed_13, closed_14, closed_15,
      closed_16, closed_17, closed_18, closed_19, closed_20, closed_21, closed_22, closed_23,
      closed_24, closed_25, closed_26, closed_27, closed_28, closed_29, closed_30, closed_31,
      closed_32,
      Bool.and_self]
  rw [closedIdxB, length_cert1]
  exact h

theorem rank_cert1 : rankIdxB cert1 cS rS wS = true := by decide +kernel

theorem seed_cert1 : seedIdxB ([0] ++ y1, y1 ++ [0]) cert1 sS = true := by decide +kernel

theorem depth_cert1 : depthIdxB cert1 cS sS dS pS = true := by decide +kernel

/-- The KLOSW balanced-pair certificate for `σ_1²` on the seed `(0121, 1210)`. -/
theorem certificate1 : Certificate 1 ([0] ++ y1, y1 ++ [0]) cert1 :=
  certificate_of_idx (by decide) (by decide) closedIdx_cert1 letters_cert1 rank_cert1 seed_cert1
    depth_cert1

end Psc.BetaFamilyBalancedPairs.K1
