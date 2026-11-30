# Quint finite models for the beta-numeration route (2026-11-28)

Status: finite-domain evidence for stated boxes and parameters, replayed with exact integer arithmetic. It corroborates, and does not replace, the universal Lean theorems. No PSC claim, ledger entry, vendor pin or theorem status changes.

Model [`proof/quint/BetaNumeration.qnt`](../proof/quint/BetaNumeration.qnt); runner [`tools/check_beta_numeration_quint.py`](../tools/check_beta_numeration_quint.py); CI [`beta-numeration-quint.yml`](../.github/workflows/beta-numeration-quint.yml).

## Assumptions and hypotheses

Elements `u + v√D` are compared through the integer sign function `sgn`, so no floating point enters. Golden points are pairs `(a, b)` for `a + bφ` with `a, b ∈ [-4, 4]`. Metallic carries are pairs `(a, b)` for `a + bβ_m`, with `m ∈ {1, …, 6}` and box `[-(2m+6), 2m+6]²`. The model imports nothing from Lean.

## What is checked

| Module | Test | Finite statement | Lean counterpart |
| --- | --- | --- | --- |
| `GoldenOrbit` | `candidateStatesTest` | the box points in `[0, φ]` with conjugate in `[-φ², φ²]` are exactly `0, 1, φ⁻¹, φ, 2-φ` | `BetaGoldenMultiplicity.five` |
| | `cycleStatesTest` | the box points on a cycle of the remainder graph are exactly `0, φ⁻¹, 1, φ` | `isT_of_cycle` |
| | `closedSetTest`, `exactTransitionsTest` | `{0, φ⁻¹, 1, φ}` is closed, with transitions `0→0`, `φ⁻¹→{1,0}`, `1→{φ,φ⁻¹}`, `φ→φ` | `next_of_*`, `isT_succ` |
| | `entryTest` | `0` is entered only from `{0, φ⁻¹}`, `φ` only from `{1, φ}` | the first-visit step of `expansions_infinite` |
| | `twoMinusPhiTest` | `2 - φ` moves only to `φ⁻¹` and lies on no cycle | `isT_of_cycle`, last case |
| `MetallicCarry` | `everyBoundedStateContinuesTest` | every box state with `|z| ≤ 1 + r` has a successor in the set | the real-interval continuation behind `value_eq_iff_bounded` |
| | `sevenReachableStatesTest` | for each `m ≤ 6`, exactly 7 states are reachable from `(0,0)`: `0, ±1, ±r, ±(1+r)`, that is `(0,0), (±1,0), (-m,1), (1-m,1), (m,-1), (m-1,-1)` | `value_eq_iff_seven`, `seven_reachable` (every `m`) |
| | `collision100Test`, `metallicCollisionTest` | `100/011` (`m = 1`) and `a 0 c / (a-1) m (c+1)` (`m ≥ 2`) return the carry to `(0,0)` | `carry_100_011`, `value_carry` |
| `BetaAdversarial` | `conjugateBoundIsSharpTest` | `2 - φ` meets the conjugate bound with equality | negative control of the multiplicity note |
| | `unboundedCarryRejectedTest` | `1 0^∞` against `0^∞` leaves the state set | negative control of the carry note |
| | `forcedDigitTest`, `nonVacuousStatesTest` | the digit at `2 - φ` is forced to `0`; each state set has more than 7 elements | — |
| `BalancedPairs` (2026-11-29) | `seedCalibrationTest` | `σ_k`, the table of `σ_1²`, the seeds `(0y, y0)` for `k = 2, 6` and one factorisation | `s1`, `sq`, `y_k`, `split` |
| | `certificateReplayTest` | for `k = 2, …, 6` the closure of the seed factors under the lifted `σ_k²`, recomputed from the substitution alone, has 131, 63, 51, 51, 51 pairs and is closed, balanced and coincident | `Data.certificate_k` |
| | `refusalNonVacuousTest` | a non-coincident pair, an unbalanced pair and a wrong size are refused | — |
| `BalancedPairFamily` (2026-11-29) | `familyBeyondLeanTest` | for `k = 7, 8` the closure has 51 pairs and is closed, balanced and coincident | none (beyond the Lean range) |
| `BalancedPairK1` (2026-11-30) | `k1ReplayTest` | for `k = 1` the closure, recomputed from `σ_1` alone by frontier expansion (16 rounds; depth 15), has 515 pairs and is closed, balanced and coincident within 3 rounds (rank 2) | `K1.certificate1` |

## Evidence and replay

```sh
python3 tools/check_beta_numeration_quint.py --output "$OUT"
```

The runner pins Quint `0.33.1`, the `typescript` backend and seed `20261128`. It checks the declared test inventory against the source, runs every test, and requires each of eleven mutants to fail its named assertion with `QNT508`. It binds the model and runner digests and the Git revision in `quint-receipt.json`, and refuses a stale or changed source. Local run on this branch: 21 tests passed, 11 mutants rejected (2026-11-30; 20 and 9 before `BalancedPairK1`, 16 and 5 before the balanced-pair modules).

## Negative controls

The eleven mutants: dropping the lower conjugate bound, flipping the digit sign in the remainder step, ignoring the return in the cycle test, transposing the carry transition, tightening the carry bound to `|z| ≤ r`; and, for the balanced pairs, changing `σ_k(2)` from `001` to `010`, replacing the seed `(0y, y0)` by `(0y, 0y)`, requiring every child (instead of some child) to reach a coincidence, and truncating the closure to two rounds; for `k = 1`, truncating the frontier closure to eight rounds and the coincidence search to one round.

Two balanced-pair mutants were discarded. Cutting when the counts of letters 0 and 1 agree is *equivalent* to the full test: on equal-length prefixes the count of letter 2 then agrees too. Cutting on letter 0 alone fails with an index error (`QNT510`), not with the assertion, so it does not count.

A side finding from the mutation run: loosening the upper carry bound from `1 + r` to `2 + r` does not change the live or reachable states. States above `1 + r` diverge under `z ↦ βz - m`, whose fixed point is `1 + r`, and are pruned as non-live. The mutant that loosened the bound therefore survived and was replaced by the tightening mutant.

## Non-claims / remaining gaps

- The seven-state count is a Lean theorem for every `m` (`value_eq_iff_seven`, `seven_reachable`); this model is an independent replay for `m ≤ 6`.
- The balanced-pair replay is finite evidence for `k = 2, …, 8`. The Lean certificates cover every `k ≥ 1` (`certificate_pos`, 2026-11-30). The replay covers `k = 1, …, 8` (`k = 1` since 2026-11-30, about 40 s on the TypeScript backend; the round-by-round closure took 177 s for the size alone). The replay computes the factorisation by prefix count vectors, as the Lean `splitGo` does, but shares no code or data with Lean.
- The golden checks are confined to the coordinate box; their universal versions are the Lean theorems in the table.
