# Theorem E and Theorem R (items 1–3) on the legal hull

**Status:** Lean proves Theorem E in both orientations and items 1–3 of Theorem R, with the
parity conclusion, on the actual legal hull of every ternary length substitution with
`β > 1`. The geometric inputs are two named structures:
- **`Twin`:** the twin involution's properties;
- **`EventualRange`:** the eventual-range graph facts and the Theorem H3 cycle bound.

The twin is not constructed and Lemma S+ (item 4) is not formalized; the
[source decision](c4-hull-theorem-r-stop-go-2026-11-30.md) records why. Independent human
review is pending. C4 and PSC remain open; no governed claim changes.

Starting revision: `main@e44cf979`.

## Work shown

Module [`PeriodicPartnerHullTheoremR.lean`](../proof/PscVerif/PscVerif/PeriodicPartnerHullTheoremR.lean).

| Lean | Statement | Input |
| --- | --- | --- |
| `leftBranchExistence` | distinct left-asymptotic tilings agree on `(-∞, y)` and start with different tiles at `y`. Take the infimum `y` of the starts of disagreeing tiles. A common tile through `y` would extend the agreement past `y`, and a differing one starts at `y` in both tilings. | none |
| `left_periodic_ray` | periodic tilings ending with the same tile at `0` agree on `(-∞, 0)` | none |
| `seam_tiling` | every eventual edge `ba` is the origin seam of a periodic tiling, from the [fixed-tiling classification](c4-fixed-point-classification-2026-11-29.md) at the power `3!` | none |
| `theoremE_right` | injective `g_R` ⇒ at most one periodic letter of `g_R` | `Twin`, `EventualRange` |
| `theoremE_left` | injective `g_L` ⇒ at most one periodic letter of `g_L`; the mirror through `PeriodicPartnerReflection`, with origin starts and ends identified | `Twin`, `EventualRange` |
| `theoremR` | both endpoint maps non-injective with two periodic letters each; all four seams legal; `tr(Mⁿ)` even for `n > 0`; `det M` even; `χ_M ≡ X³` or `X(X+1)²` mod 2 | `Twin`, `EventualRange` |

The proof of Theorem E follows the note step for step:
1. The graph step gives two edges sharing a vertex.
2. Their seam tilings are periodic and asymptotic on the shared side.
3. Their twins are asymptotic and periodic.
4. Injectivity puts the twins' branch at the origin.
5. That contradicts vertex-disjointness.

Theorem R then combines Theorem E with `complete_range_of_edge_bound` and the
unconditional `hull_parity`. Every compiled declaration uses only `propext`,
`Classical.choice` and `Quot.sound`.

## Foundations

The [foundations note](c4-rank-two-research-path-and-foundations-2026-11-30.md) derives
the `Twin` fields `involutive`, `free` and `commute` from Lemma 13's statement
(`twinOfLemma13`). It also identifies `EventualRange.cycle` with `dim H¹(ER; ℚ) ≥ 1`
(`cycle_iff_finrank_H1`).

## Non-claims / remaining gaps

1. **The twin is an input.** Its construction needs coincidence rank, the stack relation and
   Barge's Lemmas 13–14. Exact preservation of asymptotic pairs is taken directly. The note
   derives it from continuity of `ι` and (R3).
2. **`EventualRange` is an input.** It packages Lemma 7(2) and the Theorem H3 cycle bound,
   which is written and cohomological.
3. **Item 4 (`χ_M ≡ X³`)** needs Lemma S+, whose inputs are tiling-space cohomology. Its
   algebraic consequence `cube_zero_of_signed_factors` is in Lean; its hypotheses are not.
4. Excluding nonunit rank two on the residue remains open.
