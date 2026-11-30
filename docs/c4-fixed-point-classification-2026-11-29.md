# Fixed tilings are classified by their origin seeds

**Status:** Lean constructs, at every positive power `n`, the equivalence between the tilings
of the legal hull fixed by `inflateHⁿ` and the finite seed type `FixedSeed S n`. This holds
for every length substitution on a finite nonempty alphabet with `β > 1`.

Consequences:
- The hull fixed-point count `hull_count` holds with no classification premise.
- The parity theorem `hull_parity` keeps only the complete periodic range and the commuting
  free twin as hypotheses.

This closes the first Lean item of the roadmap's parity row and the first gap of the
[parity review](c4-nonunit-parity-lean-review-2026-11-21.md). No external input is used.
Independent human review is pending. C4 and PSC remain open; no governed claim changes.

Starting revision: `main@e44cf979`.
[Source decision](c4-fixed-point-classification-stop-go-2026-11-29.md).

## Work shown

Module [`PeriodicPartnerFixedPointClassification.lean`](../proof/PscVerif/PscVerif/PeriodicPartnerFixedPointClassification.lean).

| Lean | Statement |
| --- | --- |
| `off`, `off_succ`, `off_lt`, `off_injective`, `mem_place_iff` | positions in a placed word: `q ∈ place w x ↔ ∃ i, q = (w[i], x + off w i)`, with strictly increasing offsets |
| `exhaust`, `eq_of_seed`, `eq_of_seed'` | for `β > 1`, two inflation-fixed tilings containing a common seed that tiles an interval around `0` are equal |
| `single_tilesOn`, `pair_tilesOn` | the one-tile and two-tile seeds tile their intervals |
| `first_fixed`, `last_fixed` | at a vertex origin of a fixed tiling, the first-letter map fixes the tile starting at `0` and the last-letter map fixes the tile ending at `0` |
| `interior_occurrence` | an interior origin tile `(a, x)` is an interior occurrence `i` of `a` in `σ(a)` with `x = β x + off i` |
| `Rel`, `rel_exists`, `rel_unique`, `rel_inj`, `rel_surj` | the seed relation at `σⁿ`: every fixed tiling has a seed, the seed is unique, a shared seed forces equal tilings, and every seed is realized by `periodic_hull_of_seed` |
| `toSeed_bijective`, `card_interior`, `posSeedEquiv` | the bijection to position seeds; interior positions are counted by `count` on `tail.dropLast` |
| `classify` | `fixedPoints (inflateH^[n]) ≃ FixedSeed S n` |
| `hull_count` | Lemma N on the hull, with no premise beyond `β > 1`, `n > 0` |
| `hull_parity` | `hull_parity_of_classification` with `classify` discharged |

Every compiled declaration uses only `propext`, `Classical.choice` and `Quot.sound`.

## Non-claims / remaining gaps

The other items of the parity row are unchanged:
- the concrete twin and original-hull identifications;
- the complete periodic range from Theorem E;
- the signed factor and dimension inputs of Lemma S+.

Graph construction, hull cohomology and word-rigidity assembly remain written deductions.
