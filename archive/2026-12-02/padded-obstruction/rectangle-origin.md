# Geometry of literal padded rectangles: the origin separator

Status: archived continuation of obligation (4), proposed against
`main@ba108452ac5243fab864c19b259f17671d007c70` (merged #689, December 5).
Outside the governed proof bank. The geometry-to-`RectangleOrigin` transfer
has been locally Lean-checked using the repository's exact literal
factorization proposition as an explicit argument. The spectral binding is
a separate candidate: all eight specialized endpoints also pass a
local kernel replay of the source-extracted dependency slice. The full
unmodified-source spectral build has not been replayed locally because
the earlier `LieWeights` dependency was killed by the resource limit.
The exact hosted gate remains pending. No independent review or governed
claim promotion.

## Work shown

### Assumptions and hypotheses

- A `LengthSubst` has nonempty images and strictly positive tile lengths; the
  length eigenvector and inflation agree with the repository's half-open
  tiling supports. Its original dilation satisfies `1 < S.β`.
- Four hull tilings `U i j`, indexed by `Fin 2 × Fin 2`, each belong to
  `periodicPts inflateH`. The two tilings in every row are exactly
  left-asymptotic and the two in every column exactly right-asymptotic.
  Exact agreement is equality of membership of whole labelled tiles meeting
  the ray. No independent recentering is used.
- Only `U 0 0 ≠ U 0 1` and `U 0 0 ≠ U 1 0` are needed to locate and
  uniquely determine the cut. Other row/column distinctness is not assumed.
- The algebraic specialization uses `Fin 3` and the **original** incidence
  `M = S.incidence.map (Nat.cast : ℕ → ℚ)` with
  `Irreducible M.charpoly` and `1 < ‖(M.det : ℂ)‖`, exactly as in #689.
  There is no irreducibility hypothesis on `M^n`, no modulo-two premise
  and no cohomological identification hidden in this step.
- The seam-twin contradiction uses the existing `Twin S` contract and four
  distinct-corner eventual edges (distinct labels in both directions);
  the final conditional consumer also uses `EventualRange S`. These remain
  named inputs. See the [source decision](../../../docs/c4-rectangle-origin-stop-go-2026-12-05.md).

### Derivation / reduction

1. **Common positive power.** Four individual positive periods have a common
   multiple, their product (`common_period_four`). `inflate_pow` and
   `hull_iterate_val` make each actual tile set fixed for `S.pow n`.
   That length substitution has the original lengths and dilation
   `S.β ^ n > 1`. It is used only for geometry. The algebraic hypothesis
   continues to refer to S itself.
2. **Choose true common vertices.** If row i agrees on the left before y,
   take a tile covering `min y 0 - 1` and let its start be a_i. The tile
   belongs to both cells by agreement; a_i is strictly negative. If column j
   agrees to the right of y, take a tile covering `max y 0 + 1` and let its
   **end** be b_j. `start_after` supplies a start-vertex there in both cells.
   Thus b_j is strictly positive, even if the chosen tile's start is earlier
   than the threshold. Restrict the respective exact ray agreements.
3. **Extract and pad.** `exists_word` reads the word u_ij between a_i and b_j.
   With `D = S.β ^ n`, `inflate_word` reads left and right extensions
   between D a_i and a_i, and between b_j and D b_j. Equality from
   `left_pads` and `right_pads` makes these the same left pad l_i in each
   row and the same right pad r_j in each column. The `PaddedWords` packet
   retains all three placed words, vertices, spans and literal equalities
   `u_ij.flatMap (S.iterWord n) = l_i ++ u_ij ++ r_j`.
4. **Literal factors.** #689's `padded_rectangle_factors` provides words
   p_i and q_j with `u_ij = p_i ++ q_j`. Its incidence bridge is used
   without changing matrix conventions. This is stronger than merely
   refusing a branch-normalized rectangle. The extracted packet also
   composes directly with #689's `no_branched_padded_rectangle_hull`;
   `no_branched_extraction` and `extract_factored_hull_rectangle` record
   both conclusions.
5. **Read the cut from the actual words.** Put L(w) = sum of the tile
   lengths of w. Placement gives
   `a_i + L(p_i) + L(q_j) = b_j` for all i,j. #675's
   `rectangle_cut` supplies a single z satisfying
   `a_i + L(p_i) = z = b_j - L(q_j)`. By `place_append`, the common
   row prefix p_i is placed at a_i, and the common column suffix q_j is
   placed at z. Each cell has a vertex at z: if q_j has a first letter it
   starts there; if q_j is empty, z = b_j is the extracted vertex. There
   is no nonempty-factor assumption.
6. **Extend the exact rays.** A common placed word gives agreement on its
   half-open support span by `place_cover` and uniqueness of the tile at
   each point. Glue the common prefix to the left exterior agreement and
   the common suffix to the right exterior agreement. At the right outer
   endpoint b_j, a tile meeting that endpoint also reaches strictly to its
   right; positivity and `supp_inter_Ioi` handle the boundary, without
   treating a support endpoint as a tile. The result is a `SharedSeparator`
   with all four vertices and both row and column ray agreements at z.
7. **Uniqueness at the original zero.** If z > 0, the left agreement of
   U00 and U01 grows to cover the entire line under iterated fixed
   dilation, contradicting distinctness. If z < 0 the right agreement of
   U00 and U10 does the same. #675's `separator_zero` gives z = 0.
   This argument applies to *every* separator and every factor witness,
   not just to a preferred cut chosen by a word normal form. The original
   hull therefore has a common origin vertex in every cell. Convert a
   starts-at vertex to ends-at using `endsAt_of_startsAt_finite`; this is
   precisely the original `RectangleOrigin S` contract.
8. **Seam twins.** #675's `no_complete_twin_rectangle` constructs the
   seam tilings, uses commuting inflation and exact asymptotic preservation
   to form their twins, and uses involutivity to keep distinctness.
   `rectangleOrigin_nonunit` supplies its previously missing premise;
   `Twin.vertex_disjoint` yields the contradiction. The conditional
   `no_twin_eventualRange_nonunit` invokes the existing Theorem R(1)
   complete-range conclusion to select the two distinct periodic labels
   on each side and four actual eventual edges. It does not use R(4).

### Evidence and replay

The geometry source is
[`RectangleGeometryBridgeDraft.lean`](../even-incidence-rectangle/RectangleGeometryBridgeDraft.lean),
audited by [`AuditRectangleGeometryBridge.lean`](../even-incidence-rectangle/AuditRectangleGeometryBridge.lean).
The binding is
[`RectangleOriginDraft.lean`](../nonunit-galois-refresh/RectangleOriginDraft.lean),
audited by [`AuditRectangleOrigin.lean`](../nonunit-galois-refresh/AuditRectangleOrigin.lean).

| Endpoint group | Scope |
| --- | --- |
| `common_period_four`, `common_hull_power` | positive common fixing power |
| `shared_left_vertex`, `shared_right_vertex`, `extract_padded_words`, `extract_hull_rectangle` | actual placed words with row/column padding (three placed spans per cell) |
| `agree_on_placed_span`, `extend_left`, `extend_right`, `factor_cut` | common cut and exact ray extension |
| `shared_separator_zero`, `factor_cut_zero`, `origin_cut_of_factorization` | origin and uniqueness, including degenerate factor words |
| `rectangleOrigin_of_factorization`, `no_twin_eventualRange_of_rectangleOrigin` | checked conditional geometry transfer and consumer |
| `literal_padding_factorization_nonunit`, `no_branched_extraction`, `extract_factored_hull_rectangle` | #689 algebraic specialization and non-branching consequence |
| `origin_cut_nonunit`, `rectangleOrigin_nonunit`, `no_complete_twin_rectangle_nonunit`, `no_twin_eventualRange_nonunit` | specialized candidate endpoints, with named Twin/ER inputs retained |

Local exact geometry replay: Lean `v4.34.0-rc2`, Mathlib
`4edb0dbaa3b3cf729d86d1e2f035474d5ae2ac09`. Source-only isolated project,
the governed `PeriodicPartnerHullTheoremR` and `PeriodicPartnerEvenTails`
built successfully. All 9 original #675 and all 18 new geometry receipt
targets use only `propext`, `Classical.choice`, `Quot.sound`. The separate
spectral gate checks the 8 new specialized endpoints at the same revision
as the #689 chain. Neither gate writes a proof-bank entry.

**Scope-separated spectral replay.** The full dependency build was
attempted with narrow imports in a disposable copy and again serially;
both attempts were killed (exit 137) at the older `LieWeights` module.
To verify the actual logical composition without inventing axioms, the
local dependency slice compiles the verbatim Diagonal section and the
first three Shared helpers of the original `SectorBridge` module
(six declarations, the dependency closure of the two calls by #689).
The theorem/proof text of `GaloisOrbit` and `WeightModulus` is unchanged,
with whole-Mathlib imports replaced locally by a scoped import list.
All archived candidate sources, including the full #689 padded chain
and new bridge, are copied byte for byte. That slice compiles and the
following audit targets all have only the three standard axioms:

| Local dependency-slice audit | Receipt targets |
| --- | ---: |
| Selected diagonalization/root helpers + Galois/tensor/leading-refresh | 23 |
| Refresh binding | 21 |
| Periodic conjugacy | 9 |
| Literal padded rectangle | 21 |
| Nonunit origin binding and conditional endpoint | 8 |

This is a kernel replay of the dependency slice, **not** an unmodified
full `SectorBridge` module build. The import/projection differences and
source digests are retained in the local review receipt. The proposed
hosted spectral workflow still compiles the whole pinned, unmodified
governed sources. No projected module or narrowed governed import is
part of this patch.

**Canonical finite replay.** The native driver uses integer coordinates,
whole labelled tile identity, lengths 1–3, and explicit caps of 2,048 tiles
and coordinates of magnitude at most 4,096. For the seam calibration choose
`σ(a)=aa`, lengths (1,2,3), two distinct ordered row labels and two distinct
ordered column labels (6 × 6 choices), each of four tail thresholds in
{0,2} with the left ones negated (16 choices), and powers 1–3. Each finite
patch has 40 tiles on each side of the known seam. The native replay checks
fixed windows, actual common vertices, extraction, all padding spans and
literal words, factor cuts and paired exact rays over the common finite
windows. Half-open supports have integral endpoints, so matching whole
placed tile identity on each unit cell is exactly matching on that window.
The oracle uses coordinate dictionaries and enumerates every possible
common vertex rather than choosing maximal word prefixes.

From the repository root with the pinned native environment:

```sh
set -euo pipefail
expected=archive/2026-12-02/padded-obstruction/rectangle-origin.expected.txt
mojo run -I kernel kernel/rectangle_origin_replay.mojo | diff -u "$expected" -
mojo run -I kernel kernel/tests/test_rectangle_origin_replay.mojo
python3 oracles/python/rectangle_origin_replay.py | diff -u "$expected" -
```

| Finite check | Count |
| --- | ---: |
| Positive period tuples (1–4 independently) | 256 |
| Fixed finite windows (9 seam types × 3 powers) | 27 |
| Factored rectangles (36 × 16 × 3) | 1728 |
| Padded cells (4 per rectangle) | 6912 |
| Candidate separators tested at each integer z from −3 to 3 | 12096 |
| Empty-span extraction controls | 1728 |
| Refused wrong-row pads | 1728 |
| Reducible nonunit branch control | 1 |
| Zero-period and interior-endpoint refusals | 2 |
| Empty-factor / dropped-distinctness controls | 2 |

Native compiler version `1.1.0.dev2026090805 (34562fa1)` (the repository's
lock). The local run used the two digest-checked locked compiler packages
with their installation prefix relocated; the hosted job uses the full
locked Pixi environment. The canonical Mojo driver and independent Python
oracle produced the same counts, byte for byte against the expected packet,
and the Mojo regression emitted its contract receipt. The earlier
`test_even_incidence_rectangle.mojo` regression also passed. A missing vertex,
invalid power, out-of-window query, malformed image, word cap or coordinate
cap raises; no exhausted search is counted as a result.

The CI proposals extend the isolated rectangle candidate gate with the
geometry audit and a Mojo-first native/oracle job; the spectral candidate
gate imports both archives and audits the composition, checking exact
source digests. These are proposed gates, not new hosted receipts.

### Negative controls

- **Reducible nonunit is not enough.** Let images of letters 1,2,3 be
  313,323,333, with lengths (2,2,2), dilation 3. Incidence is lower
  triangular with diagonal (1,1,3), norm of determinant 3, and reducible
  characteristic polynomial. A tiling is constant label 3 outside
  [-1,1), with central label 1 or 2. Both are fixed by inflation, as the
  central image places its middle tile on [-1,1). The checkerboard of
  these two tilings has left/right exterior agreement and both required
  distinctness witnesses. Its core single-letter words pad by [3] on both
  sides, are branch-normalized, and admit no literal factorization. There
  is no vertex at zero. This control is for the irreducibility premise,
  not a counterexample under the PSC or Twin hypotheses.
- Swapping the left row pads fails the literal padding check even when
  their lengths happen to coincide; equality of Parikh vectors or
  geometric lengths alone does not discharge padding.
- A zero inflation period is refused. A coordinate inside the central
  defect tile is refused as an extraction endpoint. Empty intervals at
  actual vertices are permitted. Distinctness of the two indicated pairs
  is essential for the conclusion that an arbitrary separator is uniquely
  at zero. With duplicate columns in the seam fixture, both suffix words
  can be empty and the right outer endpoint is a positive separator;
  with duplicate rows in the centered-defect fixture, both prefix
  words are empty and the left endpoint −1 is a separator. These
  controls keep the two distinctness witnesses observable.

### Non-claims / remaining gaps

This closes the **geometry reduction** at the stated contract, not a
construction of the actual coincidence-rank-two Twin or EventualRange
contracts from the standing Pisot hypotheses. The specialized binding is
separately audited so a geometry-only success cannot be misreported as a
combined spectral/hull receipt. There is no nilpotent incidence assumption
and no proof of Theorem R(4). The direct nonunit exclusion is conditional on
the original irreducible nonunit incidence, expansion, Twin and EventualRange;
H4 (model-to-Čech identification), C4 (derivation of the actual Twin fields),
unit determinant, other coincidence ranks and universal PSC remain distinct.
The finite native control uses reducible matrices intentionally; no
census result or infinite-tiling theorem follows from it. No novelty,
publication, merge, or independent review is asserted.
