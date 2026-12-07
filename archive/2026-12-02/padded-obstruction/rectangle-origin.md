# The rectangle origin: seam twins cut at the origin

Status: archived Lean candidate, outside the governed proof bank. Base: `main@ba10845`, after #689.
This is the geometric half of obligation (4) of the [free-group binding](free-group-binding.md)'s
non-claims, after [literal padding](padded-rectangle.md). It proves #675's `RectangleOrigin` under an
irreducible nonunit incidence, and composes it with Theorem R on the hull.

## Statement

Let `L` be a length substitution with `β > 1`, and let `T i j` (`i, j ∈ Fin 2`) be four tilings fixed
by `L`'s inflation. Rows share a left ray: `T i 0`, `T i 1` agree on some `(-∞, yᵢ)`. Columns share a
right ray: `T 0 j`, `T 1 j` agree on some `(y'ⱼ, ∞)`. Also `T 0 0 ≠ T 0 1` and `T 0 0 ≠ T 1 0`.

**Cut at the origin** (`cut_at_origin`). If every rectangle of words padded by `L` factors literally,
`σ(u i j) = l i ++ u i j ++ r j ⇒ u i j = p i ++ q j`, then a tile of `T 0 0` ends at `0`.

**`RectangleOrigin`** (`rectangleOrigin_of_nonunit`). For a ternary hull substitution with `β > 1`,
irreducible incidence characteristic polynomial and `|det| > 1`, #675's `RectangleOrigin S` holds.

**No rank-two residue** (`no_rank_two_residue`). For a ternary hull substitution with `β > 1` and
irreducible incidence characteristic polynomial, `Twin S` and `EventualRange S` are not both inhabited.

## Result

Lean: [`RectangleOriginDraft.lean`](../nonunit-galois-refresh/RectangleOriginDraft.lean), audited by
[`AuditRectangleOrigin.lean`](../nonunit-galois-refresh/AuditRectangleOrigin.lean). It imports
`PaddedRectangleDraft` and #675's [`RectangleCandidate.lean`](../even-incidence-rectangle/RectangleCandidate.lean)
(for `rectangle_cut`, `separator_zero`, `RectangleOrigin` and `no_complete_twin_rectangle`) unchanged.

| Name | Content |
| --- | --- |
| `exists_vertex_le`, `exists_vertex_ge` | a tiling has vertices left and right of any point. |
| `common_left_vertex`, `common_right_vertex` | tilings agreeing on a left (right) ray share a vertex `a < 0` (`b ≥ 0`) inside it. |
| `agree_symm`, `agree_left_extend`, `agree_right_extend` | agreement on a ray extends across a word placed in both tilings. |
| `cell` | `exists_word` and `inflate_word`: the word between two vertices and its two pads. |
| `cut_at_origin` | **Cut at the origin**, as stated above. |
| `padded_rectangle_factors_hull`, `inflateH_iterate_val` | the hull form of #689's factorization, and the tiles of iterated hull inflation. |
| `rectangleOrigin_of_nonunit` | **`RectangleOrigin`**, as stated above. |
| `no_complete_twin_rectangle_nonunit` | #675's `no_complete_twin_rectangle` with `RectangleOrigin` discharged. |
| `det_ne_zero_of_irreducible`, `one_lt_norm_det` | an irreducible characteristic polynomial has nonzero determinant; an even nonzero determinant has `|det| ≥ 2`. |
| `no_rank_two_residue` | **No rank-two residue**, as stated above. |

Derivation of `cut_at_origin`. This is #675's written route, with #689's factorization in place of
the mod-2 contraction.

1. *Vertices.* `common_left_vertex` gives a vertex `aᵢ < 0` of both tilings of row `i`, with the row
   agreeing on `(-∞, aᵢ)`. `common_right_vertex` gives `bⱼ ≥ 0` for column `j`, agreeing on `(bⱼ, ∞)`.
2. *Cells.* `cell` gives the word `u i j` placed from `aᵢ` to `bⱼ` in `T i j`, and pads `l i j` on
   `[β aᵢ, aᵢ]` and `r i j` on `[bⱼ, β bⱼ]` with `σ(u i j) = l i j ++ u i j ++ r i j`.
3. *Pads.* `left_pads` gives `l i 0 = l i 1`, and `right_pads` gives `r 0 j = r 1 j`. So the
   rectangle is padded with one pad per row and one per column.
4. *Factorization.* By hypothesis, `u i j = p i ++ q j`. Then
   `aᵢ + |p i| + |q j| = bⱼ`, and `rectangle_cut` gives one cut `z = aᵢ + |p i| = bⱼ - |q j|`.
5. *Extension.* `p i` is placed at `aᵢ` in both tilings of row `i`, so `agree_left_extend` gives
   agreement of row 0 on `(-∞, z)`. `q j` is placed at `z` in both tilings of column `j`, so
   `agree_right_extend` gives agreement of column 0 on `(z, ∞)`.
6. *Separator.* #675's `separator_zero`: if `z > 0`, inflating the left agreement covers the line
   and `T 0 0 = T 0 1`. If `z < 0`, the right agreement does the same and `T 0 0 = T 1 0`. So `z = 0`.
7. *Vertex.* `|p 0| = z - a₀ > 0`, so `p 0` is nonempty and its last tile ends at `z = 0`.

For `rectangleOrigin_of_nonunit`, take `N` to be the product of the four inflation periods. All four
hull tilings are fixed by the inflation of `S.pow N` (`inflate_pow`), with `β^N > 1`. Its words are
`S.iterWord N`, so #689's `padded_rectangle_factors` at power `N` is the hypothesis of
`cut_at_origin`.

For `no_rank_two_residue`, Theorem R (`theoremR`) gives the complete square: two periodic letters on
each side, all four seams legal, and an even determinant. Irreducibility makes the determinant nonzero,
so `|det| ≥ 2` and the nonunit hypothesis is discharged. The four eventual edges then contradict
`no_complete_twin_rectangle_nonunit`.

## Evidence and replay

Local compile with the pinned toolchain (`v4.34.0-rc2`) and the project's Mathlib: the chain through
`PaddedRectangleDraft`, then `RectangleCandidate` and `RectangleOriginDraft`, with no `sorry` and no
warnings in the new module. The 16 endpoints use only `propext`, `Classical.choice` and `Quot.sound`
(`check_receipts.py`: `VERIFIED_ENDPOINT_RECEIPTS 16`). The spectral candidate workflow builds and
audits the module.

[`check_rectangle_origin.py`](check_rectangle_origin.py) is an independent exact replay in plain Python:

    python3 check_rectangle_origin.py | diff -u rectangle-origin.expected.txt -

It reuses the substitution domain of `check_padded_rectangle.py`: images of length 1–3 on `{0,1,2}`,
irreducible incidence and `|det| > 1` (7794 substitutions). `N` is the least common period of the
first- and last-letter maps on their periodic letters. A seam rectangle is a pair of last-periodic letters
`b₀ ≠ b₁` and first-periodic letters `a₀ ≠ a₁` with every seam `bᵢaⱼ` a factor of some `σᵏ(c)`, `k ≤ 6`.
Its tilings are the `σ^N`-fixed rays `L_{bᵢ} . R_{aⱼ}`. For vertices `kᵢ ∈ {1,2,3}` letters left and
`mⱼ ∈ {0,1,2}` right of the origin, it checks that `σ^N(u i j) = l i ++ u i j ++ r j` with row and
column pads, and that **every** literal factorization `u i j = p i ++ q j` has `|p i| = kᵢ`. A cut
`sᵢ ≠ kᵢ` has a nonzero Parikh offset of one sign, so a nonzero length: that is `z = 0`.

| Check | Count |
| --- | --- |
| substitutions | 7794 |
| seam rectangles with distinct rows and columns | 38688 |
| padded rectangles (with vertex choices), each with its only factorization cut at the origin | 3133728 |
| equal-row controls, each with a factorization cut left of the origin | 2787696 |
| substitutions with a letter strictly inside its own image | 3312 |

The seam tilings have a vertex at the origin by construction. The replay checks the word bookkeeping
of steps 1–4 and the uniqueness of the cut on real substitutions; it is not a search for twins.

## Negative controls

- *Distinct rows.* With `b₀ = b₁` the two column tilings coincide, and every such rectangle (2787696)
  has a literal factorization cutting left of the origin. Without `T 0 0 ≠ T 1 0` the right agreement
  cannot exclude `z < 0`.
- *Distinctness at all.* If `c` lies strictly inside `σ(c) = x c y`, the inflation-fixed tiling grown
  from that tile has the origin strictly inside it: its start is `-|x|/(β-1) < 0` and its end is
  `|y|/(β-1) > 0`. Four copies of it meet every hypothesis of `cut_at_origin` except distinctness, and
  no tile ends at the origin. 3312 of the 7794 substitutions have such a letter (example `1/2/020`).
- *Factorization.* The identity and branch controls of [literal padding](padded-rectangle.md) show that
  the factorization hypothesis needs the spectral input.

## Non-claims / remaining gaps

The route is #675's, as written there; the new content is its formalization over #689's spectral
factorization, without the nilpotence-mod-two premise.

`Twin` and `EventualRange` remain named inputs, not proved: the twin involution of Corollary T2
(Barge, Lemma 13) and Theorem H3's cycle bound. `no_rank_two_residue` is conditional on both. It does
not construct the twin, prove H3's ER comparison or H4, or discharge C4. It says nothing about reducible
incidence, about higher rank, or about substitutions off this hull model. H4, C4 and PSC status are
unchanged. No independent review is claimed.
