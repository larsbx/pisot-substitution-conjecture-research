# Literal padding: padded rectangles factor

Status: archived Lean candidate, outside the governed proof bank. Base: `main@960b0ba7`, shipped in #689 with the [refresh binding](refresh-binding.md).
This is the algebraic half of obligation (4) of the [free-group binding](free-group-binding.md)'s
non-claims, after the [refresh binding](refresh-binding.md). It replaces the mod-2 nilpotence premise
of the [even-incidence rectangle](../even-incidence-rectangle/README.md) (#675) by the nonunit spectral
obstruction, and formalizes the literal normal form that #675 left open.

## Statement

A **rectangle** is four positive words `u i j` (row `i`, column `j`). Its loop is
`W = u00 u10⁻¹ u11 u01⁻¹` in the free group. The rectangle is **padded** by `σⁿ` when
`σⁿ(u i j) = l i ++ u i j ++ r j` literally, with one left pad per row and one right pad per column.

**Theorem.** Let `σ` be a substitution on three letters whose incidence has irreducible
characteristic polynomial and `|det| > 1`, and let `n > 0`. Every rectangle padded by `σⁿ` has
`W = 1`, and so factors literally as `u i j = p i ++ q j`. In particular, no padded rectangle is
**branch-normalized**: its rows begin with different letters and its columns end with different letters.

## Result

Lean: [`PaddedRectangleDraft.lean`](../nonunit-galois-refresh/PaddedRectangleDraft.lean), audited by
[`AuditPaddedRectangle.lean`](../nonunit-galois-refresh/AuditPaddedRectangle.lean).

| Name | Content |
| --- | --- |
| `pos`, `pos_append`, `inv_pos` | positive words in the free group. |
| `isReduced_pos_neg`, `exists_common_suffix`, `toWord_pos_div` | the reduced word of `x y⁻¹` for positive `x, y`: strip their longest common suffix, then the remainder `x' y'⁻¹` is reduced. |
| `pos_div_eq` | **Literal normal form.** `x y⁻¹ = z w⁻¹` gives `x = p s`, `y = q s`, `z = p t`, `w = q t`. |
| `loop`, `loop_pad` | **Padding is conjugation.** Padding by any endomorphism conjugates the loop by the first row's left pad. |
| `loop_factor` | a trivial loop factors literally. |
| `Branched`, `not_branched_of_factor` | a literally factored rectangle is not branch-normalized. |
| `substHom`, `iter`, `substHom_iterate` | the free-group endomorphism of a substitution, and its iterates on positive words. |
| `coeff_pos_single`, `incQ`, `incMat_substHom` | the degree-one coefficients of a positive word are its letter counts, so the abelianized incidence of `substHom σ` is the incidence of `σ`. |
| `padded_loop_trivial`, `padded_rectangle_factors`, `no_branched_padded_rectangle` | **Theorem**, as stated above. |
| `no_branched_padded_rectangle_hull` | the same for a hull `LengthSubst` with its `iterWord` powers and `ℕ` incidence. |

Derivation.

1. `σⁿ` acts on the free group as `ψ = (substHom σ)^[n]`. `loop_pad` gives `ψ W = l0 W l0⁻¹`.
2. `incMat_substHom` identifies the incidence of `substHom σ` with that of `σ`, so #689's
   `no_periodic_conjugacy` applies and gives `W = 1`.
3. `W = 1` means `u00 u10⁻¹ = u01 u11⁻¹`. Both sides reduce to a positive word followed by an inverted
   positive word, which is determined by its signs. So `u00 = p s`, `u10 = q s`, `u01 = p t`,
   `u11 = q t`.
4. If `p` were nonempty, both words of row 0 would begin with its first letter. So `p = []` and, likewise,
   `q = []`. Then `u00 = s = u10`, and column 0 does not end in different letters.

## Evidence and replay

Local compile with the pinned toolchain and the project's Mathlib, with no `sorry`. The 21 endpoints use
only `propext`, `Classical.choice` and `Quot.sound` (`check_receipts.py`:
`VERIFIED_ENDPOINT_RECEIPTS 21`). The spectral candidate workflow builds and audits the module.

The canonical census is the Mojo kernel
[`c4_padded_rectangle_census.mojo`](../../../kernel/c4_padded_rectangle_census.mojo) (library
[`psc/c4_padded_rectangle.mojo`](../../../kernel/psc/c4_padded_rectangle.mojo), regression test
[`tests/test_c4_padded_rectangle.mojo`](../../../kernel/tests/test_c4_padded_rectangle.mojo)), added
2027-01-02. [`check_padded_rectangle.py`](check_padded_rectangle.py) is an independently written exact
oracle in plain Python. Both print the same receipt, and the padded-obstruction workflow diffs each
against it:

    (cd ../../../kernel && pixi run c4-padded-rectangle-census) | diff -u padded-rectangle.expected.txt -
    python3 check_padded_rectangle.py | diff -u padded-rectangle.expected.txt -

| Check | Count |
| --- | --- |
| rectangles of ternary words through length 2: trivial loop ⇔ literal factorization | 28561 |
| of which trivial | 469 |
| padding by pads through length 1 conjugates the loop by `l0` | 7311616 |
| branched rectangles have a nontrivial loop | 7458 |
| substitutions with images of length 1–3, irreducible incidence and `|det| > 1` | 7794 |
| rectangles of words through length 3 padded by `σ` or `σ²`, all factored, none branched | 3230028 |
| of which all four words are nonempty | 2808648 |
| sensitivity: the first 3000 substitutions failing the hypotheses, searched at `n = 1` | 3000 |
| of which the search finds a branched padded rectangle with four nonempty words | 657 |

## Negative controls

- The identity substitution, whose incidence is reducible with determinant 1, pads every rectangle with
  empty pads. That includes the branched rectangle `0, 1 / 1, 0`, whose loop `0 1⁻¹ 0 1⁻¹` is
  nontrivial. So the spectral hypotheses are needed.
- Branch normalization alone does not trivialize a loop (`0, 1 / 2, 0`). The contradiction comes from
  the spectral step, not from the word combinatorics.
- The search can find what the theorem excludes (added 2027-01-02, after an audit found the two controls
  above never ran the search itself). The identity substitution, run through it, yields the branched
  rectangle `0, 1 / 1, 0`. On the first 3000 substitutions, in the product order of their images, whose
  incidence is reducible or has `|det| ≤ 1`, the same search at `n = 1` finds a branched padded
  rectangle with four nonempty words for 657, each with a nontrivial loop. An example is
  `0 → 0, 1 → 1, 2 → 22` with `0, 1 / 1, 0`. So finding none under the hypotheses is not an artefact of
  the search.

## Non-claims / remaining gaps

The literal normal form of `x y⁻¹` is standard free-group combinatorics; no novelty is claimed for it.

The geometric half of obligation (4) remains open. It is the bridge from tilings to words, stated in #675
as `RectangleOrigin` and used there by `no_complete_twin_rectangle`. Take four seam twins of a complete
eventual-range square. The open step is to produce their padded words at a common inflation power, and to
locate the common cut of the literal factorization at the origin. #675 records the written route:
`exists_word`, `inflate_word`, `left_pads`/`right_pads`, then `rectangle_cut` and `separator_zero`. With
`padded_rectangle_factors` in place of the mod-2 contraction, that route needs no nilpotence premise.
`Twin` and `EventualRange` remain inputs. H4, C4 and PSC status are unchanged.

**December 5 continuation (proposed).** See [geometry of padded rectangles](rectangle-origin.md).
The separate geometry candidate derives the exact conditional `RectangleOrigin`
contract from literal padding factorization, and the spectral candidate binds it
to the original-incidence algebra above (the eight endpoints pass the local
dependency-slice replay; full unmodified-source replay is pending). The two replay scopes and the named
Twin/ER boundaries are recorded there; the status above describes #689 itself.
