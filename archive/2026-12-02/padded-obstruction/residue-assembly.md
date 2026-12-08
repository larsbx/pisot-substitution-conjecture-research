# The residue assembly: EventualRange from its core

Status: archived Lean candidate, outside the governed proof bank. Base: `main@33852d3`, after #692's
[rectangle origin](rectangle-origin.md) and #700. It removes the `|det| > 1` premise of #692's
`no_twin_eventualRange_nonunit`. It then reduces the `EventualRange` input to its one non-combinatorial
field, and binds that field to H3's dimension bound.

## Statement

Let `S` be a ternary length substitution, **primitive** in the form `∃ k, ∀ c a, a ∈ σᵏ(c)` (a
positive power of the incidence), with irreducible incidence characteristic polynomial.

**No rank-two residue** (`no_rank_two_residue`). With `β > 1`, `Twin S` and `EventualRange S` are
not both inhabited. Theorem R gives an even determinant, irreducibility makes it nonzero, so
`|det| ≥ 2`, which is #692's nonunit premise.

**Lemma 7(2)** (`left_vertices`, `right_vertices`). The left ends of the eventual edges are exactly
the last-periodic letters, and the right ends exactly the first-periodic letters.

**Injective `Mᵀ`** (`incT_injective`). The transposed incidence of the Barge–Diamond model `ofSubst S`
is injective.

**Assembly.** With `β > 1`:
- `no_twin_of_cycle`: under the cycle bound `|L| + |R| ≤ |E|`, there is no `Twin S`;
- `no_twin`: with a connected eventual-range graph and `dim BDH1(ofSubst S) ≥ 4`, there is no `Twin S`.

Each of `S`'s hypotheses in `no_twin_of_cycle`, other than `β > 1`, is a finite check.

## Result

Lean: [`ResidueAssemblyDraft.lean`](../nonunit-galois-refresh/ResidueAssemblyDraft.lean), audited by
[`AuditResidueAssembly.lean`](../nonunit-galois-refresh/AuditResidueAssembly.lean). It imports
#692's `RectangleOriginDraft` and the proof bank's `BargeDiamondConnected`.

| Name | Content |
| --- | --- |
| `cons_of_two`, `getElem_mem_pairs`, `exists_succ_pair`, `exists_pred_pair` | consecutive letters are pairs; a letter of `u` has a successor in `u ++ v` (`v ≠ []`), a letter of `v` a predecessor (`u ≠ []`). |
| `iterWord_add` | `σ^(k+k)(c)` is the concatenation of the blocks `σᵏ(x)`, `x ∈ σᵏ(c)`. |
| `exists_succ_seam`, `exists_pred_seam` | under primitivity, every letter has a legal successor and a legal predecessor. |
| `det_ne_zero_of_irreducible`, `one_lt_norm_det`, `no_rank_two_residue` | an irreducible characteristic polynomial has nonzero determinant; an even nonzero determinant has `\|det\| ≥ 2`; **no rank-two residue**, as stated above. |
| `flap_iterate_mem` | iterated flaps of a legal seam are legal. |
| `iterate_six_periodic`, `mem_periodicLetters_iff`, `iterate_mem_periodicLetters` | on three letters, `g⁶` lands on periodic letters (`decide`). |
| `left_vertices`, `right_vertices` | **Lemma 7(2)**, as stated above. |
| `incT_eq_mulVec`, `incT_injective` | `incT` is `Mᵀ` acting on vectors; **injective** for irreducible incidence. |
| `eventualRange_of_cycle`, `eventualRange_of_finrank` | `EventualRange S` from the cycle bound, or from `dim BDH1 ≥ 4`. |
| `no_twin_of_cycle`, `no_twin` | **Assembly**, as stated above. |

Derivation.

1. *Neighbours.* `σᵏ(c)` contains the letters `0 ≠ 1`, so `σᵏ(c) = x :: r` with `r ≠ []`. Then
   `σ^(2k)(c) = σᵏ(x) ++ r.flatMap σᵏ`, where the second block is nonempty, and `b ∈ σᵏ(x)` by
   primitivity. So `b` has a successor in `σ^(2k)(c)`, and consecutive letters of an iterated image are
   legal seams (`pairs_iterWord_mem_legalSeams`). The predecessor uses the last block `σᵏ(r.getLast)`.
2. *Vertices.* For a last-periodic `b` with legal `(b, d)`, six flaps give the legal seam
   `(last⁶ b, first⁶ d) = (b, first⁶ d)`, and `first⁶ d` is first-periodic. So `b` is the left end of
   an eventual edge. The right side is the mirror. The converse inclusions are the definition.
3. *`Mᵀ`.* `incT t a = Σ_{x ∈ σ a} t x = Σ_b count(b, σ a) t b = (Mᵀ t) a`. Irreducibility gives
   `det M ≠ 0` (`det_ne_zero_of_irreducible`), so `Mᵀ` is a unit.
4. *Assembly.* Steps 1–2 and the cycle bound give `EventualRange S`, and `no_rank_two_residue` applies.
   For `no_twin`, primitivity gives the connectivity premise of `ofSubst_cycle_iff'` (`∃ k c, ∀ a, …`).
   Step 3 supplies its injectivity premise, so `dim BDH1 ≥ 4` is the cycle bound.

## Evidence and replay

Local compile with the pinned toolchain and the project's Mathlib, with no `sorry` and no warnings. The 22
endpoints use only `propext`, `Classical.choice` and `Quot.sound`
(`check_receipts.py`: `VERIFIED_ENDPOINT_RECEIPTS 22`). The spectral candidate workflow builds and audits
the module.

[`check_residue_assembly.py`](check_residue_assembly.py) is an independent exact replay in plain Python:

    python3 check_residue_assembly.py | diff -u residue-assembly.expected.txt -

Legal seams are computed exactly as the least set containing the pairs of every image and closed
under the flap `(b, a) ↦ (last b, first a)`. That is the union over levels of the pairs of `σᵐ(c)`,
since a level-`(m+1)` pair is an interior pair of an image or the flap of a level-`m` pair.

| Check | Count |
| --- | --- |
| substitutions with images of length 1–3, irreducible incidence and `|det| > 1` | 7794 |
| of which primitive (positive power at most 5, Wielandt) | 7746 |
| primitive, Lemma 7(2) holds | 7746 |
| primitive, cycle bound `|L| + |R| ≤ |E|` (so `EventualRange` holds) | 3156 |
| of those, connected eventual-range graph | 3156 |

For each of the 3156, `no_twin_of_cycle` excludes a twin, with its remaining hypothesis `β > 1` holding
for every Perron length vector of a primitive incidence of spectral radius above one.

## Negative controls

- *Primitivity.* Over all 59319 substitutions with images of length 1–3, Lemma 7(2) fails for 7881,
  none of them primitive. The vertex fields need the hypothesis.
- *The cycle bound.* 4590 of the 7746 primitive substitutions fail it, so `EventualRange` is not
  automatic and `no_twin_of_cycle` says nothing about them. By H3, that is the case `dim H¹ = 3`.

## Non-claims / remaining gaps

Lemma 7(2) is Barge–Diamond's (Proc. Amer. Math. Soc. 136 (2008), Theorem 4 and its proof), as recorded
in the [(F)-class note](../../../docs/c4-geometric-f-class-2026-11-16.md). The new content is its proof in
this hull model, and the assembly.

What remains is this:
- **`Twin`**: the twin involution of Corollary T2 (Barge, Lemma 13), from coincidence rank two. This is C4.
- For `no_twin`, the **connected eventual-range graph** (Barge–Diamond's Theorem 4) and the bound
  **`dim BDH1 ≥ 4`**. The identification of `BDH1` with `H¹` of the actual hull is H4. The finite form
  `no_twin_of_cycle` needs neither for a given substitution.

No replay row is a statement about rank two; the replay checks the combinatorial fields only. H4, C4 and
PSC status are unchanged, and no independent review is claimed.
