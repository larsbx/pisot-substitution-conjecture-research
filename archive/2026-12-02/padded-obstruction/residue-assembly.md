# The determinant discharge over the rectangle origin

Status: archived Lean candidate, outside the governed proof bank. Base: main after #692's
[rectangle origin](rectangle-origin.md) and #702. It removes the `|det| > 1` premise of #692's
`no_twin_eventualRange_nonunit`.

## Statement

Let `S` be a ternary length substitution with `β > 1` and irreducible incidence characteristic
polynomial (over `ℚ`, in the hull convention `S.incidence.map Nat.cast`).

**No rank-two residue** (`no_rank_two_residue`). `Twin S` and `EventualRange S` are not both inhabited.

## Result

Lean: [`ResidueAssemblyDraft.lean`](../nonunit-galois-refresh/ResidueAssemblyDraft.lean), audited by
[`AuditResidueAssembly.lean`](../nonunit-galois-refresh/AuditResidueAssembly.lean). It imports only
#692's `RectangleOriginDraft`.

| Name | Content |
| --- | --- |
| `det_ne_zero_of_irreducible` | an irreducible characteristic polynomial of a `3 × 3` rational matrix has `det ≠ 0`. |
| `one_lt_norm_det` | an even, nonzero integer determinant has `‖det‖ > 1` in `ℂ`. |
| `no_rank_two_residue` | **no rank-two residue**, as stated above. |

Derivation.

1. `det A = ± χ_A(0)`. If it vanishes, `X ∣ χ_A`, so `χ_A = X · q`; irreducibility makes `q` a unit,
   and then `deg χ_A = 1 ≠ 3`.
2. The rational and integral determinants agree (`map_det` along `ℤ → ℚ`). An even nonzero integer
   `d` has `|d| ≥ 2 > 1`.
3. Theorem R (`theoremR hβ tw hER`) gives `Even det`. Steps 1–2 supply #692's nonunit premise, and
   `no_twin_eventualRange_nonunit` applies.

## Evidence and replay

Local compile with the pinned toolchain and the project's Mathlib after #692's chain
(`RectangleCandidate`, `RectangleGeometryBridgeDraft`, `RectangleOriginDraft`), with no `sorry` and no
warnings. The 3 endpoints use only `propext`, `Classical.choice` and `Quot.sound`
(`check_receipts.py`: `VERIFIED_ENDPOINT_RECEIPTS 3`). The spectral candidate workflow builds and audits
the module.

## Negative controls

Irreducibility is used: a reducible incidence can have `det = 0`, which is even and fails `|det| > 1`.

## Non-claims / remaining gaps

The combinatorial fields of `EventualRange` (Lemma 7(2), injective incidence, cycle⇔dimension) are
#702's [`C4EventualRangeProjections`](../../2026-12-08/c4-rank-two-assembly/C4EventualRangeProjections.lean),
not this note's; an earlier parallel version and its bounded replay were retired at merge (see the
side-notes ledger, 2026-12-08). `Twin` (C4) and `EventualRange` remain inputs. H4, C4 and PSC status are
unchanged, and no independent review is claimed.
