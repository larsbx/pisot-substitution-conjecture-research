# C4 — actual ternary nonunit rank-two exclusion

Review candidate on merged #702 and #692, atop main after #701. The
earlier archives and governed proof bank are unchanged. Human review pending.

## Work shown

### Assumptions and hypotheses

Use exactly the actual ternary hull and base-realization input
`S : LengthSubst (Fin 3)`, `data : PisotData S`, bijective inflation
`hR : Bijective (inflateH (S:=S))`, expanding `1 < S.β`, placed
primitivity at a common exponent `e`, and irreducibility of the rational
characteristic polynomial of the literal (column) incidence
`wordMatrix S.σ`. Coincidence rank is the actual ordinary-hull rank
`RankTwo S data hR` of #702, not an arbitrary cardinality predicate.
The nonunit exclusion additionally assumes `1 < |(wordMatrix S.σ).det|`.

### Derivation / reduction

1. [#702](../c4-rank-two-assembly/README.md) constructs the exact
   `twin_rankTwo_nonunit` and `rankTwo_eventualRange` from those
   hypotheses plus actual rank two; no extra connected-ER or cycle
   premise is introduced.
2. [#692](../../2026-12-02/nonunit-galois-refresh/RectangleOriginDraft.lean)
   excludes that precise Twin and EventualRange pair given expansion,
   irreducibility and complex determinant norm above one. The archive
   bridge retains the original full ordered tensor infrastructure verbatim
   and replaces only the fixed-vector proof route with the merged
   [C4TensorSpectrum](../../2026-12-07/c4-stack-spectrum/C4TensorSpectrum.lean)
   finite splitting-field norm route. The old complex Galois/sector
   imports are not needed in this replay. All twelve downstream archive
   modules are compiled from their unchanged original source bytes.
3. In the finite splitting field L the absolute field norm of each
   cubic root is D = |det M|^(finrank_Q L / 3) > 1. A positive power
   n of M in the positive tensor degree d has all diagonal weights
   of norm (D^n)^d > 1, so no weight equals 1. The tensor similarity
   and injective scalar extension prove the fixed-vector endpoint.
   This avoids requiring any unproved monomial-independence premise.
4. `incidence_eq_wordMatrix` identifies the two exact *original* incidence
   matrices; the rational absolute determinant agrees with the complex norm.
   Apply #692 directly to the two #702 constructions. This gives
   `not_rankTwo_of_nonunit` for **all** nonunit determinants, independent
   of their parity. #701's conditional parity determinant discharge is
   preserved but not needed for this direct composition.
5. `det_wordMatrix_eq_intCast` identifies the rational determinant with
   the integer determinant; `Psc.Cyclicity.det_ne_zero_of_irreducible`
   excludes zero. Therefore the new `rankTwo_absDet_eq_one` proves
   that any remaining rank-two case at the stated scope has absolute
   integral determinant one. This corollary does not assume nonunitness.

### Evidence and replay

- Local Lean 4.34.0-rc2, commit
  `6a10ac8c22beadecabdbb0919c2b50214762f91d`; Mathlib
  `4edb0dbaa3b3cf729d86d1e2f035474d5ae2ac09`.
- New composition and tensor replacement are complete Lean sources.
  Twelve other sources are loaded by exact path from the merged archive.
  The full previous actual assembly's 205 pinned object digests and
  source receipts (59 canonical full modules, one exact slice, 145 full
  archive modules, 1165 previous axiom lines) are checked before local reuse.
  Here 14 modules compile with exit 0 and all 16 named endpoints
  audit to standard axioms only: `propext, Classical.choice, Quot.sound`.
- `bash archive/2026-12-08/c4-nonunit-exclusion/replay.sh PINNED_PSCVERIF EMPTY_OUT`
  invokes the previous full source replay and then the new modules.
  For the exact previously checked local outputs only, append the
  previous `actual` output directory as a third argument; this mode
  requires all 205 committed source/object SHA-256 digests.
  This latter mode was used for the local receipt; the fresh full
  predecessor replay plus new module combination is not claimed to have
  been executed in one invocation here.
- See `evidence/` for source hashes, module exits, compiler logs,
  named axiom audit, receipt and refusal controls. The proof bank is
  not promoted; no new computational census.

### Negative controls

The field-norm argument genuinely requires positive powers, positive
tensor degree, irreducibility of the original cubic, and |det M| > 1.
At absolute determinant one, D = 1 and the norm argument cannot
rule out a diagonal weight equal to one (the product of all three
roots of determinant +1 is one). It is not a proof of the unit case.
No even-determinant assumption is used in the new direct theorem.
Missing, substituted and nonstandard-axiom audit lines are rejected;
the local reuse mode also rejects substituted source/object digests.
The source plan does not use abstract witness assumptions in place
of Twin or EventualRange constructions.

### Non-claims / remaining gaps

This is a scoped archive proof candidate, not general C4, R(4) or PSC.
General realization/recognizability and Pisot-data hypotheses are
preserved; unit determinant rank two, higher rank, and the independent
human validation phase remain open. The underlying spectral and
rectangle route is the prior source-grounded review in the
[research path](../../../docs/c4-rank-two-research-path-and-foundations-2026-11-30.md)
and [nonunit residue note](../../../docs/c4-nonunit-rank-two-residue-2026-11-21.md).
The incremental decision is go at the exact existing scope: compose
the two accepted witness bodies; no new literature claim, mechanism
or numerical experiment.
