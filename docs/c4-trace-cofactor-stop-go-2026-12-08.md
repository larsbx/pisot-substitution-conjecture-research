# C4 periodic trace/cofactor continuation — source decision, 2026-12-08

**Decision: proceed with a narrowed deductive binding** of the already reviewed
Lemma K / Theorem TT of [the rank-two wall](c4-rank-two-wall-2026-11-16.md),
following merged #700 (main `33852d3a00901bc28744aa7acf071cdbc1eb7857`).
No new universal C4 invariant or executable census is proposed.

## Sources and hypothesis fit

- The earlier [TT literature gate](c4-rank-two-wall-stop-go-2026-11-16.md)
  records the Anderson–Putnam fixed-point count attribution (secondary
  sources), Barge–Diamond cohomology, and Barge's paired-hull construction.
  The present attachment uses the existing actual `FixedSeed` classification
  and its exact endpoint correction, not any new applicability of those
  imported geometric theorems. The original pair realization, legal hulls,
  semiconjugacy and stable-disjoint relation are still separate requirements.
- Pinned Mathlib (`4edb0dbaa3b3cf729d86d1e2f035474d5ae2ac09`),
  `LinearAlgebra/Matrix/Charpoly/Eigs.lean` and
  `LinearAlgebra/Eigenspace/Charpoly.lean`: the trace is the sum of roots of
  the splitting characteristic polynomial **with algebraic multiplicity**.
  `LinearAlgebra/Eigenspace/Triangularizable.lean` provides existence of an
  eigenvalue in every nonzero finite-dimensional space over an algebraically
  closed field. Quotient induction (or an upper-triangular flag) gives the
  root-multiset power identity without a diagonalizability hypothesis.
- Pinned Mathlib `NumberTheory/NumberField/InfinitePlace/Embeddings.lean`:
  `NumberField.Embeddings.pow_eq_one_of_norm_le_one` is Kronecker's theorem.
  A nonzero integral root in an arbitrary rational field extension generates
  a finite number field; each embedding into the complex numbers still
  annihilates the original integral polynomial. The closed disk bound
  for *all* its complex roots therefore suffices. The zero root must be
  handled separately.
- The source-level Parikh factorization is already in
  `Psc.ParikhRank.charpoly_dvd_int` and
  `Psc.KernelCofactor.charpoly_eq_mul_kerRestrict`; their hypotheses
  apply to the actual ordered zero-return child system
  `StrictSystem.toChildSystem` of the powered substitution. The existing
  `count_iterate_subst` / `count_iterWord` are the literal power bindings;
  the same matrix in the leading-defect theorem is `edgeOp` on the
  actual occurrence list, not its set of distinct children.
- The [merged archive](../archive/2026-12-07/c4-strict-leading-defect/README.md)
  has the bounded real power-sum and strict-defect results. This increment
  supplies their algebraic composition, preserving the hypotheses and
  requiring the same positive raw power in the counting adapter.

## Negative and scope controls

Use repeated characteristic roots, a nondiagonalizable Jordan block,
the empty monic cofactor, zero roots, and a root outside the unit disk
to distinguish the exact multiset result from a set-based or finite-prefix
argument. The earlier reducible TT counterexample (neutral cofactor but
noninjective top) still rules out the converse. A redundant realization
of one ordered pair is not a fork. Irreducibility/nonunit conditions for
the powered incidence and actual geometric semiconjugacy remain explicit;
in particular no general C4 closure follows from the spectral composition.

The standard algebra is not new mathematical novelty. No Mojo kernel
change or new numerical theorem-support code is warranted.
