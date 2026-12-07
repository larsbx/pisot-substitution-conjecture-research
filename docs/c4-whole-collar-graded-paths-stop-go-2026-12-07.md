# C4 next obligations — whole-tile collars and graded paths

**Source decision: proceed with a narrowed whole-tile collar construction.**
The previous proper-return proof [November 20](c4-nonunit-stack-word-rigidity-2026-11-20.md)
uses raw-letter cuts in the return graph and inserts their images into the
stack graph. The December 7 actual chain-collar graph is not yet that proper
return graph.

Use a finite alphabet of *actually occurring whole central tiles with their
left and right neighbor letters*, after explicitly choosing an inflation
power with images of length at least two. The stack flow on a whole central
tile depends only on this triple because the actual collar radius is below
half the shortest length. Its left/right raw cuts must be inserted as
additional forward-invariant stack vertices. A raw edge maps to exactly one
raw letter, never a fractional letter treated as a word.

Relevant sources were reviewed in the [spectral stop/go](c4-actual-stack-spectrum-stop-go-2026-12-07.md):
Anderson–Putnam (1998), Barge–Diamond (2008), and Barge (2015). They provide
the collared graph/inverse-limit and stack context; none justifies
identifying a full edge polynomial with a stationary cohomology polynomial.
The direct collar-spectrum argument below instead uses the two end-seam
blocks and the literal central incidence matrix. The existing
`PeriodicPartnerGradedLift.word_separation` is the finite-degree
positive-word step; its lower-degree counterexample prevents replacing
the word cutoff by a fixed degree.

**New mathematical target:** every spectrum of a full legal triple
substitution with no one-letter image is supported on raw incidence
roots, zero and finite-order roots. Prove this using the exact boundary
decomposition, avoiding an unverified topological equivalence. Then bind
the legal triple's actual stack path and the degree-one length labels.

**Do not remove hypotheses.** With a one-letter image, the sole child
depends jointly on both parent neighbors. The rectangle decomposition
fails for a general cochain. A larger power is necessary for this
particular argument, and transport back from that power must be explicit.
Do not use illegal triples as geometric occurrences; the all-triples
calculation is an algebraic extension, restricted onto a closed actual
legal language. Keep the eigenphase-detection premise and the separate
strict-fork (NI) extraction visible.
