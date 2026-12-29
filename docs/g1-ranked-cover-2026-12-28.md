# From strict packet paths to ranked covers • 2026-12-28

## Prior art and decision

Proceed with a composition for [#46](https://github.com/larsbx/pisot-substitution-conjecture-research/issues/46), P1.2. The target is a finite strict carrier of all six ordered ternary swaps with selected descent to equal labels at integral zero.

- [Akiyama and Lee, Lemma 3.9](https://arxiv.org/pdf/1003.2898) bound first coincidence in their finite overlap graph. Shortest paths are standard. We need the native literal child relation on integral packets, including nonunits.
- [Barge, Štimac and Williams, Corollary 3.3](https://arxiv.org/pdf/1107.3598) use termination with coincidence for a distinct-letter swap to obtain a spectral conclusion under irreducible Pisot assumptions. That direction supplies no selected child for an arbitrary strict packet.
- [Liu and Liu, pinned PaperLib packet argument](https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/NativePacketRank.lean) underlies the direct G1 extraction in [#733](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/733). Use its checked native all-source consequence. Retain primitivity, irreducibility, strict expansion and contraction, and positive Perron lengths for the geometry.

A zero shift with different labels fails the diagonal test. A nonterminal self-loop by itself cannot decrease. Keep the signs and actual ordered occurrences of the checked packet model. This extends the interface of [#726](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/726). No priority claim is made for the underlying mathematics.
