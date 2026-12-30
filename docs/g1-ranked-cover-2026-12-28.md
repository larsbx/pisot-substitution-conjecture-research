# From strict packet paths to ranked covers • 2026-12-28

## Prior art and decision

Proceed with a composition for [#46](https://github.com/larsbx/pisot-substitution-conjecture-research/issues/46), P1.2. The target is a finite strict carrier of all six ordered ternary swaps with selected descent to equal labels at integral zero.

- [Akiyama and Lee, Lemma 3.9](https://arxiv.org/pdf/1003.2898) bound first coincidence in their finite overlap graph. Shortest paths are standard. We need the native literal child relation on integral packets, including nonunits.
- [Barge, Štimac and Williams, Corollary 3.3](https://arxiv.org/pdf/1107.3598) use termination with coincidence for a distinct-letter swap to obtain a spectral conclusion under irreducible Pisot assumptions. That direction supplies no selected child for an arbitrary strict packet.
- [Liu and Liu, pinned PaperLib packet argument](https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/NativePacketRank.lean) underlies the direct G1 extraction in [#733](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/733). Use its checked native all-source consequence. Retain primitivity, irreducibility, strict expansion and contraction, and positive Perron lengths for the geometry.

A zero shift with different labels fails the diagonal test. A nonterminal self-loop by itself cannot decrease. Keep the signs and actual ordered occurrences of the checked packet model. This extends the interface of [#726](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/726). No priority claim is made for the underlying mathematics.

## Work shown

### Assumptions and hypotheses

For literal ternary substitutions satisfying `Psc.ExternalG1.NativePIP s β`, derive the positive Perron lengths and a finite ranked strict cover. The budget corollary also takes a verified positive incidence power `primitiveCheck s K = true`. Includes nonunits and all six ordered swap seeds. No legal-word or supplied finite graph premise.

### Derivation / reduction

Use [#733](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/733) for literal strict paths to equal labels at integral zero. Union the per-seed finite covers from `finite_closed_packet_cover_of_pisot`. A shortest path from a nondiagonal member has a first edge. Its suffix witnesses a smaller admissible length at the child and all-child closure keeps that child in the carrier. The minimum therefore satisfies [#726](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/726)'s `RankedCover`. Applying `actual_length_bound` bounds both tracks by `2*m^(D+K)` for maximum rank D and maximum image length m.

### Evidence and replay

Use the **PaperLib native G1 source replay** workflow at the PR head. Its existing Lean 4.36 job rebuilds #733, ordered reflection and enumeration, and #735. Run the same `replay_bridge.py` command in the workflow after those source prerequisites. It now also recompiles #726 blob `28ac41cee8876233dd468089c318b33bab8dca70` with exactly two reversible induction case label updates, then the new module. Require eleven packet and six new standard-only receipts in `bridge-provenance.json`. The original and compiled digests are both retained. No local Lean execution.

### Negative controls

`mixed_zero_refused` rules out a zero-step hit on unequal labels, even at integral zero. `trapped_refused` rules out a ranked cover containing a nonterminal with only self-successors or no successor. Keep the existing finite nonproductive and short-fuel controls. The replay refuses source drift, extra or missing names and nonstandard dependencies.

### Non-claims / remaining gaps

The rank is a mathematical minimum. A verified serialized producer and machine-level streaming refusal semantics remain open. This work depends on the extracted PaperLib argument. It makes no independent C4 claim and does not close #46 or #461. Human review pending.

## Family checks and scope

**December 29 follow-up.** The [standalone Lean family replay](../archive/2026-12-29/g1-family/README.md) verifies the 67-packet tail and each smaller case. It includes exact literal closure, least labelled distances, and the numerical budgets. The passage to actual BPA tracks uses #726 on paper. The direct repository type bridge remains open. The calculation below is the original proposal.

For the literal family (1, 0 1^k 2, 001), the following is a written check for future independent replay. It is outside the general Lean proof. Packet offsets here are top minus bottom. Earlier independent integer and root-interval calculations gave these results for the all-child closure of the strict marked positions of the six swaps.

| k | packets | greatest least depth to integral zero | greatest least depth to labelled zero |
| --- | ---: | ---: | ---: |
| 1 | 653 | 12 | 14 |
| 2 | 147 | 6 | 6 |
| 3 | 75 | 5 | 5 |
| 4 | 67 | 4 | 4 |

To reproduce the proposed uniform tail, take the expanding root of x³ − kx² − 2x − 2 and lengths (β, β², β+2). Start at k=4. Enumerate both mark positions on each ordered swap, keeping a packet (a,b,d) exactly if −ℓ(a) < ℓ·d < ℓ(b). Close under all strict children. Reverse BFS from the three labelled diagonals gives rank counts 3,8,24,26,6. Retain actual occurrence indices even when projected edges coincide.

For each packet with d=(x,y,z), a child displacement is (y+2z, x+ky+z, y) plus top minus bottom prefix populations. The possible marked letters with their prefix populations are

- image 0 gives 1 at (0,0,0)
- image 1 gives 0 at (0,0,0), 1 at (1,t,0) for 0 ≤ t < k, and 2 at (1,k,0)
- image 2 gives 0 at (0,0,0) or (1,0,0) and 1 at (2,0,0).

For each pair of these alternatives the middle coordinate ranges over a contiguous integer interval with affine endpoints. In the 67-state table, child coordinates (X,n,Z) have |X| ≤ 3, |Z| ≤ 1. Strictness and β > 4 imply |n| < 1 + (4β+2)/β² < 3. Test n from −2 to 2 by intersecting the interval inequalities with k ≥ 4. For each feasible n, test the two strict margins at height nβ²+(X+Z)β+2Z by expanding in β−4. The reported symbolic check found consistent coefficient signs for every required margin, treating the zero polynomial as outside.

The 451 pairs of alternatives yield 210 distinct source-target edges at k=4. Two additional projected edges appear at k=5 and persist. They take labels (1,1) and displacement (2,0,1) to (1,1) and (2,−1,0), and the simultaneous negation. Neither shortens the distances. Check that every old edge persists, every target remains in the table, every positive rank admits a child one lower and no edge drops more than one. A depth-four witness from (2,2,(1,0,0)) uses zero-based index pairs (0,2), (0,k−1), (1,2), (1,3). It reaches (1,1,(0,0,0)). The resulting proposed k ≥ 4 envelope is 2(k+2)^6 with K=2. This calculation is distinct from the formal existential cover theorem and does not establish an all-ternary constant depth.

## Hosted replay history

[First replay](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/52434125786/job/162200775667) at e430863d5b8e4eab8c6a6903ddf2dbc56a3ad391 rebuilt the upstream modules and emitted the eleven packet receipts. Elaboration of the new cover timed out at implicit finite-union membership. No receipt from that failed module is counted. The repair isolates the union proof with an abstract family of finite sets, specifies the membership equivalence once, and gives the composition a scoped 800,000-heartbeat budget. Statements and axiom checks are unchanged.

[Second replay](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/52436986944/job/162210401327) at 6954a484bd0b502cffbf9e62052d7514e5a17e7a timed out in the helper at the conversion between membership in the underlying set and membership in the concrete union. Reject all dependent output from this failed run. The next repair separates monotonicity of CoversWords on arbitrary finite carriers, uses explicit membership conversions, and abstracts the finite seed index until the final application. It scopes one million heartbeats to the finite union lemma.
