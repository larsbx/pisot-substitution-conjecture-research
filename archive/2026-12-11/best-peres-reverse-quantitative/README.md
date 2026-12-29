# Reverse quantitative bridge — finite native equivalence (2026-12-11)

**Status:** source-verified conditional archive. Exact proof revision `d705af371b871c769798c88c3aec5ce197dbdfef` passed both [push replay](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48928668252/job/150485436234) and [PR-head replay](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48928675466/job/150485451793), each rebuilding 8,962 canonical import jobs and checking all **41 named standard-only axiom receipts**. The archived theorem source is unchanged in this evidence update. No unconditional PSC or canonical proof-bank promotion; independent human validation remains pending.

## Main result and precise premises

`finite_seed_productivity_iff_estimate` establishes the equivalence between `Psc.BestPeresTransfer.BestPeresEstimate` and diagonal reachability for every packet in the actual native `seedPackets` of a balanced literal word pair. Its hypotheses are positive tile lengths, expansion greater than one, exact substitution length scaling, irreducible rational incidence characteristic polynomial, the native left eigenvector identity, balanced tracks, and a finite actual seed domain. The forward implication is the merged [#709](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/709) theorem; the reverse implication is new.

Neither finiteness nor productivity of arbitrary seed domains is proved by this equivalence.

## Derivation

1. Strict physical proper-prefix order makes membership in both ordered tagged lists determine a common sublist of maximum length. For equal-sized native tracks the edit expression equals the complementary indexed count. The native list uses `List.ofFn` and real physical prefix starts.
2. `nativeUnmatched_eq_forward` and `edit_eq_forward_count` identify the native indexed count with the actual #709 count. Literal whole-word strict overlap mass is exactly the sum of the lengths of unmatched top tiles; positive minimum tile length bounds the unmatched count.
3. For a finite nonempty strict packet support, let the normalized row matrix be A = N/β, with actual ordered digit-position multiplicity N, and let h be its positive physical packet mass vector. The native physical transpose budget gives Ah ≤ h. From an actual first-hit diagonal path, strict loss propagates backward along positive retained edges. Finiteness gives a common block D, and a rational q in (0,1) above the maximum retained fraction. Thus f_D ≤ qh implies f_k ≤ q^(floor(k/D))h.
4. The actual child/parent-digit mark bijection yields the exact multiplicity-preserving whole-word recurrence. Extension by zero on complete strict support is valid: an interior child has an interior parent, and a diagonal parent cannot have a strict interior descendant. Outside parents have no retained children. Empty strict support is included, without division by its cardinality.
5. `productivity_implies_block_estimate`, `block_geometric_rate` and `estimate_of_finite_productivity` convert the literal mass bound into the exact native exponential estimate, with the factor two and positive minimum tile length included and constants fixed before depth. The final equivalence composes that result with #709.

The literal row model reuses `forwardCounts` and `deficit_pos_iff`. No eigenvalue approximation or determinant restriction is used. A truncated strict row's deficit is not evidence of a diagonal exit in the complete actual graph.

## Evidence and negative controls

Reviewed baseline `94dc02f32a1268225918cd297a7c5c969485b237` contains #709. The [refreshed full pinned consultation](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48924752985/job/150472390729) passed before further proof work. Both exact-source final replays above include the consultation, pinned rebuild, direct source compilation of #709, and 41 exact named receipts (only subsets of `propext`, `Classical.choice`, `Quot.sound`).

The checked controls distinguish equal labels with unequal starts and a closed strict singleton with no loss. Boundary-only overlaps have zero mass. Complete support and loss reachability are explicit premises; they cannot be inferred merely from finiteness.

Historical verification (not substitutes for final replay): the initial baseline was `ea7f090ae56a0c6437a8fb2735475e8a7aca186a`, with [pre-implementation consultation](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48916965035/job/150446248939); initial [failed replay](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48917678008/job/150448783478); 19 endpoints passed at `2b65e2fb8202a71105ef5d73daf5da711546ecc1` ([push](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48919578361/job/150455212021), [PR](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48919584319/job/150455281605)); 28 at `6d35bc3f5ae1ce3eda22cfd1545aa4b3423953cc` ([PR](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48925913447/job/150476511708)). The initial global fold at `960113bcc730b44462a8da6e448a34b66f52b2b3` had two reindexing elaboration errors ([push](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48927276287/job/150480900442)), corrected by explicit sigma-sum reindexing and parent packet projection.

## Remaining obligations (not claimed)

- Bind the external pinned `Pisot/Words.lean` `zipIdx.map` source interface by exact list equality and separately audit cross-toolchain theorem-object correspondence. This archive transcribes the metric and proves its native correspondence; it does not import a literature proof or discharge external assumptions.
- Produce a runnable exact certificate generator for complete finite literal support, reverse reachability, and rational/algebraic comparison of finite block inequalities. This archive supplies a proof of existence and a certificate consumer, not an executable generator.
- Independently validate the mathematical correspondence and establish the relevant finiteness/productivity premises for each further claimed class.

No universal PSC, arbitrary-source, C4, or nonstationary claim, proof-bank alteration, or external axiom import.
