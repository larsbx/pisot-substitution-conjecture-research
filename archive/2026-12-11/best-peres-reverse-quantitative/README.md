# Reverse quantitative bridge — first candidate (2026-12-11)

**Status:** isolated source candidate, initial candidate replay found elaboration errors in the filtered-list cardinality and finite-maximum interface; repair is under focused verification, not yet accepted. [Initial failed push replay](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48917678008/job/150448783478). Exact reviewed baseline `ea7f090ae56a0c6437a8fb2735475e8a7aca186a`. The [pinned consultation](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48916965035/job/150446248939) passed before implementation. This is distinct from [#709](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/709), whose verified forward implication is pending integration.

## Derivation

For label/start tags sorted strictly by physical proper-prefix starts, membership in both lists determines shared tags uniquely and in the same order. Filter either list by membership in the other: they give the same ordered list. Every common sublist is a subset of that list with no repetition, so the bounded LCS maximum equals its length. For equal-sized literal native tracks the edit expression equals the complementary indexed count. The native list uses `List.ofFn` and real physical prefix starts; the external pinned source `Pisot/Words.lean` uses `zipIdx.map`. The metric formula is transcribed here; the cross-toolchain theorem-object import, direct index equivalence to the separate #709 definition, and exact source list equality remain distinct.

For a finite nonempty strict packet carrier, let the normalized row matrix be (A_{ij}=N_{ij}/\beta), with actual digit-position multiplicity (N), and let (h_i>0) be the physical packet mass. The existing physical transpose budget gives (Ah\le h). Repeated row evolution (f_k=A^kh) is coordinatewise decreasing. If a row positively reaches a row containing a genuine positive diagonal child, that latter row has strict loss. Positivity of each edge propagates strict inequality back, hence every loss-reachable state has some finite depth of strict loss. Take a common block (D) over the finite carrier and choose a rational (q\in(0,1)) above the maximum of (f_D(i)/h_i). A finite block certificate (f_D\le qh) implies (f_k\le q^{\lfloor k/D\rfloor}h). No eigenvalue approximation or determinant restriction.

The archive reuses the native `forwardCounts` and `deficit_pos_iff`; the latter counts actual ordered positions. A strict support must be complete for positive non-diagonal children to identify omitted mass exclusively with diagonal hits. A truncated row's deficit is not evidence about the complete literal graph.

## Remaining obligations (not claimed)

- Replay `native_unmatched_card` and `native_edit_eq_unmatched`, then compose the exact word-index count with the separate #709 module and separately bind the external `zipIdx` source interface.
- Bind the complete seed-word strict overlap mass recurrence to this row evolution, including all literal position multiplicities and zero-mass edges.
- Derive loss reachability from actual seed productivity through first diagonal hits; cover empty strict carriers.
- Produce computable certificates from complete exact graph reverse reachability, rational/algebraic comparisons and a replayable finite block inequality. This source supplies the certificate consumer/existence argument, not an executable certificate generator.
- Compose the global count bound with the verified forward transfer and conversion to the external exponent, still conditional on the finite carrier and productivity premises.

No universal claim, C4 or nonstationary promotion, proof-bank alteration or external axiom import. Independent human validation remains pending.
