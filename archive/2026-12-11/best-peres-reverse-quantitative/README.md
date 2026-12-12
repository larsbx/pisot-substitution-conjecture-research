# Reverse quantitative bridge — first candidate (2026-12-11)

**Status:** isolated source candidate, initial elaboration errors repaired; the source-bound first layer passed at 2b65e2fb8202a71105ef5d73daf5da711546ecc1 (19 named standard-only receipts, 8,955 import build jobs in each [push](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48919578361/job/150455212021) and [PR](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48919584319/job/150455281605) replay). These are historical source receipts, not full integration acceptance. [Initial failed push replay](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48917678008/job/150448783478). Initial reviewed baseline `ea7f090ae56a0c6437a8fb2735475e8a7aca186a`. Reconciled baseline `94dc02f32a1268225918cd297a7c5c969485b237`; refreshed exact-base consultation and replay required. The [pinned consultation](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48916965035/job/150446248939) passed before implementation. This is distinct from [#709](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/709), whose verified forward implication is now merged.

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


## Second-layer candidate

The refreshed pinned consultation [passed](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48924752985/job/150472390729). Directly import the merged #709 source at this base. The new proof targets compare exactly its unmatched count, bind positional packet mass to physical intersections, sum unmatched full top lengths, and derive literal strict row escape from first diagonal-hit paths. Pending focused replay; the preceding 19-receipt acceptance is historical. The global inflation recurrence and full quantity composition still remain.

The second-layer PR-head replay passed at `6d35bc3f5ae1ce3eda22cfd1545aa4b3423953cc` with **28 standard-only receipts** and 8,962 native import jobs ([PR job 150476511708](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48925913447/job/150476511708)). The global recurrence extension below is a new candidate pending replay, not covered by that receipt.

## Global recurrence candidate

Actual child marks are in bijection with parent/digit marks by strict physical interval containment and indexed mark equality. This yields a multiplicity-preserving fold for any weight on packets. For the complete strict support, extension-by-zero makes outside parents contribute no retained children: an interior child has an interior parent, and a diagonal parent cannot have a strict interior descendant. Thus exact retained row counts, normalized by the expansion, transport the whole-seed mass fold. The proposed endpoint composes the block bound with this literal recurrence. Final source verification and the final exponent/empty-support assembly remain required.

## Finite native reverse estimate candidate

The initial global-fold replay at `960113bcc730b44462a8da6e448a34b66f52b2b3` failed at two reindexing elaborations ([push job](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48927276287/job/150480900442)). The revised source makes the sigma sum and the parent packet projection explicit, and assembles the block estimate on the complete actual strict seed support, including the empty case. A further candidate converts the rational block decay to an exponent in (0,1), with a positive minimum tile length and an explicit constant, and composes with the merged forward theorem. The intended result is the conditional native equivalence between the exact tagged estimate and all-seed productivity on a finite actual balanced seed domain with the irreducible incidence length dictionary. This layer requests 41 named standard-only receipts; it is not accepted until exact-head replay succeeds. Source-level cross-toolchain list correspondence and an executable exact certificate producer remain separate, as does independent human validation.
