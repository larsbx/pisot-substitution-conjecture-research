# PSC #46 · Compiled expansion budget on two x86-64 builds

These proofs extend the [renewal machine audit](../README.md) with the compiled budget checks for [#46](https://github.com/larsbx/pisot-substitution-conjecture-research/issues/46). The two original builds are pinned by full revision, Git tree, archive digest and ELF digest in replay.py.

## Result and assumptions

The Lean kernel checked the guard and accumulator results for a restricted interpretation of bytes extracted from two actual producers. For every pair of input words the multiplication routine returns the mathematical product on success and signals refusal precisely for an out-of-range signed product. In the model of the two callers, the first test accepts exactly when the nonnegative length and width have product at most the cap. For supplied rows, the second caller computes the exact doubled cumulative expansion until the first excess.

The projection assumes the documented register inputs, valid and disjoint storage, a normally returning error helper preserving the required callee-saved registers, and the stated instruction semantics. It frames out unrelated stores, error construction and stack traffic. The row theorems take ordered image lengths as inputs. They assume the producer reads those lengths and schedules the loop in this order. Extraction from ELF, matching the bytes, parsing raw JSON and computing the concrete row lists use external code. No general compiler, loader, allocator, memory-safety, dictionary, FIFO implementation or end-to-end producer refinement follows from this result. General integral packet, rank, closure and algebraic-comparison reflection remain separate.

## Reproduce

Use Linux with Python 3.10+ and the Lean 4.36.0 release on PATH. From this directory run

```sh
ulimit -s 1048576
python3 -u replay.py
```

The default replay rebuilds the ten modules from source with fresh object files, checks 48 named declarations, and evaluates the two projected images on the compact row totals in totals.txt. Machine.lean and Preflight64.lean come from the parent directory. This needs only Lean and Python. It never runs an archived executable.

The workflow invokes `python3 replay.py --fresh DIR` on the fresh producer outputs. This mode derives the row totals from all four raw streams and the exact-cap stream and requires byte equality with totals.txt. The parent job separately binds the fresh streams to the raw digests and the source revision. The two binary proofs apply to the pinned builds. A later compilation can have different instruction bytes.

For independent binary extraction use GNU binutils and `python3 replay.py --artifacts DIR`. Supply the original unmodified Actions archives under the names standalone.zip (18203665989), standalone2.zip (18204005791) and canonical.zip (18202949876). This mode rechecks the archived files, symbol addresses, branch targets, direct calls, canonical log and all literal bytes. The archive service has finite retention. The proof and fresh replay do not depend on it.

## Verification

The hosted [first standalone job](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/52659693626) and [second standalone job](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/52660824266/job/162968447644) compiled and ran the unchanged Mojo producer. Both report Mojo 1.1.0.dev2026090805 (34562fa1). The original archives are identified below. The second job's [canonical replay](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/52660824266/job/162968983608) consumed those exact raw files. Its original log is in canonical.zip. The 41 named branch checks passed with standard axioms only, including the three fast canonical results. A separate clean offline build of the guard modules checked 48 declarations, including 18 shared with the branch and 30 new results. The union is 71 distinct declarations. The hosted log contains deprecation warnings in inherited modules.

| Build | Producer SHA-256 | checked_mul | Run artifact |
|---|---|---|---|
| 9170ad77 | 6ac69a2f06ac5f0ba59f505998f035f4561cfb6de8113191231d49efdcc5ad20 | 0x21020 | 18203665989 |
| 805d809e | d1a40304920eabe1612597481f8f4f3fd677a7cb888779ae4641288c63aa7700 | 0x21120 | 18204005791 |

Each stream matches the #740 raw digest after restoring only its source revision. The four cases also passed direct byte comparison locally. All five CLI failures exited 1 with empty stdout on both builds. In the canonical job, malformed provenance, partial data, a changed orientation, an alternative locally valid parent, and inadequate caps were rejected.

| Input | Normalized | Ordered | Edges | Cuts | Noncoincidence rows | Expansion |
|---|---:|---:|---:|---:|---:|---:|
| 01/02/0 | 6 | 11 | 24 | 14 | 5 | 44 |
| 0/1/2 | 3 | 6 | 6 | 0 | 3 | 12 |
| 1/0112/001 | 69 | 136 | 978 | 844 | 67 | 5,764 |
| 01/22/100 | 1,502 | 3,002 | 60,762 | 57,762 | 1,500 | 16,424,208 |

All cases used the indexed canonical checker. The three smaller cases also used the slow checker. The identity case has six nonproductive states. Canonical acceptance checks the certificate and does not assert that every graph is productive. The hosted check and a local historical replay are executions of the Lean checker. The concrete 114 MB file is not embedded in a kernel proof term.

## Proof guide

1. Machine.lean and Preflight64.lean are the branch sources. Guard.lean relates the sign flag after negation, the XOR sign test and the unsigned division limit to their integer meanings. The 32-bit divide arm is unreachable and the 64-bit divisor and quotient are safe on its path.
2. Images.lean contains both 186-byte functions and six caller blocks per build. Image.lean implements the restricted semantics. Proof.lean proves the two interpreter equalities by definitional reduction. In `returned`, outer none means unsupported execution, inner none means a checked refusal. The distinction prevents a missing instruction from proving a refusal.
3. Caller.lean checks the result tags, signed comparisons, outer addition and cap decision. The emitted INC computes the wrapped lower threshold, including where its sign-gated comparison is discarded. The error flag determines whether the scratch product may enter the calculation.
4. Loop.lean covers the inner sum and proves `walk_exact` by induction. Given the eight-digit budget and row sums bounded by length times maximum image width, a result is either the exact accepted total or a decomposition into a within-budget prefix, its first excess row and the remaining suffix. No fault is possible under these assumptions.
5. Totals.lean justifies replacing each row by its sum for replay. The concrete input projection in totals.py independently checks swapped rows, equal inflated lengths, normalized order, caps and summaries. Both models first refuse zero-based noncoincidence index 66 at cap 5,763, with sum 5,764. The executable reports budget exhaustion and empty stdout. The index comes from the model.
6. Controls.lean uses kernel reductions on four changed instructions, both overflow sites, exact and failing caps, and multi-row cases. The external checker also rejects switched images and checks sensitivity at ten byte offsets. The SHA-256 pins are in replay.py.

The next correspondence step is to establish the invariant connecting the producer's actual indexed state and image loads to the supplied lists, then cover the allocator and container operations and serialization.
