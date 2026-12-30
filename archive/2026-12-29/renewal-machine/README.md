# Renewal v1 on signed 64-bit machines

This continues [#46](https://github.com/larsbx/pisot-substitution-conjecture-research/issues/46) from [#754](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/754), merged at `222e82f7e4951601ce405568886c6f1e07350582`. The formal results concern the guard functions, accepted cuts, and FIFO. Two real producer runs provide separate execution evidence.

## Work shown

### Assumptions and hypotheses

The target has signed 64-bit Int and unsigned 64-bit UInt64. The verified source-level model uses Lean 4.36.0, Int64, UInt64 and mathematical integers. It treats List and Dict operations according to their interfaces. The depth-one address formula is specific to the call in `psc/renewal_certificate.mojo`. It does not cover arbitrary address depth.

The retained producer revision is `aad7810296e9e535cdb97e72386c8ba4a90f3884`. The [serialized run](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/51346071379) supplied artifact 17705076595. The [ordered run](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/51346071585) supplied artifact 17698569927. Both used the repository's locked Mojo invocation on Linux. The raw source field remains the historical SHA. We compared all 876 previously tracked kernel blobs, both workflows and the independent oracle to the merge. The three added kernel files concern the box-size bound. See `identical.json` for the common Git blob IDs.

### Derivation / reduction

1. In `Machine.lean`, the guarded sums use a representable threshold on each branch. The negative magnitude first adds one in signed arithmetic and then recovers the final unit unsigned. This includes the signed minimum. The nonzero division test admits magnitude 2^63 only for a negative product. The zero branch precedes division.
2. In `Preflight64.lean`, the combined overflow and expansion-budget check is equivalent to the exact product inequality for nonnegative machine inputs. Decimal accumulation stays within 99,999,999 for up to eight digits. This models the numeric value after the CLI's syntax checks.
3. In `Binding.lean`, the actual `AcceptedFull.resource_bounds` supplies S, L, E and the maximum image length m, with Lm ≤ E. Every signed source residual coordinate has magnitude at most L by the two prefix-count bounds. Each incidence coefficient and digit correction has magnitude at most m. Thus each product is bounded by E, the partial sums by 2E and 3E, and the corrected result by 4E. The accepted marked row supplies the affine identity, so the machine result is zero at each recorded cut. In the preflight expansion loop even the first over-budget prefix is at most 3E.
4. In `QueueSafety.lean`, every accepted canonical run has at most 3 + S(Lm+1) ≤ 9,999,999,900,000,003 actual dequeues, including duplicates. The proof uses the actual accepted length and state caps. It does not assume that the abstract word ball fits in a machine integer.
5. In `FastCanonical.lean`, the prefix-count reduction equals the literal reduction. Induction on fuel proves equality of the two runs for any initial work list and caps, including refusals. A successful fast check constructs the existing `Canonical` object. The independent `WordsReplay` compares the resulting representative words in order with every literal positive-orientation record.

### Evidence and replay

Place the original two zip downloads in one directory as `receipts.zip` and `ordered.zip`. In a 4.36.0 Mathlib environment with the Lean dependencies available, run from the repository root.

```sh
ulimit -s 1048576
python3 archive/2026-12-29/renewal-machine/replay_machine.py /path/to/artifacts
```

The driver checks archive digests, producing revision and tree before and after, both decompressed byte streams, the original raw hashes, then the independent Python oracle. It uses #754's pinned module preparation, compiles the proof dependencies, and runs the Lean executables. Use `--inputs-only` to stop after preparing the evidence and sources. The 114,103,890-byte stream requires substantial interpreter stack space. The first local 64 MiB interpreter setting stopped in the prefix scanner. With a 512 MiB stack the run accepted the first three streams and the process was killed with exit 137 during the fourth. The default replay therefore restricts the full raw decoder to the three smaller inputs. Use `--full` for an attempt with all four on a larger host.

For the large graph, the original hosted full native raw acceptance is recorded in `receipts.zip`. The local replay independently verifies the raw hashes, the full oracle, ordered first-discovery stamps, the literal normalized words and all signed cut coordinates. The low-memory projection in `discovery.py` copies only roots, parent-ordered child IDs and recorded stamps. It checks actual owner and ordinal progression and takes `Stamp` and `rebuild` verbatim from #754. Lean compares the rebuilt stamps for every vertex and rejects changed parent, ordinal, seed and depth independently. This split evidence does not amount to a fresh monolithic local `Canonical` object for the large graph.

To retain a new standalone binary on a machine with Pixi, run `bash archive/2026-12-29/renewal-machine/fresh.sh REF OUT` from a clean full checkout. REF holds the four verified, decompressed historical streams. OUT must be an unused path outside the checkout. This optional step records the binary digest and compiler version and compares every byte except the precisely bound source field. The new read-only workflow uses `--pinned` for REF. It binds the actual source field to HEAD and compares every other byte to the original digests. It retains the executable, compiler version, lock digest, revision, complete stdout and five distinct refusal logs. The full check also covers the exact 69/53/5764 budgets for 1/0112/001. See the run itself for execution status.

### Negative controls

Kernel reductions exercise signed minimum times −1, 0 and 1, maximum times 2, both addition overflows, both sides of the eight-digit budget and a product that overflows before comparison. The arithmetic executable alters each of the source index difference, source defect, reported scaled defect and correction on the first cut in every nonempty stream. Each change must fail. The identity case must have zero cuts. The ordered run's refusal stream must be empty. In the archived 136-state example, the additional decoder controls set the caps to 69/53/5764, decrement each in isolation, and substitute an alternative locally valid parent at the same depth for state 6. These are changes to decoder inputs. The historical Mojo test job separately exercises producer refusal.


### Standalone replay and graph bounds

[Run 52659693626](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/52659693626) built and ran the unmodified producer at `9170ad77739d880e2e03f4155ee5a13c08dd4dce` using Mojo 1.1.0.dev2026090805 (34562fa1). The retained executable's SHA-256 is `6ac69a2f06ac5f0ba59f505998f035f4561cfb6de8113191231d49efdcc5ad20`. It dynamically links the locked Mojo runtime. The job recorded the revision and tree, compiler, lockfile hash, executable, four complete default streams, a tight-budget success and the five failure transcripts. Each refusal had exit status 1 and empty stdout. The two independent comparisons (pinned digests and direct bytes) allow exactly the source-revision change in the header. An independently checked exact-cap run differed only at the three budget fields. These are execution results on that revision.

For a fresh CI artifact, extract the standalone archive into OUT, verify its source and tree against the job's checkout, then use the release 4.36.0 Mathlib environment and run

```sh
python3 archive/2026-12-29/renewal-machine/replay_machine.py OUT --revision "$EXPECTED_HEAD"
```

The second job checks the archived executable and stream digests without executing the downloaded binary. It prepares #754's source modules and runs `decodeRaw`, both ordered and normalized discovery checks, and `fastEnforce` directly on the fresh streams. The workflow checks out Mathlib tag v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` separately and leaves the repository's 4.34.0-rc2 project untouched.

`GraphSafety.lean` bounds discovery depth and every finite coincidence depth by the number of ordered states. A rank k forces all k+1 predecessor levels to occur. Orientation lifting gives at most twice the normalized state cap. Every literal child uses a nonempty subword of the inflated top track. These words concatenate to that track, so even duplicate edge occurrences are charged once each. Proper cuts are a subset of its positions. Terminal rows have zero cost. Summation bounds both totals by the expansion cap, and signed unit increments on these ranges are exact. The proof applies to accepted graphs, with no productivity assumption for a missing hit.

### Compiled guard correspondence

[Guard proofs and replay](guard/README.md) treat the literal multiplication code and the two budget checks of builds 9170ad77 and 805d809e. The projected execution checks every supplied row until acceptance or the first over-budget prefix. The proof assumes the row input and its order.

### Non-claims / remaining gaps

The two historical jobs retained no producer binary or IR. The fresh hosted job retained an executable. Matching the four streams and five refusal tests establishes a finite execution result. General compiler equivalence is open. Memory exhaustion, allocator capacities, string and dictionary internals, the concrete implementation of decimal parsing, and a whole-program proof that every successful or refused execution refines the source model remain outside this result. The v1 cap domain is bounded. Larger mathematical bounds need their own representation or a refusal. Keep #46 and the distinct #44 open.
