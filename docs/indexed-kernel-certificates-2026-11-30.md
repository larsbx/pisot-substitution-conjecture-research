# Indexed kernel certificates: replaying `k = 1` and reusing the method (2026-11-30)

How the KLOSW balanced-pair certificate for `σ_1²` became checkable by the kernel, packaged so that it can be replayed and reused. The result itself is recorded in the [stop/go note](beta-klosw-balanced-pairs-stop-go-2026-11-29.md) (follow-up of 2026-11-30). This note covers the process.

The pipeline has three parts:

- **Data, canonical in Mojo.** [`kernel/psc/klosw_balanced_pairs.mojo`](../kernel/psc/klosw_balanced_pairs.mojo) computes the closure and witnesses, and the driver [`kernel/klosw_certificate.mojo`](../kernel/klosw_certificate.mojo) emits a text packet. The test [`kernel/tests/test_klosw_balanced_pairs.mojo`](../kernel/tests/test_klosw_balanced_pairs.mojo) pins it, and the committed packet is [`tools/data/klosw-certificate-k1.txt`](../tools/data/klosw-certificate-k1.txt).
- **Independent oracle.** [`oracles/python/klosw_balanced_pairs.py`](../oracles/python/klosw_balanced_pairs.py) reproduces the packet byte for byte ([`tests/test_klosw_oracle.py`](../tests/test_klosw_oracle.py)).
- **Rendering and layout only.** [`tools/make_indexed_certificate.py`](../tools/make_indexed_certificate.py) reads the packet and renders the Lean modules. Its tests are in [`tests/test_indexed_certificate.py`](../tests/test_indexed_certificate.py), and the measured chunk timings are in [`tools/data/indexed-certificate-k1-seconds.json`](../tools/data/indexed-certificate-k1-seconds.json).

## Replay

```sh
# 0. The committed packet is the Mojo driver's output (also a CI step).
(cd kernel && pixi run mojo run -I . klosw_certificate.mojo 1) | cmp - tools/data/klosw-certificate-k1.txt
# 1. The committed modules are exactly what the renderer emits from the packet.
python3 tools/make_indexed_certificate.py --k 1 \
    --timings tools/data/indexed-certificate-k1-seconds.json --check
# 2. The kernel re-checks them (one chain: about 38 min locally, peak about 6 GB per part).
cd proof/PscVerif && lake build PscVerif.BetaFamilyAllK
# 3. The typed audit, in an isolated source-only workspace.
./tools/check_beta_numeration_lean.sh
```

Step 1 also runs in `pytest` (`test_committed_k1_modules_are_current`). Neither Mojo nor Python is trusted for the final claim: Mojo computes the data, Python fixes the layout, and if any of it is wrong, step 2 fails. (Until 2026-11-30 the closure was computed in the Python renderer itself. A review pointed out that this violates the repository rule that executable computations live in `kernel/`, and it was ported to Mojo.)

## The trust boundary

Every condition of `Certificate` is either checked by the kernel on the data or derived by a lemma. Nothing is taken from the generator.

| Condition | Discharged by |
| --- | --- |
| `seed_shape`, `seed_prefix` | `decide` on the fixed word's prefix |
| `seed_in`, `generated` | `seedIdxB`, `depthIdxB` (seed indices; a parent at the previous depth) |
| `closed` | `closedIdxB`: `children k (G[i]) = C[i].map G` for every `i`, in 33 chunks |
| `lifted` | **derived**: `img_bal` (σ_k² preserves balance) and `split_flatten` |
| `balanced` | `split_bal` |
| `coincidence` | `rankIdxB` (a listed child of rank one less; rank 0 is a coincidence) |
| letters in `{0, 1, 2}` | **derived**: `decB_four_lt` (base-4 digits decode to `n % 4 - 1 ≤ 2`) |

`certificate_of_idx` (`PscVerif.BetaFamilyIndexed`) assembles them.

## The method, in five moves

Each move replaced something that did not scale. Each applies wherever a finite certificate is checked by `decide +kernel`.

1. **Witnesses, not search.** Membership tests (`p ∈ G` for every child) were replaced by explicit indices: children `C[i]`, rank witnesses, parents, seed indices. The kernel then compares values instead of searching a list. The witnesses come from one pass of the generator: breadth-first search for depths, repeated relaxation for ranks.
2. **Derive what follows; evaluate only what must be evaluated.** Two conditions were cheaper as lemmas than as computations. Balance of the lifted images follows from `img_bal`. The letter bound follows from the decoder. Evaluating `lettersB` on the 515 pairs did not finish in 4 minutes, while the lemma checks instantly.
3. **Numerals, not literals.** Long `List` and `String` literals are what break, at elaboration and in memory. The 16 577 child indices as a `List (List Nat)` literal exceed `maxRecDepth`, and string-encoded words with index lookups ran out of memory (one pair of length 4872 was killed at 13.7 GB). Stored as little-endian numerals, words in base 4 and child lists in base `2^⌈log₂(n+2)⌉`, with each digit one more than its entry so that `0` ends the word, the data module elaborates in about 4 s. The kernel's `Nat` division and remainder run on GMP numerals, so decoding is cheap.
4. **Chunk, measure, pack, chain.**
   - **Chunk:** the closedness check is cut into runs of consecutive pairs of at most `budget` first-component letters (6000 for `k = 1`, 33 chunks).
   - **Measure:** each chunk is timed as its own process (`--measure`).
   - **Pack:** chunks are packed into `parts` modules by longest processing time first (8 parts of 276–287 s for `k = 1`).
   - **Chain:** the parts are arranged in `chains` import chains, so Lake runs at most `chains` kernel checks at once. The committed layout uses one chain (see the CI pitfall below). The assembly module rejoins the chunks with `List.range n = ⋯ ++ ⋯` (`by decide`) and `List.all_append`.
5. **Raise `maxRecDepth` where values are long.** Comparing a 4872-letter child makes the kernel report "deep recursion". `set_option maxRecDepth 1000000` fixes this: the kernel honours it, and a larger thread stack (`--tstack`) is not needed.

## Measured numbers (`k = 1`)

| Quantity | Value |
| --- | --- |
| pairs, longest component, letters in first components | 515, 4872, 168 486 |
| child indices (coincidences among them) | 16 577 (2198) |
| max rank, max depth, seed factors | 2, 15, 1 |
| chunks, sequential seconds per chunk | 33, 15–255 (total about 2300 s) |
| parts × wall seconds (local; CI runner) | 8 × about 275 s; about 410 s |
| assembly module (`rank`, `depth`, `seed`, `range`) | 47 s |
| full build, 2 chains (local) | about 19 min, peak 11.8 GB |

## Pitfalls

- **One module does not scale.** All 33 chunks in one file ran for more than an hour with memory still growing (9.7 GB when stopped). Separate processes reset memory.
- **Lake parallelism is unbounded.** Lake builds every independent module at once. Eight parts reached 14.8 GB within 10 s. Bound the parallelism with the import graph (`--chains`); Lake has no job-count flag.
- **Shared builds need headroom (CI, 2026-11-30).** Two chains passed locally, where only the `k = 1` modules were building. In CI the `lean-proofs` job builds the whole library at once, and the runner was shut down while both chains were running alongside other modules. On that runner each part also took about 410 s, against 275 s locally. The committed layout is therefore a single chain (`--chains 1`, the default). Budget memory for the whole build, not for the certificate alone.
- **Silent logs are uninformative.** `lean` writes no output to a redirected stdout until it exits. To locate cost, time chunks as separate processes; do not read a log.
- **`ulimit -v` aborts Lean** (exit 134). Use an RSS watchdog: poll `ps -eo rss,comm`, summed over `lean` processes, and kill above a threshold.
- **Packing is tie-sensitive.** Timings rounded to 0.1 s packed two chunks differently. The committed timings keep 0.01 s, as `--measure` writes them, and `--check` fails if the layout drifts.
- **Shrinking the problem was tried first and failed.** Other inputs `x`, the powers `σ_1^4` and `σ_1^6`, and symbolic compression of the long pairs (2597 of 4872 positions mismatch) did not reduce the closure.

## Reusing the method

**Another `k`.** No code changes are needed. For example, `k = 2`:

```sh
(cd kernel && pixi run mojo run -I . klosw_certificate.mojo 2) > k2.txt            # data
python3 tools/make_indexed_certificate.py --k 2 --packet k2.txt --budget 300 --parts 4  # proxy layout
(cd proof/PscVerif && lake build PscVerif.BetaFamilyBalancedPairsK2Data)
python3 tools/make_indexed_certificate.py --k 2 --packet k2.txt --budget 300 --measure k2.json
python3 tools/make_indexed_certificate.py --k 2 --packet k2.txt --budget 300 --parts 4 --timings k2.json
(cd proof/PscVerif && lake build PscVerif.BetaFamilyBalancedPairsK2)
```

This was run on 2026-11-30 as a control and not committed. 131 pairs in 7 chunks measured 3.5–3.9 s each. `K2.certificate2` built with the standard three axioms, and `K2.cert2` agrees with the independent membership certificate `Data.cert2` as a set (`decide +kernel`). New modules must be added to `PscVerif.lean`, the beta audit and its runner by hand, with counts updated deliberately.

**Another finite certificate.** The five moves carry over. What has to be written for a new problem:

1. Index checkers and a soundness lemma of the shape `checkB data witnesses = true → Spec data`, as `certificate_of_idx` does for balanced pairs.
2. Lemmas for conditions that follow structurally (an invariant of the map, a bound from the encoding), so that they are not evaluated.
3. A decoder whose digit invariant gives the alphabet bound.
4. A Mojo driver in `kernel/` producing the data and witnesses as a packet, with a regression test and a Python oracle. The layout stages, `chunks`, `parts` and the chain rendering, can be reused as they are.

Rules of thumb from this instance:

- Use witnesses as soon as a membership test meets more than a few hundred elements.
- Use numerals once a literal reaches about 10⁴ entries.
- Size chunks to about a minute each, then pack them into parts of a few minutes.
- Set the number of chains to roughly the memory left over by the rest of the build, divided by the peak memory of one part. On a shared CI runner, use one chain.

## Negative controls

- `--check` fails on any drift between the generator and the committed modules, and timings recorded for another `k` or budget are refused (`test_timings_for_another_budget_are_refused`).
- The witnesses are re-validated condition by condition, as the Lean checkers state them, in Mojo (`kernel/tests/test_klosw_balanced_pairs.mojo`) and in the Python oracle (`tests/test_klosw_oracle.py`). Both also check that the closure sizes for `k = 1, …, 6` match the Lean certificates, and that the Mojo and Python packets agree byte for byte.
- Malformed packets (wrong version, truncated, mislabelled field) are refused (`test_malformed_packets_are_refused`), and a closure beyond its cap raises in both implementations.
- The audit refuses `certificate1` claimed at `k = 2`, and `certificate_pos` claimed without `1 ≤ k`.

## Non-claims

- The Mojo data, the Python oracle and the renderer carry no weight. The tests, the packet diff and `--check` guard against drift, not against wrong mathematics; the kernel does that.
- The Lean checkers are specific to `σ_k²` on the alphabet `{0, 1, 2}`. Another substitution needs its own `children` and its own balance lemma.
- Timings depend on the machine. The committed file fixes the layout, not a performance guarantee; CI time is bounded only by the workflow timeout of 120 minutes.
- KLOSW Lemma 8 and Theorem 9 remain external.
