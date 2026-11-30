# Echoing input for the σ_k² fixed word: balanced-pair stop/go and certificates (2026-11-29)

Status: research-design decision plus compiled certificates for `k = 2, …, 6` and, uniformly, for every `k ≥ 5` (2026-11-29). The echoing lemma and the transcendence theorem built on it are external and not formalized. No PSC claim, ledger entry, vendor pin or theorem status change. Independent human review pending.

This settles the question left open by the [novelty stop/go](beta-xi-novelty-stop-go-2026-11-28.md): whether the repository's balanced-pair result supplies the hypothesis of Kebis–Luca–Ouaknine–Scoones–Worrell (KLOSW).

## Exact hypotheses (KLOSW, arXiv:2405.05279 v2, read from the HTML)

- **§4.1, balanced-pair algorithm.** Given a non-empty prefix `x` of `u` with `u = xyx u'`, the algorithm "successively computes all irreducible factors of the balanced pairs (φ^k(xy), φ^k(yx))". It terminates with coincidence if the resulting set `Γ` is finite and the lifting satisfies the coincidence condition: every pair reaches a coincidence under some iterate of the lifted morphism.
- **Lemma 8.** For a fixed point `u` of a *primitive* morphism `φ`, a finite set `Γ` of balanced pairs to which `φ` lifts, satisfying the coincidence condition, makes `u` eventually periodic or echoing. Its proof takes `Γ` to be the algorithm's output on a prefix `x`. No Pisot, irreducibility, alphabet or unimodularity hypothesis is stated.
- **Theorem 9.** An echoing `u ∈ {0, …, b-1}^ω` has `Σ u_n β^{-n} ∈ ℚ(β)` or transcendental, for every algebraic `β` with `|β| > 1`. The proof allows non-unit `β`.
- **Theorem 5** (Hollander–Solomyak, as quoted): for an irreducible Pisot substitution, pure discrete spectrum of the subshift is equivalent to the algorithm terminating with coincidence.

## Hypotheses: what transfers

| Item | Repository | KLOSW requirement | Transfers? |
| --- | --- | --- | --- |
| seed | unequal-letter swap seed `(ab, ba)` | `(xy, yx)`, `x` a prefix of `u`, `xyx` a prefix | **no**, different seeds |
| notion of termination | Barge–Štimac–Williams full-factor sense | finite closure plus coincidence condition | not identified |
| spectrum | pure discrete spectrum of the tiling flow (BSW Cor. 2, external) | via Theorem 5: of the subshift | needs flow↔subshift equivalence, not checked here |
| morphism | `σ_k`, `σ_k²` primitive (positive square) | primitive, fixed point | yes |

The citation chain BSW → flow/subshift equivalence → Theorem 5 → Lemma 8 has two unchecked links. **Redirect:** bypass it by certifying Lemma 8's hypothesis directly.

## Certificates (compiled)

Modules [`PscVerif.BetaFamilyBalancedPairs`](../proof/PscVerif/PscVerif/BetaFamilyBalancedPairs.lean) (definitions, checkers, soundness) and [`PscVerif.BetaFamilyBalancedPairsData`](../proof/PscVerif/PscVerif/BetaFamilyBalancedPairsData.lean) (data).

For `φ = σ_k²` and `x = 0`, `y` is the first return word (`0 1^k 2 1 0` is a prefix of `w`). `certificate_k : Certificate k (0y, y0) cert_k` holds for `k = 2, …, 6`, with:

| `k` | pairs in `Γ` | longest component |
| --- | --- | --- |
| 2 | 131 | 53 |
| 3 | 63 | 22 |
| 4 | 51 | 26 |
| 5 | 51 | 29 |
| 6 | 51 | 32 |

`Certificate` bundles:

- `seed_shape`, `seed_prefix`: `0y0` is literally a prefix of the fixed word (`pref_eq`, through `img_val`).
- `seed_in`, `generated`: `Γ` is generated from the seed's irreducible factors (`Gen`).
- `closed`, `lifted`: `φ` maps each pair to a concatenation of pairs in `Γ`.
- `balanced`: every pair is balanced (`split_bal`).
- `coincidence`: every pair reaches a coincidence (`Reach`).

The certificate data were produced by `#eval` and carry no weight; the kernel re-checks every claim with `decide +kernel` (axioms: the standard three). Controls refuse a pair-deleted certificate, all-zero ranks, and the `k = 4` certificate at `k = 5`.

## Consequences (external steps marked)

For every `k ≥ 1` (`certificate_pos`, 2026-11-30; `certificate_all` covers `k ≥ 2`, previously `k ∈ {2, …, 6}`): by **KLOSW Lemma 8** (external), `w` is echoing, since it is not eventually periodic by `word_not_eventuallyPeriodic`. By **Theorem 9** (external), `Σ w_n β^{-n}` lies in `ℚ(β)` or is transcendental for every algebraic `β` with `|β| > 1`. With `ξ_{k,m} = Σ w_n β_m^{-n} + 1/(β_m - 1)` and `xi_not_mem` (compiled), `ξ_{k,m}` is transcendental for `m ≥ 4`. This is a second route, independent of Adamczewski–Bugeaud and of the Pisot conjecture. **Compiled form and a correction (2026-11-30):** see the [conditional note](beta-klosw-conditional-2026-11-30.md). Lemma 8's proof also needs every return word of `0`, not just the first, and the certificates here cover the first only; `xi_transcendental` carries this as the hypothesis `ReturnCertificate`.

## Negative controls / counterexamples

- Seed matters: the repository's swap-seed termination is not used and is not claimed to imply this one.
- Finite closure alone is not coincidence: `rankB` with all-zero ranks is refused.

## Decision

- **Proceed (done)** for `k = 2, …, 6`.
- **Proceed (done, 2026-11-29)** for every `k ≥ 5`, uniformly; with the fixed-`k` certificates this covers every `k ≥ 2` (below).
- **Stop** `k = 1` by kernel evaluation (measured 2026-11-29, below); **reversed, done 2026-11-30** by an indexed certificate (last section). The certificate now covers every `k ≥ 1`.
- **Defer** the flow↔subshift link; it is not needed.

## Follow-up (2026-11-29): linear split, `k = 1`, Quint replay, uniform `k`

**Linear split.** `split` is now the accumulator recursion `splitGo` on running count differences, linear in the pair length. The quadratic `splitAux` stays as the specification (`split_spec : split p = splitAux p.1.length p.1 p.2 [] []`, by `splitGo_eq`), so `split_bal` and `split_flatten` are unchanged in statement. The certificates re-check in the same time; the kernel cost lies in `img` and the membership tests, not in `split`. Audit: 928 declarations, 729 theorems.

**`k = 1`: stop.** The closure, computed by `#eval` with the compiled checkers, has 515 pairs, 168 486 letters in first components, longest component 4872. One closedness check must evaluate images totalling 867 700 letters, against 16 658 for `k = 2` and 27 982 for `k = 6`, a factor of 30 to 50 over the largest certificate now checked, with membership tests on top. `native_decide` is excluded by repository policy. Redirect for `k = 1`: a different input `x` or a different power of `σ_1` may give a smaller closure; that is untried.

**Quint replay (done).** Modules `BalancedPairs` and `BalancedPairFamily` of [`proof/quint/BetaNumeration.qnt`](../proof/quint/BetaNumeration.qnt) recompute the seed, the factorisation and the closure from `σ_k` alone, for `k = 2, …, 8`, and check size, closedness, balance and coincidence. Four mutants are rejected. See the [Quint note](beta-numeration-quint-2026-11-28.md).

**Uniform `k ≥ 5` (done, compiled).** Modules [`PscVerif.BetaFamilySymbolic`](../proof/PscVerif/PscVerif/BetaFamilySymbolic.lean) and [`PscVerif.BetaFamilyUniform`](../proof/PscVerif/PscVerif/BetaFamilyUniform.lean). The three steps of the plan:

1. **Symbolic words.** A token is a letter or a block `w^(k+c)`, nested. `simgL` computes `σ_k²` on them, and `img_instL : img k (instL k ts) = instL k (simgL ts)` holds for every `k`.
2. **Split-append.** `split` is a left-to-right transducer `go` (`split_eq_go`). Concatenation composes runs (`go_append`), so `split_append : split (u ++ u', v ++ v') = split (u, v) ++ split (u', v')` for balanced aligned `(u, v)`. Its periodic form `go_rpt` says that a period that returns the transducer's state is read as a power of its pieces.
3. **The family.** `famS` holds the 51 symbolic pairs. The engine `eng` runs `go` on symbolic words, and `eng_sound` proves, for every `k ≥ 5`, that a successful run returns exactly the pieces of `go`. Kernel evaluation (`decide +kernel`, about 11 s) runs it on the 51 images and on the seed. It checks that every piece lies in `famS` up to merging runs of `1` (`norm_sound`), that every non-coincident pair has a coincident child, and that a depth/parent list generates `famS` from the seed. `certificate_uniform k : Certificate k (0y, y0) (fam k)` for `k ≥ 5`. `certificate_all k : ∃ G, Certificate k (0y, y0) G` for `k ≥ 2`, the cases `k = 2, 3, 4` taken from the data module. Axioms: the standard three.

What the plan got wrong, found by prototyping the engine in Python before the Lean port:

- **Images have periods of length about `k²`, out of phase.** Splitting blockwise was not enough. `σ_k²(1)^k` occurs on both sides with phases differing by `k + 2` letters. The engine therefore needs two instantiation-preserving rewrites: rotation, `a (w a)^n = (a w)^n a`, and a phase cut, `(uv)^(n+1) = u (vu)^n v`. Each is a lemma (`rpt_rot`, `rpt_split`). The engine's choice of rewrite is heuristic and carries no weight.
- **Cuts fall mid-period.** The periodic rule had to require that the state after one period equals the state before it, not that the period ends at a cut.
- **The bound is `k ≥ 5`, not `k ≥ 4`.** At `k = 4` the engine runs out of exponent before the outer periods align (36 of 51 pairs fail). The `k = 4` case is covered by `Data.certificate4`.
- **No induction on `k` is needed.** The engine works once on symbolic data, and `eng_sound` transfers the result to every `k`.

Controls: `fam5_eq_cert5` (the family at `k = 5` equals the independent fixed-`k` certificate as a set), `fam_length`, and two audit refusals: `split_append` without balance, and the uniform certificate claimed from `k ≥ 4`. The proof-bank inventory tool learned that `mutual … end` is a scope (regression test `test_mutual_block_is_an_unnamed_scope`).

## Follow-up (2026-11-30): `k = 1` closed

**Done (compiled).** `Psc.BetaFamilyUniform.certificate_pos k : 1 ≤ k → ∃ G, Certificate k (0y, y0) G` ([`PscVerif.BetaFamilyAllK`](../proof/PscVerif/PscVerif/BetaFamilyAllK.lean)). The `k = 1` case is `K1.certificate1 : Certificate 1 (0121, 1210) cert1`, with `cert1` the 515-pair closure. The proof uses no new mathematics: the same `Certificate` structure, discharged by kernel evaluation (`decide +kernel`). Axioms: the standard three.

The reversal needed three changes of representation, not a smaller closure. Other inputs `x` and the powers `σ_1^2`, `σ_1^4` and `σ_1^6` were tried first and do not shrink the closure. The long pairs also have no shift or period structure to compress symbolically: 2597 of 4872 positions mismatch.

1. **Indexed checkers** ([`PscVerif.BetaFamilyIndexed`](../proof/PscVerif/PscVerif/BetaFamilyIndexed.lean)). Membership tests are replaced by index lists. `closedIdxB` compares each pair's children with the listed pairs, `rankIdxB` names a lower-rank child, `depthIdxB` names a parent at the previous depth, and `seedIdxB` names the seed's factors. `certificate_of_idx` turns them into a `Certificate`. `lifted` now follows from closedness through `img_bal` (`σ_k²` preserves balance on words over `{0, 1, 2}`), instead of being re-evaluated.
2. **Numeral data** ([`…K1Data`](../proof/PscVerif/PscVerif/BetaFamilyBalancedPairsK1Data.lean)). Words are base-4 numerals and child lists are base-1024 numerals, both little-endian, with each digit one more than its entry, decoded by `decB` with fuel. List literals of this size exhaust the elaborator's `maxRecDepth` (the 16 577 child indices) or take more than 13 GB (string data plus lookups: one pair of length 4872 was killed at 13.7 GB). As numerals the module elaborates in about 4 s. `letters_cert1` is proved from the decoder (`decB_four_lt`) instead of being evaluated: evaluating it took more than 4 minutes.
3. **Chunked modules** ([`…K1Closed0`](../proof/PscVerif/PscVerif/BetaFamilyBalancedPairsK1Closed0.lean) to `…Closed7`, assembled in [`…K1`](../proof/PscVerif/PscVerif/BetaFamilyBalancedPairsK1.lean)). The closedness check is split into 33 chunks of at most 6000 first-component letters each, distributed over 8 modules of about 280 s each. The modules form one import chain, so one part builds at a time (two chains overloaded the CI runner). Comparing a child of length 4872 needs `maxRecDepth 1000000`; without it the kernel reports deep recursion.

**Pitfalls (measured).**

- With all 33 chunks in one module, a run took more than an hour, memory grew to 9.7 GB, and the run was stopped. The same chunks as separate processes total about 38 min.
- Lake builds independent modules at once. Eight parallel parts reached 14.8 GB within 10 s. Two import chains passed locally, but in CI the runner was shut down while both chains built alongside the rest of the library. The committed layout is a single chain, one part at a time.
- `lean` writes no output to a redirected stdout until it exits. A silent log therefore does not show where time goes; time each chunk as its own process.

**Replay and reuse.** The Mojo driver reproduces the committed packet, and the renderer `tools/make_indexed_certificate.py` reproduces the committed modules from it byte for byte (`--check`). The method, its trust boundary, the replay commands and how to reuse it are in the [indexed kernel certificates note](indexed-kernel-certificates-2026-11-30.md).

**Cost.** A rebuild of `k = 1` takes about 38 min locally as a single chain (about 19 min as two chains), and an estimated 55 min on a CI runner (8 parts at about 410 s). The beta-numeration workflow timeout was raised from 60 to 120 minutes.

**Controls.** The audit refuses `certificate1` claimed at `k = 2`, and `certificate_pos` claimed without `1 ≤ k`. The data are computed by the canonical Mojo driver `kernel/klosw_certificate.mojo`, reproduced by the Python oracle `oracles/python/klosw_balanced_pairs.py`, and rendered by `tools/make_indexed_certificate.py`. They carry no weight: the kernel re-checks every claim.
