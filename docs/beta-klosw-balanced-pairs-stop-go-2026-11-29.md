# Echoing input for the σ_k² fixed word: balanced-pair stop/go and certificates (2026-11-29)

Status: research-design decision plus compiled finite certificates for `k = 2, …, 6`. The echoing lemma and the transcendence theorem built on it are external and not formalized. No PSC claim, ledger entry, vendor pin or theorem status change. Independent human review pending.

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

For `k ∈ {2, …, 6}`: by **KLOSW Lemma 8** (external), `w` is echoing, since it is not eventually periodic by `word_not_eventuallyPeriodic`. By **Theorem 9** (external), `Σ w_n β^{-n}` lies in `ℚ(β)` or is transcendental for every algebraic `β` with `|β| > 1`. With `ξ_{k,m} = Σ w_n β_m^{-n} + 1/(β_m - 1)` and `xi_not_mem` (compiled), `ξ_{k,m}` is transcendental for `m ≥ 4`. This is a second route, independent of Adamczewski–Bugeaud and of the Pisot conjecture.

## Negative controls / counterexamples

- Seed matters: the repository's swap-seed termination is not used and is not claimed to imply this one.
- Finite closure alone is not coincidence: `rankB` with all-zero ranks is refused.

## Decision

- **Proceed (done)** for `k = 2, …, 6`.
- **Defer** uniform `k`. The closure has 51 pairs for `k = 4, 5, 6`, with lengths growing by 3 per step. That is an exploratory pattern, not a theorem; a parametric family of pairs like `C4ParameterFamilyWords` would be needed.
- **Stop** `k = 1` by kernel evaluation (measured 2026-11-29, below).

## Follow-up (2026-11-29): linear split, `k = 1`, Quint replay, uniform `k`

**Linear split.** `split` is now the accumulator recursion `splitGo` on running count differences, linear in the pair length. The quadratic `splitAux` stays as the specification (`split_spec : split p = splitAux p.1.length p.1 p.2 [] []`, by `splitGo_eq`), so `split_bal` and `split_flatten` are unchanged in statement. The certificates re-check in the same time; the kernel cost lies in `img` and the membership tests, not in `split`. Audit: 928 declarations, 729 theorems.

**`k = 1`: stop.** The closure, computed by `#eval` with the compiled checkers, has 515 pairs, 168 486 letters in first components, longest component 4872. One closedness check must evaluate images totalling 867 700 letters, against 16 658 for `k = 2` and 27 982 for `k = 6`, a factor of 30 to 50 over the largest certificate now checked, with membership tests on top. `native_decide` is excluded by repository policy. Redirect for `k = 1`: a different input `x` or a different power of `σ_1` may give a smaller closure; that is untried.

**Quint replay (done).** Modules `BalancedPairs` and `BalancedPairFamily` of [`proof/quint/BetaNumeration.qnt`](../proof/quint/BetaNumeration.qnt) recompute the seed, the factorisation and the closure from `σ_k` alone, for `k = 2, …, 8`, and check size, closedness, balance and coincidence. Four mutants are rejected. See the [Quint note](beta-numeration-quint-2026-11-28.md).

**Uniform `k`: plan, not done.** A uniform certificate needs:

1. symbolic words with block powers `1^k`, with `img` computed on them (the images of `(01^k2)^k` have about `9k + c` pieces);
2. a split-append lemma, `split (u ++ u', v ++ v') = split (u, v) ++ split (u', v')` when `(u, v)` is balanced, so that a symbolic pair splits blockwise;
3. the 51-pair family as data indexed by `k`, with `closed`, `rankB` and `depthB` proved by induction or by a normal form in `k`, for `k ≥ 4`.

The exploratory 51-pair family reproduces the closure for every `k = 4, …, 25` (scratch computation) and for `k = 7, 8` in Quint. None of this is a theorem yet.
- **Defer** the flow↔subshift link; it is not needed for `k ≤ 6`.
