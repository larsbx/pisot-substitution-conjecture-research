# Transcendence of ξ_{k,m} conditional on KLOSW Lemma 8 and Theorem 9; stop/go for Lemma 8 (2026-11-30)

This note does two things:

1. It replaces the prose "by KLOSW Lemma 8 (external) … by Theorem 9 (external)" of the [balanced-pair stop/go](beta-klosw-balanced-pairs-stop-go-2026-11-29.md) with a compiled theorem whose two external inputs are typed hypotheses.
2. It decides whether to formalise Lemma 8.

Reading the proof turned up a hypothesis that the published statement omits, and the repository's certificates did not satisfy it.

Source: Kebiš–Luca–Ouaknine–Scoones–Worrell, arXiv:2405.05279 v2, read from the HTML on 2026-11-30 (§3.3 Definition 4, §4.1, §4.3 Lemma 8 and its proof, §5 Theorem 9).

## Exact hypotheses

- **Definition 4 (echoing).** `u ∈ {0, …, b-1}^ω` is echoing if for every `ε > 0` there are, for every `n`, integers `0 ≤ r_n < s_n` and intervals `{0} = I_{n,0} < I_{n,1} < ⋯` such that:
  - (1) every `i` with `u_{i+s_n} ≠ u_{i+r_n}` lies in some `I_{n,j}`, `j ≥ 1`;
  - (2) `den(I_{n,1} ∪ ⋯ ∪ I_{n,δ}) ≤ ε` for all sufficiently large `δ` and `n`, where `den(S) = |S| / max S`;
  - (3) `s_n` is strictly increasing, `s_n - r_n ≫ s_n`, and `d(I_{n,j}, I_{n,j+1}) ≫ s_n`, uniformly in `j`.
- **Lemma 8 (as stated).** If `u` is a fixed point of a primitive morphism `φ`, and `φ` lifts to a finite set `Γ` of balanced pairs satisfying the coincidence condition, then `u` is eventually periodic or echoing.
- **Lemma 8 (as proved).** The proof writes `u = x y_1 x y_2 x ⋯` and factors every pair `(x y_i, y_i x)` into `Γ`. That is, it also uses: **for every return word `y_i` of the prefix `x`, `(x y_i, y_i x)` is a product of pairs in `Γ`**. The statement omits this. Read literally, the statement applies to `Γ` = the coincidences `{(a, a)}`, which is trivially closed and satisfies the coincidence condition. It would then make every primitive fixed point eventually periodic or echoing, which is more than the proof gives.
- **Theorem 9.** If `u` is echoing and `β` is algebraic with `|β| > 1`, then `Σ_{n ≥ 0} u_n β^{-n}` lies in `ℚ(β)` or is transcendental.

## Finding: the certificates covered the first return word only

The repository's `Certificate k (0y, y0) G` starts from the first return word `y` of `0`. The return words of `0` in `w` were enumerated by a Python replay on prefixes of length `2·10^5`. There are 6 for each `k = 1, …, 8`. For each `k`, two or three of them have factors outside `G`:

| `k` | return words missing from `G` | closure over all return words | seed-only closure | coincidence |
| --- | --- | --- | --- | --- |
| 1 | `12`, `11`, `111` | 518 | 515 | yes |
| 2 | `112`, `111` | 133 | 131 | yes |
| 3 | `111`, `1112` | 65 | 63 | yes |
| `4, …, 8` | `111`, `1^k 2` | 53 | 51 | yes |

So the gap can be closed: closing over all return words adds two or three pairs and keeps the coincidence condition. It is not closed in Lean yet. That needs (a) a proof that the return words of `0` in `w` are exactly these six, and (b) the extended certificates.

## Compiled (2026-11-30)

Module [`PscVerif.BetaFamilyConditional`](../proof/PscVerif/PscVerif/BetaFamilyConditional.lean). Axioms: the standard three.

- `Echoing`: Definition 4. Clause (2) is read literally: there are `δ₀` and `N₀`.
- `IsReturn`, `ReturnCertificate`: the properties the proof of Lemma 8 uses. `Γ` is closed, lifted, balanced and coincident, and contains the factors of `(0y, y0)` for every return word `y`. Generation from a seed is not required; the proof does not use it (redefined 2026-11-30, see below).
- `Lemma8 E`: Lemma 8 in the form its proof uses, for `φ = σ_k²`, `u = w`, `x = 0`. This instance is a weaker hypothesis than the general lemma: `σ_k²` is primitive, and `σ_k²(0)` begins with `0`.
- `Theorem9 E`: Theorem 9 for real `β`, again weaker than the published statement.
- `xi_transcendental_of`: for **any** predicate `E` satisfying `Lemma8 E` and `Theorem9 E`, and any `k ≥ 1`, `m ≥ 4` and metallic base, `∃ G, ReturnCertificate k G` implies `Transcendental ℚ ξ_{k,m}`. This does not depend on the reading of Definition 4.
- `xi_transcendental`: the same with `E = Echoing`.
- The proof:
  - `ξ = r α + r / (1 - r)` with `α = Σ w_n r^n` and `r = 1/β` (`xi_eq`);
  - `ℚ(β) = ℚ + ℚβ`, by reducing modulo `X² - mX - 1` (`exists_of_mem_adjoin`);
  - `xi_not_mem` excludes `ℚ(β)`;
  - algebraic numbers form a field, which carries transcendence from `α` to `ξ`.
- Control `echoing_of_periodic`: periodic words are echoing. So `Echoing` is not empty, and `Lemma8` is not satisfied vacuously by a mis-stated definition.

Audit additions:

- endpoints `xi_transcendental` (`ConditionalType`) and `echoing_of_periodic` (`EchoingPeriodicType`);
- refused: the conditional theorem with a seed-only certificate in place of `ReturnCertificate` (`ConditionalSeedOnlyType`), and "every word is echoing" (`EchoingAllType`).

## Stop/go: formalising Lemma 8

The proof is about one page. It cites no external theorem, but it asserts four facts without proof:

| Step | Content | Estimate |
| --- | --- | --- |
| (a) | the return words of `x = 0` are known and their pairs factor into `Γ` | finite. It needs a proof that the six return words are complete (factor-language argument through `σ_k²(ab)` over the two-letter factors `ab`) and extended certificates (+2 or +3 pairs). **Small to moderate.** |
| (b) | `w` is uniformly recurrent | standard for primitive substitutions. **Moderate.** |
| (c) | `|π₁ φ̃ⁿ(γ)| ≤ c₀ |π₁ φ̃ⁿ(γ')|` uniformly in `n` | follows from a positive incidence matrix (column ratios of `Mⁿ` stay bounded). **Small to moderate.** |
| (d) | the coincidence condition makes the mismatch density in `φ̃ⁿ(w)` decay to `0` | "not difficult to see", unproved in the paper: coincidences map to coincidences, and every mismatch produces one within boundedly many steps. **Moderate.** |
| (e) | the construction of `r_n`, `s_n`, `I_{n,j}` and the three clauses of Definition 4 | interval bookkeeping over the decomposition of `φ̃^{n₀}(w)` into runs. **Large.** |

Estimate: several thousand lines of Lean. Steps (d) and (e) carry the risk, since the paper gives them in a few sentences.

**Decision.**

- **Proceed** with (a). It is finite, uses the existing certificate tooling (`tools/make_indexed_certificate.py` with seeds from all return words), and turns the `ReturnCertificate` hypothesis of `xi_transcendental` into a theorem. After that, the transcendence of `ξ_{k,m}` for every `k ≥ 1` depends only on Lemma 8 and Theorem 9, as typed.
- **Stop** (b)–(e) for now. The cost is high, the value is to remove one of two external results, and the other (Theorem 9, via the Subspace Theorem) stays external in any case. **Redirect:** revisit (b)–(e) after (a). Write (d) and (e) as a full paper proof first and check them against the published text; only then estimate the Lean work.
- **Defer** the complex-`β` form of Theorem 9. It is not needed for the real metallic `β`.

## Follow-up (2026-11-30): the return hypothesis discharged

**Done (compiled).** `ReturnCertificate` holds for every `k ≥ 1`. So the transcendence of `ξ_{k,m}` now depends only on KLOSW Lemma 8 and Theorem 9 as typed:

`xi_transcendental_klosw : Lemma8 Echoing → Theorem9 Echoing → ∀ k ≥ 1, ∀ m ≥ 4, ∀ B, Transcendental ℚ ξ_{k,m}`

Axioms: the standard three.

- **Completeness of the return words** ([`PscVerif.BetaFamilyReturns`](../proof/PscVerif/PscVerif/BetaFamilyReturns.lean)).
  - Every image `φ(a)`, `φ = σ_k²`, contains `0`. So a return word of `0` in `φ(u)` is either internal to one block or the `0`-free tail of one block followed by the `0`-free head of the next (`ret_append`).
  - The tails are `1^k 2` and `1`, the heads `ε`, `1` and `11`, and the only internal return words are `1^k 2` and `ε`.
  - Hence every return word of `0` in `w` lies in `cand k = {ε, 1, 11, 111, 1^k 2, 1^k 21, 1^k 211}` (`occurs_mem_cand`), for every `k`.
  - The argument is on lists, by induction over `u`, and reaches `w` through its prefixes `σ_k^{2n}(0)`. `1^k 211` does not occur in `w`; it is a harmless over-approximation.
- **Irreducibility.** `(0y, y0)` is irreducible when `y` has no `0` (`split_return`): until the last letter, the left accumulator holds exactly one more `0` than the right.
- **Certificates** ([`PscVerif.BetaFamilyReturnCertificate`](../proof/PscVerif/PscVerif/BetaFamilyReturnCertificate.lean)). `G ++ retPairs k`, with the seven candidate pairs added, contains every return pair by construction (`extend`). What is checked is that the images of the seven pairs factor into `G` and reach a coincidence:
  - for `k ≥ 5`, once, symbolically, by the engine (`retS_check`, `decide +kernel`);
  - for `k = 1, …, 4`, by kernel evaluation against the fixed certificates (`ret1` … `ret4`).

  All checks together take seconds.
- **Redefinition.** `ReturnCertificate` no longer requires a `Certificate` from a seed, since `G ++ retPairs k` is not generated by the seed alone. It lists the properties the proof of Lemma 8 uses: closed, lifted, balanced, coincident, return-closed. This makes the hypothesis `Lemma8` range over more sets `Γ`. Those are exactly the sets the published proof handles.
- **Control.** `seedOnly_not_returnClosed : ¬ ReturnCertificate 2 Data.cert2`. The return word `111` occurs at position 26 of `σ_2⁴(0)` (`isReturn_111`), and `(0111, 1110)` is not in the seed-only certificate. The audit also refuses `ReturnCertificate` from `k = 0` and transcendence from Theorem 9 without Lemma 8.

Decision (a) of the stop/go above is done. (b)–(e) remain stopped.

## Negative controls / counterexamples

- Lemma 8's literal statement applied to `Γ` = the coincidences is the counterexample to reading it without the return hypothesis.
- The seed-only form of the conditional theorem is refused by the audit, so the gap cannot silently return.
- `echoing_of_periodic` shows `Echoing` is satisfiable. Eventually periodic words do not refute anything here, because Lemma 8's conclusion allows them and `w` is not eventually periodic (`word_not_eventuallyPeriodic`).

## Non-claims

- No transcendence result is unconditional here: `ξ_{k,m}` is transcendental **if** Lemma 8 (in the form its proof uses) and Theorem 9 hold. The return-closed certificate is now a theorem (`returnCertificate_pos`).
- Definition 4's clause (2) is ambiguous. The literal reading is used, and `xi_transcendental_of` is stated for any predicate so that it does not depend on the choice.
- The return words are now proved to lie in a seven-element candidate set for every `k` (`occurs_mem_cand`). Which six of them occur was enumerated in Python and is not needed.
