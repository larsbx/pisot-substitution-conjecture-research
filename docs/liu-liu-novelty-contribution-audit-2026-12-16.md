# Novelty and contribution audit: Liu–Liu rigidity and PSC

**Audit date: 16 December 2026. Refreshed repository baseline: `261ecebb340ea1e4da22a700e568e49348aa424f`.** The initial review used `524c41fa4ced0cb2951faa54dccf8d5a879ffd26`; the contribution register and consultation were refreshed after #744 merged. This is a comparison of statements, proof mechanisms and repository contributions. It is not an exhaustive priority determination or an independent human referee report.

Read the companion [rigidity mechanism and irreducibility audit](liu-liu-rigidity-audit-2026-12-16.md) for the proof reconstruction, declaration crosswalk and exact negative-control algebra. The [route consultation](route-preflights/liu-liu-rigidity-novelty-2026-12-16.json) records the repository-wide reuse decision.

The source pins are Liu–Liu `df590834239dcfa8c9e170946674a1c7f51c48e6`, PaperLib `c563da3cfb34c6d5f92a43ef54308b0029b3ff4e`, and Best–Peres `84f475a9b5fa8d0163fb2604c584fbd2ad70ce65`. Correctness, formal verification, theorem scope and historical originality are separate questions.

## Finding

The strongest precise contribution candidate in Liu–Liu is the arbitrary-seed cyclicity and resulting uniform comparison of finite cycle growth, together with its use to force typical phase multiplicity one. The lattice representation, incidence-to-spectrum question, Perron-coordinate independence, geometric-realization framework and coincidence-to-spectrum implications have substantial prior literature. The bounded-height division argument also occurs explicitly in Best–Peres. The contribution of this documentation change is source reconciliation, hypothesis tracing, exact negative controls and trust-boundary clarification; it does not originate Liu–Liu's theorem or mechanism.

“Distinctive in the reviewed sources” is the appropriate finding for the mechanism. “First proof,” “new to the literature,” and “our proof of PSC” are not supported by this audit.

The arithmetic hypotheses force **pure discrete spectral type**. This audit does not establish that the characteristic polynomial alone specifies the entire eigenvalue set, Rauzy window or ordered dynamical system. Physical space is one-dimensional; the parameter $d$ is alphabet cardinality, equal to algebraic degree under irreducibility. The cycle argument concerns $d\ge2$; the unary case is separate.

## Principal claim/source table

| Component | Exact primary comparison | Contribution assessment |
|---|---|---|
| Pure discrete spectrum in the two-letter case | Barge–Diamond (2002), principal result on strong coincidence; Hollander–Solomyak (2003), main theorem; Sirvent–Solomyak (2002), Corollary 5.4 | Established special case. Do not present two-letter arithmetic-to-spectrum rigidity as new. |
| Prefix matrix retaining letter positions | Bufetov–Solomyak (2020), Definition 3.1, Eq. (3.1), and Remark 3.2; Liu–Liu §3.1 identifies its matrix with an abelianized Fox derivative and the transposed spectral-cocycle matrix after exponential substitution | Inherited representation. Using ordered prefix monomials rather than only incidence counts is essential, but the representation itself is prior art. |
| Bounded discrepancy and transfer to compact-group coordinates | Adamczewski (2003), Theorem 13(i), and the earlier Dumont–Thomas/Gottschalk–Hedlund machinery explicitly acknowledged by Liu–Liu §2 | Established infrastructure. The novelty issue starts after these reductions. |
| Nonunit ancestral phase realization and regular finite fibres | Baker–Barge–Kwapisz (2006), Definition 3.1 and Theorem 4.2; compare Liu–Liu Lemma 4.1 | Prior geometric structure includes bounded fibre size, a.e. constant coincidence rank and noncoincident distinct regular histories. Merely constructing a finite extension is insufficient for PSC. |
| Finite extension without a combinatorial coincidence hypothesis | Durand–Petite (2023), Theorem 1.1 and its discussion | Their domain-exchange representation has an a.s. constant-to-one torus factor. The discussion explicitly leaves measurable conjugacy to the toral rotation to be proved. Thus degree-one rigidity is a substantive extra step. |
| Galois/minor/Taylor exclusion of small invariant sectors | Liu–Liu Lemma 3.2 and Proposition 3.3; formal endpoint `General20.no_small_stable_columns` | The specific all-degree composition of standard algebraic operations is a distinctive mechanism in the inspected corpus. The audit does not establish priority for each elementary ingredient or for this composition across all literature. |
| Every nonzero cycle generates, and any two fixed cycle norms remain comparable | Liu–Liu Proposition 3.3 and Theorem 3.1 | Stronger structural statement than a bound for a selected collection of geometrically constructed cycles. This is the cleanest proposed novelty unit. |
| Division by a Laurent polynomial with a constant uniform in inflation depth | Liu–Liu Lemma 3.4; Best–Peres Lemma 7.1 | Shared contemporary ingredient: both use a unique least-height monomial and a truncated geometric-series inverse. It cannot be claimed as unique to Liu–Liu on this evidence. |
| Fixed slow cycle versus a fast cycle from persistent noncoincidence | Liu–Liu Lemmas 5.2–5.3, §§5.2–5.3, and Theorem 5.1 | The particular assembly is distinctive within the compared proof routes. The key new work is forcing multiplicity one, rather than the known spectral consequence of multiplicity one. |
| Coincidence implies pure discrete spectrum | Barge–Štimac–Williams (2013), Theorem 3.1 and Corollary 3.3; Barge–Kwapisz (2006), Theorems 7.3/9.3 and Corollary 9.4 | Established endpoint criteria. Do not equate general criterion with verification of its coincidence premise. |

### A precise comparison with Best–Peres

Best–Peres proves a quantitative positional-mismatch bound in Theorem 2. Its Lemma 6.1 establishes spanning by a geometrically defined family of difference cycles, through weighted point measures and annihilator arguments. Lemma 7.1 controls denominators. Proposition 7.3 applies the Barge–Štimac–Williams periodic-tiling criterion. The source is pinned to `84f475a9b5fa8d0163fb2604c584fbd2ad70ce65`.

This differs logically from arbitrary-seed cyclicity: a collection spanning a vector space does not make the orbit of each nonzero vector span it. Likewise, a common sub-Perron upper bound does not imply pairwise comparability of all nonzero norms. These are reasons to isolate Liu–Liu's comparison theorem as its own contribution unit. They are not a priority claim or an assertion that the two proofs have no common ideas.

The quantitative conclusion and the uniform-comparison conclusion should occupy different rows in a contribution register. Neither an upper bound nor existence of a common descendant, by itself, supplies an implemented producer with certified budgets.

## Earlier results: exact qualifications

The 2006 Barge–Kwapisz article is appropriate for geometric realization and coincidence criteria, but care is needed with its single-balanced-pair criterion. Barge–Štimac–Williams explicitly notes a gap in the proof of Barge–Kwapisz Theorem 16.3, affecting Proposition 17.4, and supplies the one-dimensional criterion as Corollary 3.3. The later source should be used for that implication. Its hypothesis includes actual termination with coincidence of the indicated balanced-pair algorithm.

Kellendonk–Lenz, *Equicontinuous Delone Dynamical Systems*, Theorem 5.5, already connects finite local complexity and equicontinuity to periodicity. Hence “a pattern descending to an equicontinuous system must be periodic” is not an unqualified novelty claim. What requires comparison is the precise marked, weighted or packet formulation and how it is applied. Best–Peres explicitly acknowledges this related theorem in §6.2.

The omitted-conjugate obstruction uses standard facts about algebraic integers and Galois conjugation. Its conceptual value here lies in turning a small stable sector of the substitution operator into a forbidden rational product. This audit did not establish whether that exact isolated arithmetic lemma has an earlier named source. It should not be sold as a new theorem in number theory.

## Current public claims and chronology

| Record | What is established by the primary record | What is not established |
|---|---|---|
| Nakaishi, arXiv:2401.07771v1 | Submission history records 15 January 2024. Theorem 13 claims the general irreducible Pisot pure-point conclusion using Rauzy geometry and a mixing argument. | This audit does not validate or invalidate that proof. Its existence prevents a casual “no prior general claim” assertion. The rendered manuscript also carries an internal 2026 date; neither internal date resolves dissemination history. |
| Liu–Liu `df590834239dcfa8c9e170946674a1c7f51c48e6` | Manuscript displays 19 August 2026. The GitHub commit recording the final English manuscript is dated 8 December 2026, 18:15:22 UTC. | The printed date alone does not prove when the decisive argument became publicly available. |
| Best–Peres, Hexagon 2612.00557v1 | Public version is dated 6 December 2026. The public record links the Lean repository and states limitations of human understanding. | A two-day lead over the final English Liu–Liu release does not establish intellectual priority or dependency between the arguments. |

The proper chronology statement is version-specific. No finding here establishes copying, independent discovery or historical priority. That would require dated earlier drafts, complete public commit/release history and comparison of the relevant proof passages across versions.

## Traced S-adic follow-on

The primary source behind the Evidence Press release is:

`ipitchford/when-letter-counts-decide-the-spectrum`, commit `d1b4fb7ca0df8f61ed189f84c5032b5f497dbdd6` (10 December 2026), `manuscript.tex`, version `0.1.0-candidate`, author listed as Anonymous, DOI `10.5281/zenodo.25058668`.

Its §1.6 explicitly credits Liu–Liu's complete-fibre/slow-cycle/overlap strategy. Lemma 17 (§6.6; source label `cyclic`) reproduces the small-stable-subspace argument with attribution to Liu–Liu §3. Theorem 6 claims separation of general S-adic cycle comparison from pure discreteness. This is a candidate source whose theorems were not independently verified in this audit. Its attribution is evidence of contemporary reuse and claimed extensions, not additional validation of the stationary theorem. The primary manuscript was read at the relevant passages; the press page alone was not used to accept its theorems.

For the project contribution register, a broad “extend to S-adic systems” proposal therefore already has a contemporary claimed predecessor. A concrete new contribution would have to specify what it adds: e.g. an independently checked formal statement with the correct recurrence/balance hypotheses, effective certificates, or nonunit coverage. The existing release does not license silently promoting those claims into the accepted stationary route.

## What this repository contributes

The table distinguishes mathematical provenance from implementation and verification. A specialized formal bridge can be useful even when it proves a consequence of existing mathematics. An archived proof receipt does not turn an imported argument into an independent discovery.

| Repository work | Supported contribution | Attribution and scope boundary |
|---|---|---|
| Stationary source import | Actual incidence conventions, characteristic polynomial, literal substitution, iterates, legal words and Perron lengths are identified; the pinned theorem is rebuilt with these sources. | [Import audit](psc-external-closure-2026-12-12.md) and [adapter](../archive/2026-12-12/paperlib-stationary-psc/PaperLibStationaryPSC.lean). Verification and integration; the PDS theorem remains Liu–Liu/PaperLib. |
| Direct native ternary G1 | Source-derived small cycle and common positioned descendants are bound to actual ordered native occurrences and seed-reachable finiteness. | [Small-cycle extraction](../archive/2026-12-12/paperlib-native-g1/PaperLibG1SmallCycle.lean) explicitly attributes its proof bodies upstream; [native adapter](../archive/2026-12-12/paperlib-native-g1/PaperLibG1Native.lean) proves `native_stationary_G1`. This is a derived correspondence, not a second proof of arithmetic rigidity. |
| Native shift and physical hull correspondence | Literal legal-row conjugacy, physical Perron suspension conjugacy, invariant-probability transport and dense eigenspan transport on the actual native carriers. | [Merged P0.2 archive](../archive/2026-12-16/p02/README.md) and [`stationary_native_pair`](../archive/2026-12-16/p02/PaperLibNativeConclusion.lean), integrated by #744. This supplies the native spectral conclusion through the imported stationary theorem, for every positive Perron row under its full hypotheses, including nonunit inputs. It is a formal correspondence contribution; constructive #46 and independent arithmetic-rigidity discovery remain separate. |
| Literal chain and moment dictionary | Exact positioned coefficients, ordered child decomposition, boundary/balance equivalence and native moment projections. | [Intermediate correspondence](psc-paperlib-intermediate-correspondence-2026-12-13.md) already invokes `literal_cycle_comparison_native`; the present explanation does not introduce that theorem into the project. |
| Higher moments and strict carriers | Symmetric prefix projections and the native strict-system-to-fast-cycle reduction. | [Higher-moment correspondence](psc-paperlib-higher-moments-2026-12-13.md) retains the upstream nonzero small-cycle dependency. Equal low-degree moments do not identify the entire chain. |
| Executable coincidence certificates | Exact literal support, occurrence addresses, ranks, contraction witnesses, serialization and sound cap refusal. | [Degree-generic contract](generic-coincidence-2026-12-14.md) and [#46](https://github.com/larsbx/pisot-substitution-conjecture-research/issues/46). These are engineering and formal-verification contributions; a new effective theorem requires its own complete statement and proof. Standard overlap algorithms and graph reachability are prior art. |
| Ordered C4/H4 structure and family classification | Scoped literal-defect identities, cofactor transport, nonunit exclusions, and exact geometric/cohomological correspondences. | [Unit leading-defect review](c4-unit-leading-stop-go-2026-12-08.md) and [family nonconjugacy](c4-family-nonconjugacy-2026-12-12.md). These can carry independent mathematical content beyond PDS, but the originality of each precise specialization needs a separate comparison. Barge–Diamond cohomology and associated-graded tensor methods remain attributed. |
| This audit | Mechanism reconstruction, exact irreducibility-use map, semantic-target review, comparison with adjacent proofs, and reducible failure controls. | Documentation and verification scholarship. It adds no new Lean theorem, numerical census, universal coincidence budget or priority claim. |

### Current acceptance is not inferred from old headings

At the audited baseline, [#733](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/733) has been merged and the current [#44 acceptance record](https://github.com/larsbx/pisot-substitution-conjecture-research/issues/44) records the actual 37-receipt PaperLib 4.36 replay, 31 rebuilt native predecessors and all 46 applicable workflows passing at reviewed head `c02d25e1a851437fb0ad833694cc0b98ef9ac0b1`. This is accepted direct ternary G1 at its recorded scope. Historical candidate/pending text in older documents is retained; open [#745](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/745) owns its status repair.

At the refreshed baseline, [#744](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/744) has merged as `261ecebb340ea1e4da22a700e568e49348aa424f`, incorporating and repairing the conditional spectral transport from draft [#742](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/742). Its `stationary_native_pair` theorem supplies the native legal-shift and ordinary Perron-hull spectral conclusions through the imported stationary theorem, with actual topology, action and measure transport. On reviewed head `5d983f1e4a68b98e0bd44f500e3dd425435d6715`, all 61 reported checks passed. The [hosted P0.2 replay](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/49828932338/job/153531370554) verified 169 modules and 51 named standard-only receipts; [artifact 17016100400](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/49828932338/artifacts/17016100400) has SHA-256 `1ba01c2abefa29612a1bad3fef40ab506209c4f0b5c395c938160b06a597e5c5`.

#44 remains open for its recorded acceptance/review boundary, and independent human review remains pending. Older issue headers and pending language predate #744 and do not establish that the archived correspondence is still unproved. The archive uses its named spectral predicates on the actual native carriers; equivalences with separately named family measures or normalized frequency conventions are outside its stated scope. [#743](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/743) and #735–#741 concern separate effective/producer work, including #46's bounds, serialization and long-witness obligations. Those open branches are not promoted by this audit.

The [governance registry](../claim_governance.toml) still records the original native routes separately: PSC is imported, G1 is open, PDS and C4 are conditional. This audit does not alter those entries. Accepted archived direct G1 and a governed node in the original dependency route are not interchangeable status surfaces.

## Irreducibility and existing controls

The [companion audit, §§3–8](liu-liu-rigidity-audit-2026-12-16.md#7-irreducibility-audit), traces two direct formal uses: `NativePerron.lean: perron_coordinates_independent` supplies Perron-height injectivity from the actual irreducibility conjunct; `NativeNoSmall.lean: native_no_small_stable_ordinary_columns` uses it to identify the full characteristic polynomial with the Perron minimal polynomial. Complete-packet aperiodicity additionally consumes rational independence of Perron frequencies. These hypotheses perform mathematical work.

Its exact Thue–Morse control gives nonzero closed chains $C,D$ with $SC=0$ and $\|SD\|_1=8$, directly refuting norm comparison under the relaxed singular/reducible hypotheses. Twisted Fibonacci supplies an invertible reducible system with Pisot inflation and an extra neutral factor. Neither is a counterexample under the full irreducible Pisot package.

The existing [canonical reducible-control test](../kernel/tests/test_c4_reducible_pisot_controls.mojo) already records the following primitive substitutions with irrational Pisot inflation and explicit strict-closure controls for selected pairs:

| Substitution images | Characteristic polynomial |
|---|---|
| `011/120/2012` | $(x-1)(x^2-3x-1)$ |
| `010/1222/2012` | $(x-1)(x^2-4x+1)$ |
| `1/012/101` | $(x+1)(x^2-2x-1)$ |

These are source-inspected existing controls, not a fresh census or a new spectral classification in this audit. Their extra roots have modulus one. The [intermediate correspondence control](psc-paperlib-intermediate-correspondence-2026-12-13.md) `0110/1001` separately rejects equating vanishing degree-two defects with a zero full Laurent chain.

There is a logical qualification to hypothesis mutation: for a primitive integer matrix, a simple Perron root greater than one with **every other root nonzero and strictly contracting** already forces characteristic-polynomial irreducibility. Factoring off the Perron minimal polynomial would otherwise leave a monic integer polynomial with nonzero constant term of modulus less than one. Thus deleting only the named irreducibility conjunct from PaperLib's strengthened predicate need not enlarge the class. Audit the consumed consequences and the complete predicate, not just whether a theorem statement contains the word “irreducible.”

## Stop/go and concrete contribution targets

**Proceed** with the source-pinned audit and reuse of the accepted native correspondences at their exact scopes. **Stop** any description of this PR as an original proof of the general stationary conjecture, a new invention of the prefix matrix or finite-fibre model, or the first use of bounded-height denominator removal.

The best next mathematical targets should add a precisely stated result beyond the cited inputs:

1. **Effective extraction:** a total, source-bound producer with a proved bound from explicit finite input data, including complete occurrence/support reflection and resource refusal. Existential common descendants and Best–Peres's mismatch exponent do not themselves supply this executable contract. Coordinate with #46 and its open PRs.
2. **Literal-order structure and classification:** finish a specific ordered invariant, realizability exclusion or family nonconjugacy theorem with its full quantifiers. PDS alone does not settle these classification questions; compare the exact proposed specialization with existing C4/H4 archives before proceeding.
3. **Nonstationary or presentation-invariant extensions:** state the recurrence, balance, arithmetic and finite-place hypotheses that replace stationary cyclicity, then compare the precise claim with the S-adic candidate above and established PRICE literature. A general proposal to “extend to S-adic systems” is already too broad to serve as an originality claim.

These are contribution targets, not results established by the present PR. The exact reusable result in this audit is the documented implication chain and its hypothesis map.

## Verification boundary

The mechanism report received a separate source and semantic review. The displayed Thue–Morse identities and twisted-Fibonacci matrix data were independently recomputed by exact symbolic arithmetic. Literature comparison was performed separately from the repository contribution review. These are agent/source reviews, not independent human specialist validation.

The documentation change uses the existing current-base route-preflight, Markdown integrity and proof-bank consistency gates, followed by all applicable PR checks. It does not claim a new Lean replay; the separately recorded import, G1 and P0.2 kernel receipts remain identified above. The refresh inspected #744's exact-head check records, replay log, source types and artifact digest. No theorem source, executable kernel, governed status or historical receipt is replaced by this audit.

## Recommended repository wording

> This audit identifies the arbitrary-degree rigidity mechanism in the pinned Liu–Liu proof and maps its essential irreducibility uses to formal declarations. The distinctive mechanism in the sources compared here is that every nonzero lattice cycle generates the full cycle space over the Laurent rational-function field under substitution, yielding a uniform comparison of growth rates. Combined with a nonzero slow cycle and the growth forced by persistent noncoincidence, this excludes phase multiplicity greater than one. The geometric representation and coincidence-to-spectrum framework have substantial prior literature; bounded-height denominator control is also present in Best–Peres. The repository contribution is an independently reviewable mechanism and hypothesis audit with exact reducible controls, not a new proof or a historical priority claim.

## Primary sources and inspection scope

1. Liu–Liu manuscript: <https://github.com/smilexiaoyu/pisot-substitution-paper/blob/df590834239dcfa8c9e170946674a1c7f51c48e6/main.tex>. Final release commit: <https://github.com/smilexiaoyu/pisot-substitution-paper/commit/df590834239dcfa8c9e170946674a1c7f51c48e6>.
2. Best–Peres manuscript: <https://github.com/slakov/pisot/blob/84f475a9b5fa8d0163fb2604c584fbd2ad70ce65/pisot.tex>. Public release and provenance: <https://hexagonmath.org/2612.00557v1>. PDF: <https://hexagonmath.org/pdf/2612.00557v1>.
3. Barge–Diamond (2002): <https://www.numdam.org/article/BSMF_2002__130_4_619_0.pdf>.
4. Hollander–Solomyak (2003): <https://doi.org/10.1017/S0143385702001384>.
5. Sirvent–Solomyak (2002): <https://doi.org/10.4153/CMB-2002-062-3>.
6. Barge–Kwapisz (2006): <https://math.montana.edu/jarek/documents/papers/gcc.pdf>, DOI <https://doi.org/10.1353/ajm.2006.0037>.
7. Baker–Barge–Kwapisz (2006): <https://www.numdam.org/article/AIF_2006__56_7_2213_0.pdf>, DOI <https://doi.org/10.5802/aif.2238>.
8. Barge–Štimac–Williams (2013): <https://arxiv.org/pdf/1107.3598>, DOI <https://doi.org/10.3934/dcds.2013.33.579>.
9. Durand–Petite (2023): <https://www.numdam.org/item/10.5802/ahl.188.pdf>, DOI <https://doi.org/10.5802/ahl.188>.
10. Bufetov–Solomyak (2020): <https://arxiv.org/pdf/1802.04783>, DOI <https://doi.org/10.1007/s11854-020-0127-2>.
11. Adamczewski (2003): <https://doi.org/10.1016/S0304-3975(03)00092-6>. Publisher metadata and Liu–Liu's exact theorem locator were checked; this audit did not download an author copy of the entire article.
12. Kellendonk–Lenz (2013): <https://doi.org/10.4153/CJM-2011-090-3>; publisher PDF gives Theorem 5.5.
13. Nakaishi v1: <https://arxiv.org/html/2401.07771v1>, history <https://arxiv.org/abs/2401.07771>.
14. S-adic primary source: <https://github.com/ipitchford/when-letter-counts-decide-the-spectrum/blob/d1b4fb7ca0df8f61ed189f84c5032b5f497dbdd6/manuscript.tex>; archive <https://doi.org/10.5281/zenodo.25058668>.

## Search scope and limits

This was a targeted primary-source comparison following Liu–Liu's bibliography, the closest contemporary general proof and the newly identified S-adic follow-on. Searches included the theorem titles, cycle comparison, lattice cycles, rational-function invariant sectors, Taylor/exterior-power arguments and multiplicative relations among Pisot conjugates. No general bibliometric census, exhaustive citation-tree review, archive provenance analysis, full proof audit of Nakaishi or the S-adic candidate, or new Lean replay was performed. A failure to find an earlier exact statement is not proof of novelty.
