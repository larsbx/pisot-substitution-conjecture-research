# Classical stationary PSC: external theorem, source import and native correspondence (2026-12-12)

**Live obligations:** [Post-stationary obligation register](psc-post-stationary-obligations-2026-12-12.md) — prioritized P0 native correspondence/backward transfer, P1 constructive certificates and effective bounds, P2 independent structure and nonstationary generalization.

## Decision

The stationary irreducible Pisot substitution spectrum theorem is accepted as an **imported theorem** for research progression. Chunqing Liu and Chuyu Liu's [final English manuscript](https://github.com/smilexiaoyu/pisot-substitution-paper/commit/df590834239dcfa8c9e170946674a1c7f51c48e6) was released December 8. The [PaperLib integration and verification record](https://github.com/google-deepmind/formal-papers/commit/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e) dated December 9 supplies the actual formal declarations and records independent maintainer verification. This supersedes the December 11 external-status assessment that only considered Best–Peres.

The scope is **all finite alphabets**, irreducible rational characteristic polynomial with a Pisot root greater than one, non-erasing substitution (automatic in the primitive standing regime). Neither determinant one, bounded word length, a finite carrier certificate nor an assumed coincidence is a conclusion-threatening extra premise. The general result is standard-only in the reported audit; it establishes the symbolic dynamics and suspension with any positive Perron length vector at the Pisot eigenvalue.

No independent human specialist review is asserted. PaperLib's separate general caution about formal/semantic correspondence applies. The claim's source is a pinned external proof, not a new native PscVerif proof.

## 1. Primary sources and verification boundary

| Evidence | Pin / finding |
| --- | --- |
| Manuscript | [Liu–Liu final English source](https://github.com/smilexiaoyu/pisot-substitution-paper/tree/df590834239dcfa8c9e170946674a1c7f51c48e6), released 2026-12-08 |
| Author submission and maintainer review | [formal-papers-2026 #25](https://github.com/google-deepmind/formal-papers-2026/pull/25), December 9 independent maintainer report |
| Integrated PaperLib source | [google-deepmind/formal-papers@c563da3cfb34c6d5f92a43ef54308b0029b3ff4e](https://github.com/google-deepmind/formal-papers/tree/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e) |
| Source toolchain | Lean 4.36.0; Mathlib 4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; pinned manifest blob `e479ef2b019d18bfda3b7efaea7d97f769c189a6` |
| PaperLib maintainer evidence | Clean warning-fatal build, 13/13 staged checks, linter/module/kernel checks, 1,711 declarations standard-only, zero megatheorems; reported original proof-term acceptance by six kernels. This is their report, not a claim that PSC ran six kernels or that public CI independently completed the full build. |
| PSC pinned consultation | [run 48949827871/job 150554144580](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48949827871/job/150554144580), passed before implementation at main `94dc02f32a1268225918cd297a7c5c969485b237` |
| PSC pinned source identity | [run 48949827871/job 150554144732](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48949827871/job/150554144732), passed; verifies exact source object pins, not theorem elaboration |
| PSC independent import replay | [source-bound isolated replay workflow](../.github/workflows/psc-external-closure-source-audit.yml); candidate pending replay, requires all 15 exact standard-only receipts and actual native word/incidence sources compiled in the same external toolchain |

## 2. Formal statement and correspondence

Source: [PureDiscreteSpectrum.lean](https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum.lean), source blob `c3d189891f6296b4471dbbde624af84b22674f46`; [Basic.lean](https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/Basic.lean), blob `956e56d9dbbd043e61ed773681c84038f11cd9b1`; [Target.lean](https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/Target.lean), blob `f4b238bcc96955838a53f77f812714b3fd819590`.

The imported symbolic theorem is `PaperLib.SymbolicDynamics.Substitution.pisotSubstitutionConjecture`; its quantified target in Basic is
`∀ n : ℕ, PisotSubstitutionConjectureFor (Fin n)`, where the latter expands to the implication from `IsIrreduciblePisot` to `HasPureDiscreteSpectrum` for every substitution. The direct universal-alphabet declaration is `hasPureDiscreteSpectrum_of_isIrreduciblePisot`. The conclusion asserts unique ergodicity and pure discrete Koopman spectrum on the legal two-sided subshift, not just existence of some eigenfunctions.

The fourth public endpoint, `pisotSubstitution_shift_and_suspension`, supplies nonemptiness, symbolic PDS and the existence of the Pisot eigenvalue and positive lengths, and PDS for **every** positive Perron length vector. `Native.native_irreducible_pisot` proves the expanded native PaperLib shift/suspension proposition for an explicitly given positive-cardinality alphabet, primitive incidence and Pisot root. The target predicates assert a unique invariant probability and density of the complex L² span of genuine dynamical eigenfunctions. Legal words are contiguous factors of actual iterated letter images; the suspension identifies roof crossings with one shift. This is the mathematical measure-spectral conclusion intended in the standing PIP regime.

Incidence and words: PaperLib's public row matrix is the transpose of PSC's column convention; its underlying geometric integer matrix uses the same column convention as PSC. Thus characteristic polynomial and determinant agree, and primitivity transfers via positive powers and transpose. In PSC the positive Perron row satisfies the letter-length sum formula at each image. The external proof's root predicate excludes zero other roots, which is automatic from irreducibility and a real root greater than one. No hidden unit restriction. These statements are read from the actual definitions, not assumed via a theorem name.

The [import adapter](../archive/2026-12-12/paperlib-stationary-psc/PaperLibStationaryPSC.lean) proposes to prove exact source-bound equality of both incidence conventions, rational characteristic polynomial, literal substitution and its iterates, legal words, and the Perron length predicates. It then applies the external theorem using the real PSC incidence and word sources, with the PaperLib dynamical conclusion. Its independent hosted replay is required before calling the adapter Lean-verified. This does not yet identify native PSC placed-tile hull/measures with PaperLib's suspension.

## 3. Independent research after the stationary result

- **Best–Peres:** the [December 11 pinned audit](best-peres-2026-12-11-audit.md) retains five literature inputs for its own spectral endpoint and four for the quantitative endpoint; do not credit the Liu–Liu verification to that unrelated proof. [#709](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/709) provides the conditional native estimate-to-diagonal transfer. [#710](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/710) is the reverse finite-seed bridge, with source-verified 41 receipts at the proof revision; its independent integration status remains separate.
- **Work backward:** apply the stationary imported theorem to native PIP data after source-bound incidence, word, shift and measure correspondence. The written ledger's `PDSImpliesG1`, `PDSImpliesSeedwiseTermination`, formal productivity and coincidence-rank consequences are possible downstream consumers. Their hypotheses, prior proof/import dependencies and exact literal occurrence quantifiers must be rechecked before any native registration. An implication plus the spectral theorem is a mathematical dependency route, not a receipt for native executable witnesses or independent validation.
- **Constructive work:** complete exact carrier extraction, positive first-hit witnesses, rational/geometric contraction certificates and effective parameter bounds. Existing independently proven finite/family results preserve value even when their spectral corollary is externally known.
- **C4/H4:** ordered defects, rank and geometry, specifically actual realization, seam compatibility, and cohomological correspondences, remain independent research objectives. Do not infer their governed gates merely from the spectral conclusion.
- **Nonstationary:** the stationary theorem does not address arbitrary S-adic directives; uniform nonstationary Pisot/recognition, height, quantitative and effective conditions remain separately scoped.

## 4. Refusal conditions and controls

Use the actual theorem declaration, not an abstract axiom that asserts PSC; verify the exact source/manifest and standard-only axiom sets. A transposition error for asymmetric substitutions must be rejected. Different Lean compiler and Mathlib versions mean binary proof objects cannot simply be dropped into PscVerif (Lean 4.34.0-rc2). Preserve the canonical proof bank, never silently substitute an imported semantic predicate for a native one, and do not transfer to nonstationary, arbitrary-source, reducible or stronger constructive claims by fiat. No proof-bank, theorem-source, TLA establishment-rule or unrelated governed claim changes are made by this import. Independent human validation remains pending.
