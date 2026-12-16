# PSC #44 • Native dynamical correspondence

Local verification on 16 December 2026. Hosted acceptance is recorded separately in the PR checks.

## Result

Read the opening lines of the workflow artifact’s Reaudit.log for the actual Lean type of Psc.ExternalP02.stationary_native_pair. For any positive finite alphabet, assume a strictly positive power of the column incidence matrix, irreducibility of its rational characteristic polynomial, a real root β > 1 and all distinct other roots of modulus strictly between zero and one. A positive Perron row exists. For every such row, the native legal shift and ordinary placed hull have unique invariant probabilities and dense spans of the respective L² eigenfunctions. The theorem uses the imported stationary proof. It places no unit determinant, recognition, supplied measure, conjugacy or spectral hypothesis on the caller.

## Proof and evidence

1. PaperLibNativeRows uses the literal word dictionary, reverses the infix equality as required by Lean, and accounts for natural-to-integer list coercion. The row map preserves every signed coordinate. Shift equivariance uses commutativity of integer addition.
2. PaperLibNativeP02 produces actual placed primitivity and geometry. The map on a row and height translates the inverse anchored itinerary by that same height. The roof identification descends through the upstream quotient. Half-open coordinates establish injectivity. The proof retains the full real action.
3. PaperLibNativeP02Measure transports invariant probabilities both ways. PaperLibNativeSpectralTransport repairs six section-variable inclusions from PR #742 at c31024e5d4e52235b203d638d7f57b8ecac09af8. The six changes make the action and measurability hypotheses available inside the proofs. It proves unitary pullback, Koopman intertwining and dense eigenspan transport. Flow frequencies use exp(iωt).
4. PaperLibNativeAssembly uses the inverse row map and forward physical map. PaperLibNativeConclusion reuses the exact stationary_psc_incidence declaration with the six declarations already supplied by the G1 dictionary. Importing both full adapters would duplicate those declarations. The final module imports upstream FullConjecture directly.

The local build used Lean 4.36.0, the Mathlib release cache and dependency source archives at manifest revisions. It compiled the 132 PaperLib and 31 PSC source modules in lock.json, then checked the six proposed modules as dependencies became available. Only the isolated 4.36 copies of three native sources received lean436.patch. It adjusts FreeMonoid lemmas, an explicit real inequality and the discrete subgroup API. No native 4.34 objects entered the build. The compiler emitted nonfatal linter and deprecation warnings.

All 51 named reports matched again after importing the final module. This count includes 17 spectral endpoints and the existing stationary adapter. The original G1 receipts are separate. The six target modules also passed leanchecker replay from imports with the same Lean kernel. This does not constitute independent human or alternate-kernel validation. The finite controls are separate calibration checks.

## Reproduction

Use PSC 524c41fa4ced0cb2951faa54dccf8d5a879ffd26 and google-deepmind/formal-papers c563da3cfb34c6d5f92a43ef54308b0029b3ff4e. With Lean 4.36 on PATH, prepare PaperLib's pinned Lake Git dependencies with the Mathlib cache. Run from this directory.

```sh
python3 controls.py
python3 spectral_controls.py
python3 replay.py /path/to/psc /path/to/formal-papers /fresh/output
```

The packaged Git dependency check is stricter than the local archive-based build. Staging from the two pinned repositories, applying the patch, matching all hashes, controls and receipt auditing were tested. The complete packaged Git dependency invocation was not run end to end. The local build used direct Lean invocations and a parallel scheduler. The workflow emits the six logs, imported type and reports, dependency results and checker log.

This archive incorporates the spectral module and finite controls of draft #742. Keep this single definition site. Independent review remains pending. The theorem uses the proposed spectral predicates on the actual native carriers. Further equivalences to separately named family measures or normalized frequency conventions are outside this result. No change to the constructive programme in #46.
