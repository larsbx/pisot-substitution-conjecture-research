# Source-bound PaperLib to native G1 candidate

See [mathematical derivation and #44/#46 boundary](../../../docs/psc-native-g1-correspondence-2026-12-12.md).

- `PaperLibG1WordBinding.lean` reuses exactly the six native incidence, word and length declarations of #711 without importing its unrelated spectral endpoint.
- `PaperLibG1SmallCycle.lean` extracts the small-cycle construction from the Apache-2.0-licensed pinned PaperLib source, retaining actual history and phase hypotheses.
- `NativeG1Geometry.lean` binds actual common integral edges to existing strict occurrence paths and proves finite native ordered carriers under the exact common-descendant premise.
- `PaperLibG1Native.lean` binds the actual substitution, incidence, position, prefix and letter definitions and discharges that premise from the extracted upstream theorem; all ternary native incidence hypotheses are explicit.

The source and receipt gate checks the exact #711 and upstream proof parcels and requires 37 named standard-only recursive axiom receipts (6 word bindings, 5 small-cycle endpoints, 9 native geometry endpoints, 17 cross-source endpoints). These are expected cross-toolchain receipts, not a report of completed full compilation. The native-only geometry adapter has independently compiled against all 31 freshly rebuilt native modules under the pinned Lean 4.34.0-rc2 setup, emitting all nine standard-only receipts. See the local receipt and log. The external 4.36.0 replay was resource-killed locally; the cross-source endpoints are pending exact-head hosted verification.

Replay the actual source closure with the dedicated workflow and exact pinned Lean/Mathlib environment. Existence, independent finite controls, hosted acceptance, canonical native proof-bank registration and human review remain distinct. No prefix-specific megatheorem or project-specific axiom is used.

## Post-merge verification repair

External merge [#717](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/717) placed the candidate on main at `65dad75a16c671f50be65e17d4c394611da0d524` before the exact-head all-source replay and other checks passed. The [first hosted failure](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/49040796906/job/150846458438) rebuilt 7,643 pinned PaperLib jobs and fifteen actual native predecessors, then failed at the existing Cyclicity proof's finite-vector simplification under Lean 4.36.0. The compatibility correction is already in the merged canonical source. Two deterministic source inspection findings remain: the replay pinned that modified source to the old pre-correction tree, and the extracted comparison proof body retained upstream `hℓ` while the copied header bound `hl`. Refresh the native predecessor base to the exact merged source (preserving the historical baseline in the provenance), restore the original comparison binder without changing its proof body, and add refusal controls for both stale pin and mismatched binder. The exact-head [old merged candidate run](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/49043748832) was still queued when inspected; no successful cross-source theorem receipt is asserted. A fresh full run of the repaired head is required, including all 37 named standard-only receipts, with no change to theorem statements or native proof-bank registration.

The repaired source-binding gate then ran at exact #722 head `7fcd2c381781611ba32227fcd83d64db1c2a892d`. [Run 49049594494](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/49049594494/job/150875194252) built the pinned PaperLib source closure, verified the refreshed source/binder controls, and freshly compiled fifteen native predecessors before `PscVerif.Cyclicity.wedge2_transpose_mul_mul` again exposed a real Lean 4.36 reduction difference: nine closed `Fin 3` vector lookups remained in polynomial goals, so `ring` could not close them. Preserve the [exact failed module log](lean436-cyclicity-failure-49049594494.log.gz) and [static repair controls](lean436-cyclicity-repair-static-controls.json). The scoped successor keeps the same lookup table and theorem, expressing `pairFst` and `pairSnd` as closed equality conditionals so `fin_cases; simp` eliminates indices before `ring`. The replay now pins that repaired head blob and explicitly rejects both earlier Cyclicity blobs. This is a compatibility candidate only: rerun the actual 4.36 closure and produce all 37 receipts before acceptance.

### Combined source and inventory repair

The first #727 conditional-table candidate itself failed strict compilation of the complete actual Cyclicity module on native Lean 4.34.0-rc2: the two later polynomial identities `trace_wedge2_wedge2` and `det_wedge2` retained closed nested conditionals, and the now-unused vector simplification arguments failed the linter. See [the exact native failure log](lean434-conditional-table-failure-727.log.gz). Preserve the original public vector definitions and prove six private closed table entry equalities by kernel-checked `decide`; explicitly rewrite those entries in all four affected polynomial identities. The whole native module now compiles with `-DautoImplicit=false -DwarningAsError=true`, and the [native control](CyclicityCompatibility.lean) confirms the original public table definitions by `rfl` and emits [four standard-only recursive receipts](lean434-cyclicity-lookup-axioms.log). This is a native-only module replay, not the 4.36 cross-source proof.

Combine the #724 canonical generated-inventory regeneration and affected replay triggers with this actual source repair. Because the six private lemma entries and source digest change the inventory, the prior #724 generated bytes must be freshly regenerated rather than cherry-picked blindly. The G1 replay binds the exact new source and rejects all three earlier Cyclicity source blobs. A separate fresh native geometry job checks the same-head nine geometry declarations and four Cyclicity identities; the original cross-source gate still demands all 37 named receipts. No theorem hypotheses or proof-bank statuses changed. Keep #44 open until all applicable same-head hosted checks and actual receipts pass.

### Whole-table rewrite repair after exact-main replay

[Exact-main run 49096136013](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/49096136013) retained the successful native 4.34 geometry job, rebuilt the pinned PaperLib 4.36 source closure, and then failed the cross-source job in `wedge2_transpose_mul_mul`. The six private point equalities did not rewrite the table applications produced after matrix expansion in Lean 4.36; the exact failed module output is retained as [lean436-private-entry-failure-49096136013.log.gz](lean436-private-entry-failure-49096136013.log.gz). This is a real failed receipt, not a transient runner failure and not evidence for G1 acceptance.

The successor keeps the public vector-table definitions definitionally unchanged, but proves two private whole-function equalities to closed conditional tables. Each polynomial identity rewrites the complete lookup function before `ring`; the later trace and determinant proofs explicitly reduce the resulting finite equalities and conditionals. The complete native Cyclicity module passes strict Lean 4.34.0-rc2 compilation. The source replay is rebased to the actual accepted main tree after #729 and rejects the failed private-entry blob as well as all earlier attempts. Canonical proof-bank outputs are regenerated. The PaperLib 4.36 source-bound replay and its 37 named standard-only receipts still have to pass at the exact PR head; no claim, #44, #46 or P0.2 status changes before that acceptance.

### Explicit closed-conditional reduction after exact-head run 49121112306

[Exact-head run 49121112306](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/49121112306/job/151102402871) rebuilt the actual pinned PaperLib 4.36 source closure and all unchanged native predecessors. Its independent native-geometry job passed, but the cross-source job failed while freshly compiling `PscVerif.Cyclicity`: the whole-function rewrites fired, yet Lean 4.36 retained closed `Fin 3` equality conditionals after matrix expansion in `wedge2_transpose_mul_mul`. The exact failed module log is retained as [lean436-whole-table-reduction-failure-49121112306.log.gz](lean436-whole-table-reduction-failure-49121112306.log.gz). No cross-source G1 endpoint or 37-receipt audit was reached.

The scoped correction adds the same explicit `Fin.reduceEq` and `reduceIte` reductions already required by the later trace and determinant identities to the pairing identity before `ring`. Public definitions and theorem statements remain unchanged. The complete Cyclicity module still compiles strictly under native Lean 4.34.0-rc2. Regenerate the proof bank, refresh every exact source pin and dependent source-closure plan, and rerun the actual PaperLib 4.36 gate; the native success remains a preflight only.

### Numeral normalization after exact-head run 49159017461

[Exact-head run 49159017461](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/49159017461/job/151223238365) again rebuilt all 7,643 pinned PaperLib jobs and passed the independent native-geometry job.  Its cross-source job also verified the compatibility source pin and controls and freshly compiled fifteen native predecessors, but the explicit `simp` arguments still left the same closed numeral equalities (`0 = 2`, `1 = 2`, `2 = 0`) inside `if` expressions in `wedge2_transpose_mul_mul`.  The retained [exact module log](lean436-second-conditional-reduction-failure-49159017461.log.gz) records the nine resulting non-polynomial goals.  The intermediate-correspondence replay failed at the identical source point; no downstream endpoint receipt was reached.

The successor changes only this proof tactic from simplification to `norm_num` on the already closed `Fin 3` cases before `ring`.  The public lookup definitions, theorem statement, and every mathematical hypothesis remain unchanged.  The repair is reconciled with current main after #718 and all source pins, proof-bank output and dependent source plans must be regenerated.  Native compilation remains only a preflight: acceptance still requires the actual Lean 4.36 source-bound replay with all 37 named standard-only receipts on one reviewed exact head.

### Current-main reconciliation after #731

Main advanced to `8166b10e3991ffb10d02771dc6ae1518e61af01f`
through the separately accepted higher-Laurent-moment work in #731.  Preserve
that complete source, proof-bank and evidence history.  Rebind every unchanged
native predecessor to this exact main; the only native source exception remains
the named Cyclicity compatibility repair above.  The intermediate replay's G1
helper pin is refreshed to the actual reconciled candidate blob
`802b54ad96a534b87243c7d86da2a274c73574e8`, correcting exact-head failure
49171308031; none of its 23 theorem endpoints changes.  The append-only ledger
keeps both #731's entries and all historical failed G1 receipts.  Fresh review,
route preflight, the actual Lean 4.36 37-receipt replay and every applicable
exact-head job remain mandatory before acceptance or issue-status changes.

### Post-merge verification after #730 and #719

#730 was externally merged as `976033c8` from head `62f8e3bb` while its
applicable exact-head jobs were still queued. Main then advanced through #719
to `fd23f3c080c213cc4358dc2c8ba23f2926cde177`. Bind every reached native
predecessor to this exact accepted tree, including the accepted Cyclicity blob
`03dba144aa6e62780636daa4ad8780b99bbc7840`; retain the pre-repair
`8166b10e` tree separately as the private-entry failure control. The adjacent
higher-moment replay also retained a malformed full intermediate-helper hash
despite matching its prefix, so it could not reach its source build. Correct
that exact pin rather than waiving the dependent gate. No queued or cancelled
pre-merge workflow is relabelled as acceptance: fresh same-head review, route
evidence, the PaperLib 4.36 37-receipt replay, and all applicable dependent
checks remain mandatory.

### Second-pass normalization after exact-head run 49183206187

[Exact-head run 49183206187](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/49183206187)
rebuilt the pinned PaperLib 4.36 source closure and passed the independent
native-geometry job, but the cross-source job failed while freshly compiling
`PscVerif.Cyclicity`. The first `norm_num` pass expanded the finite matrix
expression and only then created nine closed conditional lookups, so `ring`
still received non-polynomial goals. The intermediate and higher-moment
source replays failed at the identical freshly compiled source boundary; none
of those downstream endpoint receipts was reached. The failed head, job and
artifact digests are retained in
[`lean436-second-pass-normalization-static-controls.json`](lean436-second-pass-normalization-static-controls.json).

The successor leaves every public definition, theorem statement and
hypothesis unchanged. It adds a second numeral-normalization pass after matrix
expansion, before `ring`, and binds the G1, intermediate and higher-moment
replays to that exact source/helper chain. The accepted main tree remains a
separate predecessor pin; the failed one-pass blob is an explicit negative
control. This is still only a compatibility candidate. Acceptance requires a
fresh same-head PaperLib 4.36 replay producing exactly 37 named standard-only
receipts, together with all applicable source, route and dependent checks.

### Post-expansion simplifier after exact-head run 49251608045

[Exact-head run 49251608045](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/49251608045)
confirmed that a second `norm_num` pass still leaves the nine closed `Fin 3`
conditionals in Lean 4.36. The independent native-geometry job passed again;
the cross-source job failed at the same freshly compiled Cyclicity theorem
before any G1 endpoint receipt was produced. The run, job, artifact digest and
failed two-pass blob are retained in the static controls rather than replaced.

The next scoped candidate revisits the expanded goals with `simp`, whose
purpose here is conditional reduction, and only then invokes `ring`. This is a
one-token tactic-family change with no mathematical interface change. The G1,
intermediate and higher-moment helper chain is repinned to those exact bytes.
It remains unaccepted until the full PaperLib 4.36 replay reaches and audits all
37 named standard-only endpoints on one reviewed exact head.

### Guarded simplification after native run 49261718634

The first applicable exact-head native build exposed a distinct toolchain
boundary before the PaperLib job ran. Under Lean 4.34 with strict tactic
checking, the unguarded post-expansion `simp` is an error on cases where the
first normalization already left nothing for it to simplify (`simp made no
progress`). Preserve [run 49261718634](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/49261718634),
job 151557114060 and its artifact digest as a failed native receipt.

The scoped successor uses `try simp`: Lean 4.36 can simplify the residual
closed conditionals, while Lean 4.34 accepts the already-normalized cases.
`ring` remains the final polynomial proof. No public declaration or hypothesis
changes. Both the strict native source build and the complete PaperLib 4.36
37-receipt replay remain mandatory on the same reviewed exact head.


### Parenthesized guard after exact-head run 49273225391

Exact-head native and PaperLib jobs at `2603b773…` exposed that the
unparenthesized `try simp <;> ring` guards the compound tactic under Lean's
sequencing precedence. If the compound tactic fails, `try` can fall back
without applying `ring`, leaving the nine expanded polynomial identities.
Preserve native runs 49273225385, 49273225551 and 49273225500 and PaperLib
intermediate run 49273225391, with their jobs and artifact digests in the
static-control record, as unsuccessful receipts.

The scoped successor is `(try simp) <;> ring`: only the version-sensitive
simplification is optional; the polynomial proof runs unconditionally on every
resulting goal. Public declarations, hypotheses, endpoint inventories and
permitted axioms are unchanged. Acceptance still requires the complete
same-head native and PaperLib 4.36 source replays, including all 37 named
standard-only G1 receipts.


### Ring-first fallback after exact-head run 49282788727

PaperLib 4.36 exact-head run 49282788727 reached the corrected sequencing
boundary but showed that the optional simplifier still retained nine closed
finite-index conditionals. The now-unconditionally executed `ring` correctly
refused those non-polynomial terms. Preserve job 151629653467, artifact
16753091462 and digest
`dc120c8ede2d91fa1b76ac215d0d6c5dde0ce5d41d4c524c733bab0b5503a6a9`
as a failed cross-source receipt.

The successor handles the two observed normal forms explicitly for each finite
case: first try `ring`, which closes the Lean 4.34 polynomial form; if it
fails, run `simp` followed by `ring`, which targets the Lean 4.36 residual
conditional form. The branch choice changes no declaration, hypothesis or
mathematical endpoint. The complete same-head PaperLib 4.36 37-receipt replay
remains the acceptance boundary.

### Goal-closing dual-normal-form successor

Exact head `efffdbc019b20400b5367384de2abbac8f2ecfa4` preserved the two
observed normal forms, but PaperLib 4.36 runs 49294036653 / job
151668591767 and 49294036762 / job 151668592545 showed that `first` did
not enforce closure after the initial `ring` diagnostic: all nine finite cases
still contained closed `Fin 3` conditionals. Artifacts 16755973979 and
16754661670 retain those logs with zip SHA-256 digests recorded in the static
controls. The successor uses `solve`: native `ring` is accepted only if it
closes the case; otherwise an explicit `Fin.reduceEq` / `reduceIte`
simplification precedes the same ring proof. Public declarations, hypotheses
and the 37-receipt standard-only acceptance boundary are unchanged.

### Explicit exterior-square matrix successor

Exact head `7edc651a8c84d2f2032477c9d0b40f2091fcac3f` again passed the
independent native geometry replay, but PaperLib 4.36 run 49306050285 / job
151710672580 rejected the `solve` fallback: earlier tactic unfolding left the
conditional target ill-typed at implicit transparency, so the fallback
simplifier could not make progress. Artifact 16768880281, zip SHA-256
`190fb8cb3d255fa4ebbea3457331915ddc5d19e1d701fb3ea6bf9d372b0c12ad`,
retains the exact failure. The intermediate run 49306049581 independently
refused its stale G1-helper pin before compilation.

The successor removes that tactic-state dependency. Six kernel-checked closed
lookup lemmas first materialize `wedge2 M` as its literal nine-minor matrix;
the determinant identity is then proved from that matrix, so expanded sums
contain neither vector projections nor closed conditionals. Public definitions,
theorem statements, hypotheses and the 37 named standard-only receipt contract
remain unchanged.

### Downstream history-binder repair after run 49317875942

Exact head `3404b95b17bebd94f176767beae1b41162896839` finally rebuilt
`PscVerif.Cyclicity` successfully in PaperLib's Lean 4.36 source closure, so
the explicit nine-minor matrix repair is no longer merely a native preflight.
Compilation then reached `PaperLibG1SmallCycle.lean` and exposed a distinct
candidate elaboration defect: the namespace-level `d : NativeTorusLift ...`
was used only in the proof body, so Lean did not include it as a theorem
parameter. Consequently `d.historyFactor` was unavailable and the later
field-notation call had no receiver. Run 49317875942, job 151752742664,
artifact 16772278774 and SHA-256
`1a084f78cc61f81ea15d1e526141081c04c44c1df8fb95d55e27341661880d02`
remain the unsuccessful cross-source receipt.

The successor makes `d` and its two measurable-space instances explicit
theorem parameters. It changes no hypothesis or conclusion and leaves the
pinned upstream history proof parcel byte-for-byte intact. The accompanying
native geometry job passed at the failed head, but it is still not a substitute
for a fresh full 37-receipt PaperLib 4.36 replay on the repaired exact head.

### Final native-adapter cast repair after run 49332009943

Exact head `0d3f8416e4d5746cd196c4413a7b25017a952dfe` rebuilt the pinned
PaperLib 4.36 source closure, all native predecessors, the six word bindings,
the five small-cycle endpoints and the nine native geometry endpoints. This
confirms both the explicit exterior-square repair and the explicit
`NativeTorusLift` receiver at the actual cross-source boundary. Compilation
then reached the final `PaperLibG1Native.lean` adapter and exposed two
function-coercion mismatches between `Nat.cast` and `Nat.castRingHom ℚ` in the
irreducible-characteristic-polynomial handoff. Run 49332009943, job
151803476900, artifact 16778172006 and SHA-256
`8fe3a3abfe07701764ceda291fb80ba49d9f9b5f386422336e331794e5c77a38`
remain the unsuccessful receipt; the independent native geometry job passed
with artifact 16779080223 and SHA-256
`e6d7611fa78f8db09186e82628e039106c152139a868d3d1d8a617714b9ef92a`.

The successor states the definitional equality between those two coercions
once and uses it in the two exact handoffs. No polynomial, root, Pisot,
primitive, length, occurrence or finiteness hypothesis changes. A fresh
same-head replay must still compile the final adapter and audit all 37 named
standard-only receipts before acceptance.
