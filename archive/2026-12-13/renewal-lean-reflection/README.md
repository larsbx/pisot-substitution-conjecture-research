# Native reflection of ordered renewal state/row/rank transcripts (#46)

## Scope

This candidate independently checks the **state, complete literal ordered row, seed, discovery predecessor and coincidence rank projection** of the `psc-renewal-certificate-v1` stream proposed in [#718](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/718). It does not replace the canonical Mojo producer or its full independent strict Python consumer. The latter still checks duplicate JSON keys, normalized IDs/orientations, all prefix-defect and marked cut coordinates, spans, exact affine arithmetic, budget semantics and full metadata. The Lean decoder deliberately does not certify these omitted fields. Use both verifiers for a full transcript, not the Lean projection acknowledgment alone.

## Work shown

### Assumptions and hypotheses

Pinned main `65dad75a16c671f50be65e17d4c394611da0d524` contains merged #717, whose complete hosted cross-source acceptance is separately pending at inspection. No result here uses #717, a spectral axiom, any Pisot or unimodularity hypothesis, or an assumed legal seed. The native terminal-child graph uses `Psc.Descendants.ChildNC` and `bpaStatesNC`. The proposed schema and independent oracle are pinned at #718 head `dfc13b113f60560320f0aa0245b216c072be72e2`, oracle blob `cc977f7aa3da6c9f32e28dc10b1a9841dc4f15b8`; fixture metadata identifies that exact source and literal substitution. Producer execution is not asserted by a fixture made by the independent oracle.

### Derivation / reduction

`RenewalReflection.lean` implements a computable finite checker. Each row must equal the native zero-return `red` list in literal order (including every repeated occurrence); coincident states have empty rows. All six ordered seeds occur; every actual child is present; each stored state's discovery parent/ordinal points to a real prior state with depth exactly one less and the same source seed. Forward induction establishes containment of the true carrier; well-founded discovery induction proves the reverse containment. The checker verifies local distance inequalities on all edges and an actual decreasing successor for each positive hit. `PathN` counts real `ChildNC` steps. `hit_path`, `hit_le_path`, `discovery_path`, and `depth_le_path` establish existence and minimality of stored ranks (discovery measured from the six seeds); `nonproductive_of_none` excludes all finite coincidence paths. Finite support and finite hits imply the repository's actual `TerminatesWithCoincidence` for every swap seed. `bounded_selected_hit` gives the uniform selected-path bound for this finite literal carrier, not across substitutions. `DecodeRenewal.lean` reads the source-bound JSONL projection, resolves original record IDs to actual words, checks ordinals and the relevant summary fields, and returns `AcceptedProjection` with a proof of the boolean check. Its `exact` and `finite` theorems certify the native carrier. Input size and runtime are not bounded here; the existing producer and full oracle enforce resource budgets.

### Evidence and replay

Locally compiled in pinned Lean 4.34.0-rc2, using cached native dependencies with all ten recursively reached source files byte-identical to pinned main (see `native-source-pins.json`). Fresh candidate elaboration was warning-fatal. All 18 named recursive axiom receipts are standard-only; no `sorryAx`. Independent pinned oracle generated and exactly replayed three positive inputs. Lean accepted the 136-state nonunit `1/0112/001` (all productive), 11-state Tribonacci `01/02/0` (all productive), and 6-state `0/1/2` identity (all nonproductive). It refused 14 adversarial payloads. See `check_receipts.py`, `make_controls.py`, `ReplayControls.lean` and the dedicated CI. Hosted fresh source rebuild is required before acceptance; local compilation reused matched cached objects, not a claimed fresh build of every dependency.

### Negative controls

Missing/duplicate state and edge records, wrong source/seed/letter/child/ordinal/discovery rank/hit, absent or extra summary records, false productivity of identity, omitted and duplicated literal occurrences with adjusted ordinals and summary edge count. The last two specifically exercise native row equality rather than merely malformed framing. The existing full oracle additionally refuses fields outside this projection. No claim of validating the 48,020-letter witness via this decoder; its current direct list checker is quadratic or worse on large supports.

### Non-claims / remaining gaps

This is the formal finite **projection** reflection, not complete serialized root/row/mass, cut-address, coefficient, normalization or discrepancy-certificate acceptance. It does not produce witnesses autonomously for arbitrary substitutions, does not establish universal finiteness, does not infer primitive/Pisot data, does not register a proof-bank endpoint, and does not close #44 or #46. Full schema decoder/Lean proof, scalable indexed reflection and actual Mojo-emitted stream integration after #718 acceptance, exact field/mass and marked occurrence correspondence, long-witness Lean replay and independent human validation remain. P0.2 hull/measure correspondence is separate.
