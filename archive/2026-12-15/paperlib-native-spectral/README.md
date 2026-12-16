# Native spectral correspondence — #44

Status: conditional, uncompiled candidate. No claim-bank promotion. Baseline PSC 524c41fa4ced0cb2951faa54dccf8d5a879ffd26; PaperLib c563da3cfb34c6d5f92a43ef54308b0029b3ff4e. The accepted #733 G1 receipts do not certify this code.

## Work shown
### Assumptions and hypotheses
A homeomorphism H between the actual PaperLib and native carriers must intertwine their actions at every signed time and both carriers must have the corresponding Borel structures. In the hull endpoint the native geometry must be instantiated from the identical substitution and positive Perron lengths; the candidate does not prove that bridge. No determinant restriction, unit roof or time change.

### Derivation / reduction
Use map_back/map_forward and inverse_semiconj to show the inverse pushforward preserves invariance and transfers uniqueness. Reuse PaperLib FinalSpectralTransport.pull_intertwines and dense_eigenfunctions_pullback; generalize the representative-level inverse argument in C4FamilyMeasuredSpectrum to obtain a surjective complex linear isometry. The phase convention is exp(i omega t), and the symbolic character is unit modulus. For the family comparison with exp(2 pi i t xi), explicitly use omega = 2 pi xi.

### Evidence and replay
Local exact controls: 7 measure roundtrips, 161 invariance checks, 39,123 L2 norm/inverse and 39,123 Koopman checks (repeated across signed times), 810 phase/orientation and 5 negative controls. Run python3 check_controls.py. The new dedicated workflow builds PaperLib source at the pinned revision in Lean 4.36 and recursively rebuilds actual native predecessors from tracked source, reusing the G1 receipt auditor with 17 fixed declaration names. It has not yet run successfully; no Lean kernel receipt is claimed. No native 4.34 artifacts are imported.

### Negative controls
Zero-weight atoms and unequal invariant distributions; reversed time, nonconjugate relabeling, a noninvariant distribution, noninjective factor, and a nonuniquely ergodic finite example. These are finite algebraic calibration, not legal substitution rows or a Perron-roof proof.

### Non-claims / remaining gaps
The actual P0.2 shift and physical flow conjugacies are not part of this PR and must be independently elaborated before unconditional assembly. The existing unit-suspension homeomorphism is insufficient. Reconcile Borel instances, integrate stationary_psc_incidence, compare existing family measures by uniqueness, and audit downstream consumers. Full repository route consultation, generated inventory checks and targeted literature stop/go remain required before merge. This draft does not claim completed governance or independent acceptance. Keep #44 and #46 open; #733 is unaffected.
