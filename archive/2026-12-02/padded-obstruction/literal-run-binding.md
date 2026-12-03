# Literal run compression and signed evaluation binding

Source baseline: `ad663c8ba6fecc7cf3cdb0a15bbb4ac27686f313` (merged #684).
Archived continuation of #683 and the previous signed-run detector bundle.
No governed proof promotion or independent review.

## Work shown

### Assumptions and hypotheses

A decidable alphabet, actual finite signed letters `(a, positive : Bool)`, and
literal reducedness: each adjacent pair has unequal unsigned labels or equal
signed letters. This excludes adjacent inverse letters. Empty lists are allowed
for compression and unit evaluation, but excluded from the separation endpoint.
The matrices are rational, with cuts indexed by the number of compressed runs.

### Derivation / reduction

Store a run as `(signedLetter, extra : Nat)` with length `extra+1`. Compress
from right to left: on prepending a letter, merge with the head run only if
its signed letter agrees, else create a fresh run of length one. The expansion
identity `expand(push a rs) = a :: expand rs` gives `expand(compress w)=w` by
induction, even for unreduced inputs. The head letter of compression agrees
with the original head. If the original list is reduced, a newly created
run has a different unsigned label from its successor: if labels agreed,
reducedness would force the signed letters to agree and hence a merge. Thus
`Good (compress w)` and adjacent-distinct targets follow. Nonzero run exponents
are automatic from the length representation. The maximal homogeneous blocks
are also unique mathematically (each boundary occurs exactly at a change in
signed letter); uniqueness is tested exhaustively below, not claimed as a
separate Lean endpoint.

Given square-zero shift X, define the actual unit with value I+X and inverse
I-X, using both multiplication identities. Literal signed evaluation maps
positive letters to that unit and negatives to its inverse. The product of
mapped letters respects append and repetition. Consequently evaluating the
expanded run list gives precisely the ordered product of powers, and
`eval_compress` binds this to the original literal word. Applying the previous
signed-run identities gives each factor I+e X_a. The targets are exactly the
compressed unsigned labels; `matches_self` supplies the detector's match
premise, and the product of the nonzero weights separates the evaluation from
identity at the extreme corner. The `literal_detects` candidate composes these
facts without an externally supplied run decomposition. `letterUnit_val` and
`eval_unit_val` connect its matrix calculation to actual ring units.

This is literal reduced-list separation, not yet the theorem on arbitrary
Mathlib FreeGroup elements or a proof that the evaluation factors through its
quotient. The ordinary free-group normal-form theorem and the universal
property still need their source-bound formal binding. The finite coefficient
expansion and nonunit tensor refresh remain distinct obligations.

### Evidence and replay

Independent bounded Python calibration only; no new canonical executable
kernel. From this directory:

```sh
set -euo pipefail
python3 -m py_compile check_signed_runs.py check_literal_binding.py check_receipts.py
python3 check_signed_runs.py | diff -u signed-runs.expected.txt -
python3 check_literal_binding.py | diff -u literal-binding.expected.txt -
```

The new calibration enumerates all signed ternary words of lengths 0..5,
including unreduced words, and every contiguous nonempty-block partition
(the empty word has one empty partition). For accepted words the partition
that has constant signed letters in each block and adjacent distinct unsigned
labels must be unique; for rejected words no such partition is possible.
Matrix inverses are computed by a finite geometric series with nilpotence
checked, not by assuming linearity. Both multiplication orders are checked
for each of the three generators at each nonempty accepted word. All counts
are in the expected receipt. No random sampling, floats, or hidden caps.
The earlier detector regression is retained independently.

The first errors in the dedicated #681 and #683 Lean CI runs were pre-import
module documentation commands (`/-!` before `import`). This integration
changes only the first comment delimiter in each of the four affected archive
modules to `/-`. The earlier unpublished SignedRunDetectorDraft header is also
corrected. No theorem body, hypothesis, imported module or audit is changed
by this parsing repair. Later compilation errors may remain. #679's hosted
research checks completed successfully, including its Mojo kernel, Python
and Lean proof-bank jobs. #683's exact bounded calibration passed; its
foundation Lean job and #681's spectral Lean job failed before completion.

For a fresh candidate replay, use the corrected headers and the included Lean files in the padded-obstruction archive. Prepare
the fresh project with the repository's existing
`.github/workflows/c4-padded-obstruction-foundation.yml` (do not weaken its
pins or receipts). Copy CutBandDraft, UpperBandDraft, SignedRunDetectorDraft,
LiteralRunBindingDraft, AuditSignedRunDetector and AuditLiteralRunBinding into
that prepared project root. Within the pinned `lake --no-cache env` and
`LEAN_PATH="$PWD:$LEAN_PATH"` environment:

```sh
set -euo pipefail
for module in CutBandDraft UpperBandDraft SignedRunDetectorDraft LiteralRunBindingDraft; do
  lean -o "$module.olean" "$module.lean"
done
lean AuditSignedRunDetector.lean 2>&1 | tee signed-run-axioms.log
lean AuditLiteralRunBinding.lean 2>&1 | tee literal-binding-axioms.log
python3 /path/to/check_receipts.py AuditSignedRunDetector.lean signed-run-axioms.log
python3 /path/to/check_receipts.py AuditLiteralRunBinding.lean literal-binding-axioms.log
```

Also retain and run the existing 19-endpoint foundation audit and the separate
16-endpoint spectral audit. New endpoint audits demand exactly nine and twenty
receipts respectively; standard axioms only. Local Lean/Lake/Mojo are absent;
these Lean candidates and repairs have not been compiled in this session.
Only the Python controls have executed; the header repair is grounded in the
retrieved baseline headers, not a local full checkout. The dedicated foundation
workflow now also compiles both new modules, audits their 29 endpoints and
replays the two deterministic calibrations.

### Negative controls

Adjacent inverse pairs cannot have an admissible run decomposition; a mixed
sign within a same-label block also fails reducedness. The product of actual
inverse letters is identity and the empty word has no separating corner.
Changing letter order changes the evaluation. Earlier controls for adjacent
repeated target labels, zero exponent, insufficient truncation and wrong sign
remain intact. All five new groups and five prior groups pass locally.

### Non-claims / remaining gaps

No universal free-group quotient binding or minimal homogeneous coefficient
instantiation is certified in Lean. The latter must use aggregated ordered
coefficients (not Parikh counts), establish a nonzero coefficient by the
literal detector and remove higher-degree terms by the band cap; then connect
conjugacy and actual incidence refresh with the #681 tensor obstruction.
The #681/#683 fresh Lean receipts must pass. Geometry, actual literal padding,
periodicity and coincidence-rank hypotheses remain; H4, C4 and PSC status
unchanged. Python is secondary exploratory calibration under Mojo-first.
