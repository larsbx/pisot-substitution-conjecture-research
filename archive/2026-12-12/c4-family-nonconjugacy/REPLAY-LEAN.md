# Fresh source replay

The replay locality boundary is deliberately narrow: only the exact Lean
4.34.0-rc2 executable (commit 6a10ac8c22beadecabdbb0919c2b50214762f91d) and
external package objects at the Git revisions in the pinned manifest may be
reused. Every reached PSC module and older H4 source archive module is read
from the immutable Git object tree at

```
09f55e0b9b943e19afb06bca347f526de7676235
```

and compiled into a new output directory. Every proposed candidate module in
this archive is hashed, snapshotted, compiled, and checked against the original
source bytes after the run. Every candidate audit script, recognized as
`Audit*.lean` or `*Audit.lean`, is executed; each specified `#print axioms`
must produce exactly one named receipt depending only on Lean's standard
`propext`, `Classical.choice`, and `Quot.sound` axioms (or no axioms).

Layout: candidate Lean modules imported as `PscVerif.X` belong under
`PscVerif/X.lean`; flat H4 archive modules imported as `X` belong at the
archive root. Audit scripts should be in either location with the naming
convention above. Duplicate/shadowing module names and unknown project imports
are rejected. Older PSC and H4 dependency modules are **not** duplicated
inside this candidate directory.

With the pinned external Mathlib package cache already available:

```sh
python3 replay_lean.py \
  --repo /path/to/pisot-substitution-conjecture-research \
  --candidate /path/to/archive/2026-12-12/c4-family-nonconjugacy \
  --lean /path/to/lean-4.34.0-rc2/bin/lean \
  --packages /path/to/proof/PscVerif/.lake/packages \
  --out /tmp/psc-c4-nonconjugacy-fresh \
  --jobs 3
```

The output directory must not already exist or lie within the repository,
candidate, or package cache. The script performs no network fetches and no
Git writes. It checks each manifest package's Git revision and clean tracked
source; its external binary-cache boundary is explicit, rather than
represented as a from-source Mathlib rebuild. The Lean version/commit and all
package revisions are recorded. The script always replaces inherited
`LEAN_PATH` with the new source/object root and manifest package caches.

Outputs: `provenance.json` (base commit/tree, toolchain, package revisions,
dependency DAG, exact Git blob and SHA256 per reached source; SHA256 for each
candidate and audit), `lake-manifest.json`, `src/`, per-module and per-audit logs
under `logs/`, and `receipts.json` containing every resolved audited endpoint
and standard axiom set. A run is accepted only after its final PASS line;
`--plan-only` validates and materializes the DAG but does not establish
compiled proof acceptance.

If the repository advances, this replay still uses the pinned base object
tree as specified; a subsequent new-base review must separately determine
whether that pinned-source acceptance is sufficient, or whether a new pinned
replay is needed.
