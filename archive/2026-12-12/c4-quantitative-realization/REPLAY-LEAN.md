# Source-bound replay

The source replayer pins main at 5c0212065a09741529cd8c1d6b4d6f6e497bbf83
and reads reached canonical and prior archive imports directly from Git
blobs. The candidate's source and audit bytes are hashed. The compiler
is Lean 4.34.0-rc2 (commit 6a10ac8c22beadecabdbb0919c2b50214762f91d);
the external dependency revisions are the pinned native manifest.
Only external package artifacts may be reused by the fresh replay, never
the proof bank or native project objects.

From repository root:

    A=archive/2026-12-12/c4-quantitative-realization
    python3 "$A/replay_lean.py" --repo "$PWD" --candidate "$PWD/$A" --lean /path/to/lean --packages "$PWD/proof/PscVerif/.lake/packages" --out /tmp/c4-quantitative-fresh --jobs 2

The output directory must be new and outside the repository and external
dependency cache. The script verifies source identity, exact axiom receipt
names, and standard-only recursive dependencies, rejecting incomplete
or failed compilation. A plan-only output is source provenance, not
compilation. The workflow checks exact expected head and unchanged
reached base blobs, matches all actual endpoint receipts against the
local expected list, and retains full fresh logs as artifacts.
