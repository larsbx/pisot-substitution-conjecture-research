#!/usr/bin/env bash
# Replay the new actual geometry proof bodies at the pinned source boundary.
# Usage: ./replay.sh PINNED_PSCVERIF_PROJECT NEW_OUTPUT [ARCHIVE_OLEAN_DIR]
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
project=$(cd "${1:?pinned PscVerif project}" && pwd -P)
out=${2:?new output directory}
test ! -e "$out"
mkdir -p "$out"
out=$(cd "$out" && pwd -P)
archive=${3:-}
if [ -n "$archive" ]; then archive=$(cd "$archive" && pwd -P); fi
(cd "$src" && sha256sum --check --strict source.sha256)
(cd "$project" && sha256sum --check --strict "$src/psc-source.sha256")
cd "$project"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 4edb0dbaa3b3cf729d86d1e2f035474d5ae2ac09
lake env lean --version | tee "$out/lean.version"
grep -q '6a10ac8c22beadecabdbb0919c2b50214762f91d' "$out/lean.version"
# Build actual repository prerequisites using the pinned manifest.
lake --no-cache build PscVerif.PeriodicPartnerHull PscVerif.StrictSystemCore PscVerif.PeriodicPartnerRealization PscVerif.PeriodicPartnerEvenTails >"$out/prerequisites.log" 2>&1
# Keep the new modules in a fresh path, not in repository source.
export LEAN_PATH="$out:${archive:+$archive:}$(lake env python3 -c 'import os; print(os.environ["LEAN_PATH"])')"
lean_bin=$(lake env which lean)
cd "$out"
for m in C4TrackExpansion C4TrackPairRecovery C4StrictTrackRealization C4PeriodicTrackFibre C4StrictPeriodicFork C4PoweredTrackFibre C4PoweredStrictTrack C4TrackControls; do
  cp "$src/$m.lean" .
  "$lean_bin" -j1 -o "$m.olean" "$m.lean" >"$m.log" 2>&1
done
cp "$src/AuditC4PeriodicTrackGeometry.lean" .
"$lean_bin" -j1 AuditC4PeriodicTrackGeometry.lean >geometry-axioms.log 2>&1
python3 "$src/check_axioms.py" "$src/AuditC4PeriodicTrackGeometry.lean" geometry-axioms.log
if [ -n "$archive" ]; then
  cp "$src/C4StrictTrackCounting.lean" "$src/AuditC4StrictTrackCounting.lean" .
  "$lean_bin" -j1 -o C4StrictTrackCounting.olean C4StrictTrackCounting.lean >C4StrictTrackCounting.log 2>&1
  "$lean_bin" -j1 AuditC4StrictTrackCounting.lean >counting-axioms.log 2>&1
  python3 "$src/check_axioms.py" "$src/AuditC4StrictTrackCounting.lean" counting-axioms.log
else
  echo "Counting composition not replayed: supply an audited archive olean directory."
fi
