#!/usr/bin/env bash
# Source-bound, empty-output replay. Delegates to the December 10 raw degree-three
# replay (which itself runs the #705 replay and rebuilds the canonical closure of
# PscVerif.StrictSystem from pinned source), then compiles the sign module and its
# audit against those fresh objects. No cached PSC olean is credited.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
src="$root/archive/2026-12-29/c4-degree-three-sign"
project=$(cd "${1:?pinned PscVerif project with upstream Mathlib objects}" && pwd -P)
mkdir -p "${2:?empty output directory}"
out=$(cd "$2" && pwd -P)
test -z "$(ls -A "$out")"
cd "$root"
git rev-parse HEAD HEAD^{tree} > "$out/revision.txt"
sha256sum --check --strict "$src/source.sha256" > "$out/source-check.log"
bash "$root/archive/2026-12-10/c4-raw-degree-three/replay.sh" "$project" "$out/r3"
grep -Fxq 'VERIFIED_ENDPOINT_RECEIPTS 25' "$out/r3/receipt-count.txt"
grep -Fxq 'INDEPENDENT_CONTROLS_OK' "$out/r3/independent-controls.log"
mkdir -p "$out/unit" "$out/logs"
cp "$src/"*.lean "$out/unit/"
for f in "$src/"*.lean; do cmp "$f" "$out/unit/${f##*/}"; done
cd "$project"
lake --no-cache env bash -c '
  set -euo pipefail
  out=$1
  r3=$out/r3
  export LEAN_PATH="$out/unit:$r3/unit:$r3/canon:$r3/u705/unit:$r3/u705/trace/modules:$LEAN_PATH"
  cd "$out/unit"
  lean -j1 -o C4DegreeThreeSign.olean C4DegreeThreeSign.lean > "$out/logs/C4DegreeThreeSign.log" 2>&1
  echo "C4DegreeThreeSign LEAN_EXIT 0" | tee -a "$out/lean-exits.txt"
  lean -j1 AuditC4DegreeThreeSign.lean > "$out/logs/AuditC4DegreeThreeSign.log" 2>&1
  echo "AuditC4DegreeThreeSign LEAN_EXIT 0" | tee -a "$out/lean-exits.txt"
' _ "$out"
if grep -E 'sorryAx|error:|error\(lean\.|uses .sorry.' "$out/logs/"*.log; then exit 1; fi
python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py" \
  "$src/AuditC4DegreeThreeSign.lean" "$out/logs/AuditC4DegreeThreeSign.log" | tee "$out/receipt-count.txt"
grep -Fxq "VERIFIED_ENDPOINT_RECEIPTS $(grep -c '^#print axioms ' "$src/AuditC4DegreeThreeSign.lean")" "$out/receipt-count.txt"
python3 "$src/check_controls.py" | tee "$out/independent-controls.log"
grep -Fxq 'INDEPENDENT_CONTROLS_OK' "$out/independent-controls.log"
cd "$root"
sha256sum --check --strict "$src/source.sha256" > "$out/final-source-check.log"
for f in "$src/"*.lean; do cmp "$f" "$out/unit/${f##*/}"; done
