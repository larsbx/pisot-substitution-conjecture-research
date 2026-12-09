#!/usr/bin/env bash
# Source-bound, empty-output replay. All previous trace/count/word dependencies
# are rebuilt by their existing checked driver. No cached PSC olean is credited.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
src="$root/archive/2026-12-08/c4-unit-leading"
project=$(cd "${1:?pinned PscVerif project with upstream Mathlib objects}" && pwd -P)
mkdir -p "${2:?empty output directory}"
out=$(cd "$2" && pwd -P)
test -z "$(ls -A "$out")"
cd "$root"
git rev-parse HEAD HEAD^{tree} > "$out/revision.txt"
sha256sum --check --strict "$src/source.sha256" > "$out/source-check.log"
bash "$root/archive/2026-12-08/c4-trace-cofactor/replay-source-bound.sh" "$project" "$out/trace"
grep -Fxq 'VERIFIED_COMPLETE_CANONICAL_MODULES 32' "$out/trace/receipt-counts.txt"
for pair in 'PURE 95' 'STRICT 39' 'ACTUAL 4' 'DEPENDENCY 9' 'NEW 59'; do
  read -r label n <<<"$pair"
  grep -Fxq "VERIFIED_${label}_RECEIPTS $n" "$out/trace/receipt-counts.txt"
done
mkdir -p "$out/unit" "$out/logs"
python3 "$src/prepare-galois.py" "$root" "$out/galois/PscVerif/GaloisOrbit.lean"
sha256sum "$out/galois/PscVerif/GaloisOrbit.lean" > "$out/galois-slice.sha256"
cp "$root/archive/2026-12-08/c4-nonunit-exclusion/GaloisTensorDraft.lean" "$out/unit/"
cp "$src/"*.lean "$out/unit/"
cmp "$root/archive/2026-12-08/c4-nonunit-exclusion/GaloisTensorDraft.lean" "$out/unit/GaloisTensorDraft.lean"
for f in "$src/"*.lean; do cmp "$f" "$out/unit/${f##*/}"; done
cd "$project"
lake --no-cache env bash -c '
  set -euo pipefail
  out=$1
  export LEAN_PATH="$out/unit:$out/trace/compiled:$out/trace/modules:$LEAN_PATH"
  cd "$out/galois"
  lean -j1 -o "$out/trace/compiled/PscVerif/GaloisOrbit.olean" PscVerif/GaloisOrbit.lean > "$out/logs/GaloisOrbitSlice.log" 2>&1
  echo "slice PscVerif.GaloisOrbit LEAN_EXIT 0" | tee -a "$out/lean-exits.txt"
  cd "$out/unit"
  for m in GaloisTensorDraft C4RawLeadingDefect C4RawLiteralCarrier C4SwapOddCofactor C4UnitResonance C4UnitTensor C4UnitCoordinateSupport C4UnitPeriodicGate C4UnitLeadingControls; do
    lean -j1 -o "$m.olean" "$m.lean" > "$out/logs/$m.log" 2>&1
    echo "$m LEAN_EXIT 0" | tee -a "$out/lean-exits.txt"
  done
  lean -j1 AuditC4UnitLeading.lean > "$out/logs/AuditC4UnitLeading.log" 2>&1
  echo "AuditC4UnitLeading LEAN_EXIT 0" | tee -a "$out/lean-exits.txt"
' _ "$out"
if grep -E 'sorryAx|error:|error\(lean\.|uses .sorry.' "$out/logs/"*.log; then exit 1; fi
python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py" \
  "$src/AuditC4UnitLeading.lean" "$out/logs/AuditC4UnitLeading.log" | tee "$out/receipt-count.txt"
test "$(grep -c ' LEAN_EXIT 0$' "$out/lean-exits.txt")" = 11
grep -Fxq "VERIFIED_ENDPOINT_RECEIPTS $(grep -c '^#print axioms ' "$src/AuditC4UnitLeading.lean")" "$out/receipt-count.txt"
python3 "$src/check_controls.py" | tee "$out/independent-controls.log"
cd "$root"
sha256sum --check --strict "$src/source.sha256" > "$out/final-source-check.log"
sha256sum --check --strict "$out/galois-slice.sha256"
for f in "$src/"*.lean; do cmp "$f" "$out/unit/${f##*/}"; done
