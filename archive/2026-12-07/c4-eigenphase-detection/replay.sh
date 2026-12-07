#!/usr/bin/env bash
# Both the analytical proof and the exact previously verified stack-chain
# prerequisites must replay before the actual substitution-hull binding.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
project=$(cd "${1:?pinned PscVerif dependency workspace}" && pwd -P)
mkdir -p "${2:?fresh output directory}"
out=$(cd "$2" && pwd -P)
src="$root/archive/2026-12-07/c4-eigenphase-detection"
mkdir "$out/new"
bash "$src/replay-literal-hull.sh" "$project" "$out/literal"
grep -Fqx 'VERIFIED_ENDPOINT_RECEIPTS 2' "$out/literal/receipt-count.txt"
bash "$root/archive/2026-12-07/c4-stack-bonding/replay.sh" "$project" "$out/stack"
grep -Fqx 'VERIFIED_ENDPOINT_RECEIPTS 47' "$out/stack/receipt-count.txt"
COUNT=$(grep -c '^#print axioms' "$src/AuditC4PhaseDetection.lean")
grep -Fqx "VERIFIED_ENDPOINT_RECEIPTS $COUNT" "$out/literal/generic/receipt-count.txt"
sha256sum "$src/C4ActualPhaseDetection.lean" "$src/AuditC4ActualPhaseDetection.lean" "$src/replay.sh" > "$out/source.sha256"
{ cat "$src/C4ActualPhaseDetection.lean"; printf '\n'; tail -n +2 "$src/AuditC4ActualPhaseDetection.lean"; } > "$out/new/C4ActualPhaseDetection.lean"
cmp -n "$(wc -c < "$src/C4ActualPhaseDetection.lean")" "$src/C4ActualPhaseDetection.lean" "$out/new/C4ActualPhaseDetection.lean"
cd "$project"
lake --no-cache env bash -c '
  set -euo pipefail
  out=$1
  export LEAN_PATH="$out/literal/new:$out/literal/generic/new:$out/stack/new:$out/stack/c4/new:$out/stack/h4/new:$out/stack/h4/base/candidate:$LEAN_PATH"
  cd "$out/new"
  lean -o C4ActualPhaseDetection.olean C4ActualPhaseDetection.lean 2>&1 | tee "$out/actual.log"
' _ "$out"
python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py" "$src/AuditC4ActualPhaseDetection.lean" "$out/actual.log" | tee "$out/receipt-count.txt"
grep -Fqx 'VERIFIED_ENDPOINT_RECEIPTS 5' "$out/receipt-count.txt"
sha256sum --check --strict "$out/source.sha256"
