#!/usr/bin/env bash
# Replay the historically archived dependencies, selecting the explicitly repaired
# December 8 phase endpoint; do not mutate historical archive inputs.
# Both the analytical proof and the exact previously verified stack-chain
# prerequisites must replay before the actual substitution-hull binding.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd -P)
project=$(cd "${1:?pinned PscVerif dependency workspace}" && pwd -P)
mkdir -p "${2:?fresh output directory}"
out=$(cd "$2" && pwd -P)
src="$root/archive/2026-12-07/c4-eigenphase-detection"
actual_src="$root/archive/2026-12-08/c4-rank-two-assembly/repaired/C4ActualPhaseDetection.lean"
# Pin the reviewed repair independently of the historic source.
test "$(sha256sum "$actual_src" | cut -d' ' -f1)" = 5ff716b82b39668d28fe762a1654115cb380414f727ea6a3937b16aebc8de733
mkdir "$out/new"
bash "$src/replay-literal-hull.sh" "$project" "$out/literal"
grep -Fqx 'VERIFIED_ENDPOINT_RECEIPTS 2' "$out/literal/receipt-count.txt"
bash "$root/archive/2026-12-07/c4-stack-bonding/replay.sh" "$project" "$out/stack"
grep -Fqx 'VERIFIED_ENDPOINT_RECEIPTS 47' "$out/stack/receipt-count.txt"
COUNT=$(grep -c '^#print axioms' "$src/AuditC4PhaseDetection.lean")
grep -Fqx "VERIFIED_ENDPOINT_RECEIPTS $COUNT" "$out/literal/generic/receipt-count.txt"
sha256sum "$actual_src" "$src/C4ActualPhaseDetection.lean" "$src/AuditC4ActualPhaseDetection.lean" "$src/replay.sh" "$root/tools/check_c4_eigenphase_stack.sh" > "$out/source.sha256"
{ cat "$actual_src"; printf '\n'; tail -n +2 "$src/AuditC4ActualPhaseDetection.lean"; } > "$out/new/C4ActualPhaseDetection.lean"
cmp -n "$(wc -c < "$actual_src")" "$actual_src" "$out/new/C4ActualPhaseDetection.lean"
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
