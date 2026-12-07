#!/usr/bin/env bash
# Fresh exact-source replay and endpoint audit for the actual stack graph.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
project=$(cd "${1:?pinned PscVerif dependency workspace}" && pwd -P)
mkdir -p "${2:?fresh output directory}"
out=$(cd "$2" && pwd -P)
src="$root/archive/2026-12-07/c4-stack-bonding"
mkdir "$out/new"
git -C "$root" rev-parse HEAD HEAD^{tree} > "$out/revision.txt"
git -C "$root" status --porcelain > "$out/source-status.txt"
sha256sum "$src/C4StackBondingClosure.lean" "$src/AuditC4StackBonding.lean" "$src/replay.sh" > "$out/source.sha256"

# Both prerequisites use the existing pinned archive replay and fail-closed
# endpoint receipts. No manually generated or unverified olean is accepted.
bash "$root/archive/2026-12-06/c4-twin-transport/replay.sh" "$project" "$out/c4"
bash "$root/archive/2026-12-05/h4-edge-sums/replay.sh" "$project" "$out/h4"
grep -Fqx 'VERIFIED_ENDPOINT_RECEIPTS 395' "$out/c4/receipt-count.txt"
grep -Fqx 'VERIFIED_ENDPOINT_RECEIPTS 63' "$out/h4/receipt-count.txt"
grep -Fqx 'VERIFIED_ENDPOINT_RECEIPTS 116' "$out/h4/base/receipt-count.txt"

# The two replays share some topology declarations; ensure the relevant
# sources agree before choosing one copy on LEAN_PATH.
for m in H4StationaryTopology H4CechDegreeOne H4CollarHull H4GraphRealization   BargeDiamondInverseLimit BargeDiamondCollarSeparation; do
  cmp "$out/c4/new/$m.lean" "$out/h4/base/candidate/$m.lean"
done

# Compile the exact proof text followed by the audit statements in one
# fresh translation unit. This saves a second large Mathlib import and
# still kernel-checks all declarations from the original bytes.
{
  cat "$src/C4StackBondingClosure.lean"
  printf '\n'
  tail -n +2 "$src/AuditC4StackBonding.lean"
} > "$out/new/C4StackBondingClosure.lean"
cmp -n "$(wc -c < "$src/C4StackBondingClosure.lean")"   "$out/new/C4StackBondingClosure.lean" "$src/C4StackBondingClosure.lean"
cd "$project"
lake --no-cache env lean --version > "$out/lean-version.txt"
lake --no-cache env bash -c '
  set -euo pipefail
  out=$1
  export LEAN_PATH="$out/c4/new:$out/h4/new:$out/h4/base/candidate:$LEAN_PATH"
  cd "$out/new"
  lean -o C4StackBondingClosure.olean C4StackBondingClosure.lean 2>&1 | tee "$out/lean.log"
' _ "$out"
python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py"   "$src/AuditC4StackBonding.lean" "$out/lean.log" | tee "$out/receipt-count.txt"
COUNT=$(grep -c '^#print axioms ' "$src/AuditC4StackBonding.lean")
grep -Fqx "VERIFIED_ENDPOINT_RECEIPTS $COUNT" "$out/receipt-count.txt"
sha256sum --check --strict "$out/source.sha256"
