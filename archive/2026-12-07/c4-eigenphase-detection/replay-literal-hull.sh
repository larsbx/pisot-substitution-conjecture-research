#!/usr/bin/env bash
# Replay the current main literal-hull adapter separately from the old stack.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
project=$(cd "${1:?pinned PscVerif workspace}" && pwd -P)
mkdir -p "${2:?fresh output directory}"
out=$(cd "$2" && pwd -P)
src="$root/archive/2026-12-07/c4-eigenphase-detection"
mkdir "$out/new"
bash "$src/replay-generic.sh" "$project" "$out/generic"
grep -Fqx 'VERIFIED_ENDPOINT_RECEIPTS 32' "$out/generic/receipt-count.txt"
sha256sum "$src"/{C4LiteralHullDetection,AuditC4LiteralHullDetection}.lean "$src/replay-literal-hull.sh" > "$out/source.sha256"
{ cat "$src/C4LiteralHullDetection.lean"; printf '\n'; tail -n +2 "$src/AuditC4LiteralHullDetection.lean"; } > "$out/new/C4LiteralHullDetection.lean"
cmp -n "$(wc -c < "$src/C4LiteralHullDetection.lean")" "$src/C4LiteralHullDetection.lean" "$out/new/C4LiteralHullDetection.lean"
cd "$project"
lake --no-cache build PscVerif.CoincidenceRankFoundations PscVerif.PeriodicPartnerHullPatches > "$out/prerequisites.log" 2>&1
lake --no-cache env bash -c '
  set -euo pipefail
  out=$1
  export LEAN_PATH="$out/generic/new:$LEAN_PATH"
  cd "$out/new"
  lean -o C4LiteralHullDetection.olean C4LiteralHullDetection.lean 2>&1 | tee "$out/literal.log"
' _ "$out"
python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py" "$src/AuditC4LiteralHullDetection.lean" "$out/literal.log" | tee "$out/receipt-count.txt"
grep -Fqx 'VERIFIED_ENDPOINT_RECEIPTS 2' "$out/receipt-count.txt"
sha256sum --check --strict "$out/source.sha256"
