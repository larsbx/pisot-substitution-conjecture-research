#!/usr/bin/env bash
# Exact source-body replay of the actual hull and finite graph/word argument.
# Requires the pinned official mathlib cache. Does not build the full
# actual stack topology or claim the raw-cut/whole-tile construction.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
src="$root/archive/2026-12-07/c4-literal-interval-closure"
project=$(cd "${1:?pinned PscVerif workspace}" && pwd -P)
mkdir -p "${2:?fresh output directory}"
out=$(cd "$2" && pwd -P)
mkdir "$out/replay"
# By default replay the previous 95 pure endpoints. An explicitly supplied
# previous gate output can be reused only after its source and receipt checks.
if test "$#" -ge 3; then base=$(cd "$3" && pwd -P)
else
  base="$out/base"
  bash "$root/archive/2026-12-07/c4-graded-paths/replay-pure.sh" "$project" "$base"
fi
grep -Fqx 'VERIFIED_PURE_ENDPOINT_RECEIPTS 95' "$base/receipt-count.txt"
sha256sum --check --strict "$base/sources.sha256"
sha256sum --check --strict "$base/isolated-prerequisites.sha256"
cp "$base/pure/"*.olean "$out/replay/"
mkdir "$out/replay/PscVerif"
cp "$base/pure/PscVerif/"*.olean "$out/replay/PscVerif/"
python3 "$src/make-isolated.py" "$root" "$project" "$out/replay"
git -C "$root" rev-parse HEAD HEAD^{tree} > "$out/revision.txt"
sha256sum "$src"/*.lean "$src/"*.sh "$src/"*.py > "$out/sources.sha256"
cd "$project"
lake --no-cache env lean --version > "$out/lean-version.txt"
lake --no-cache env bash -c '
  set -euo pipefail
  export LEAN_PATH="$1/replay:$LEAN_PATH"
  cd "$1/replay"
  for m in PscVerif/PeriodicPartnerLocalTopology PscVerif/BargeDiamondRelative     C4StackBondingClosure C4StackPathBinding C4ActualLegalCollars C4BDAnnihilator     C4LiteralTrace C4IntervalLabels C4GeometryCombined; do
    lean -j1 -o "$m.olean" "$m.lean" 2>&1 | tee "$1/$(basename "$m").log"
  done
' _ "$out"
if grep -E 'sorryAx|uses .sorry.|error:' "$out"/*.log; then exit 1; fi
total=0
for m in C4ActualLegalCollars C4BDAnnihilator C4LiteralTrace C4IntervalLabels; do
  python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py"     "$src/Audit$m.lean" "$out/$m.log" | tee "$out/$m.receipts"
  n=$(grep -c '^#print axioms ' "$src/Audit$m.lean")
  grep -Fqx "VERIFIED_ENDPOINT_RECEIPTS $n" "$out/$m.receipts"
  total=$((total+n))
done
python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py"   "$out/replay/AuditCombined.lean" "$out/C4GeometryCombined.log" | tee "$out/combined.receipts"
n=$(grep -c '^#print axioms ' "$out/replay/AuditCombined.lean")
grep -Fqx "VERIFIED_ENDPOINT_RECEIPTS $n" "$out/combined.receipts"
echo "VERIFIED_NEW_ISOLATED_RECEIPTS $((total+n))" | tee "$out/receipt-count.txt"
sha256sum --check --strict "$out/sources.sha256"
