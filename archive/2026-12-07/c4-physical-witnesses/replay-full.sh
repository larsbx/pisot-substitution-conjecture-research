#!/usr/bin/env bash
# Full source-module chain, including the previously open raw-cut and
# actual forward-graph specialization. Never substitutable by the
# isolated proof-body receipt.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
src="$root/archive/2026-12-07/c4-physical-witnesses"
project=$(cd "${1:?pinned PscVerif project}" && pwd -P)
mkdir -p "${2:?fresh output directory}"
out=$(cd "$2" && pwd -P)
mkdir "$out/new"
cd "$root"
sha256sum --check --strict "$src/evidence/source.sha256" "$src/evidence/predecessors.sha256"
bash "$root/archive/2026-12-07/c4-literal-interval-closure/replay-full.sh" "$project" "$out/predecessor"
grep -Eq '^VERIFIED_FULL_ENDPOINT_RECEIPTS [1-9][0-9]*$' "$out/predecessor/receipt-count.txt"
cp "$src/"*.lean "$out/new/"
cd "$project"
lake --no-cache env bash -c '
  set -euo pipefail
  out=$1
  p="$out/predecessor"
  b="$p/base"
  export LEAN_PATH="$out/new:$p/new:$b/new:$b/c4/new:$b/h4/new:$b/h4/base/candidate:$LEAN_PATH"
  cd "$out/new"
  for m in C4PhysicalPathSelection C4LengthCoordinates C4GridRefinement C4ActualPhysicalWitnesses;do
    lean -j1 -o "$m.olean" "$m.lean" > "$out/$m.log" 2>&1
  done
  for f in Audit*.lean;do lean -j1 "$f" > "$out/${f%.lean}.log" 2>&1;done
' _ "$out"
if grep -E 'sorryAx|error:|error\(lean\.|declaration uses .sorry.' "$out/"*.log;then exit 1;fi
total=0
for f in "$out/new"/Audit*.lean;do
  m=$(basename "$f" .lean)
  n=$(grep -c '^#print axioms ' "$f")
  python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py" "$f" "$out/$m.log" | tee "$out/$m.receipts"
  grep -Fqx "VERIFIED_ENDPOINT_RECEIPTS $n" "$out/$m.receipts"
  total=$((total+n))
done
echo "VERIFIED_PHYSICAL_FULL_RECEIPTS $total" | tee "$out/receipt-count.txt"
for f in "$out/new/"*.lean;do cmp "$f" "$src/$(basename "$f")";done
cd "$root"
sha256sum --check --strict "$src/evidence/source.sha256"
