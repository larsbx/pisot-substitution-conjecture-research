#!/usr/bin/env bash
# Replay the original audited archive unchanged, then these new candidates.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
project=$(cd "${1:?pinned PscVerif workspace}" && pwd -P)
mkdir -p "${2:?fresh output directory}"
out=$(cd "$2" && pwd -P)
src="$root/archive/2026-12-05/h4-edge-sums"
mkdir "$out/new"
bash "$root/archive/2026-12-05/h4-topology/replay_lean.sh" "$project" "$out/base"
git -C "$root" rev-parse HEAD HEAD^{tree} > "$out/revision.txt"
sha256sum "$src"/*.lean "$src"/replay.sh "$src"/check_alignment.py "$src"/alignment.expected.txt > "$out/source.sha256"
for module in H4PartitionNaturality H4LiteralWord H4AlignedBinding H4LocalTrace H4FlapAlignment H4PartitionAssembly H4TileAlignment H4Closure AuditEdgeSums; do
  cp "$src/$module.lean" "$out/new/"
  cmp "$src/$module.lean" "$out/new/$module.lean"
done
cd "$project"
lake --no-cache env bash -c '
  set -euo pipefail
  out=$1
  export LEAN_PATH="$LEAN_PATH:$out/base/candidate:$out/new"
  cd "$out/new"
  for module in H4PartitionNaturality H4LiteralWord H4AlignedBinding H4LocalTrace H4FlapAlignment H4PartitionAssembly H4TileAlignment H4Closure; do
    lean -o "$module.olean" "$module.lean" 2>&1 | tee "$out/$module.log"
  done
  lean AuditEdgeSums.lean 2>&1 | tee "$out/axioms.log"
' _ "$out"
if grep -E 'sorryAx|uses .sorry.|error:' "$out"/*.log; then exit 1; fi
python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py"   "$src/AuditEdgeSums.lean" "$out/axioms.log" | tee "$out/receipt-count.txt"
grep -Fqx 'VERIFIED_ENDPOINT_RECEIPTS 63' "$out/receipt-count.txt"
for module in H4PartitionNaturality H4LiteralWord H4AlignedBinding H4LocalTrace H4FlapAlignment H4PartitionAssembly H4TileAlignment H4Closure AuditEdgeSums; do
  cmp "$src/$module.lean" "$out/new/$module.lean"
done
python3 "$src/check_alignment.py" | diff -u "$src/alignment.expected.txt" -
sha256sum --check --strict "$out/source.sha256"
