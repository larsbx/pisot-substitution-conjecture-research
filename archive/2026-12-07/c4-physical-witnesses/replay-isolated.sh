#!/usr/bin/env bash
# The exact finite/physical proof-body gate. No actual stack topology
# declaration is stubbed, imported as a new axiom, or claimed replayed.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
src="$root/archive/2026-12-07/c4-physical-witnesses"
project=$(cd "${1:?pinned PscVerif project}" && pwd -P)
mkdir -p "${2:?fresh output directory}"
out=$(cd "$2" && pwd -P)
mkdir "$out/replay"
cd "$root"
sha256sum --check --strict "$src/evidence/source.sha256"
sha256sum --check --strict "$src/evidence/predecessors.sha256"
test "$(cat "$project/lean-toolchain")" = 'leanprover/lean4:v4.34.0-rc2'
test "$(git -C "$project/.lake/packages/mathlib" rev-parse HEAD)" = '4edb0dbaa3b3cf729d86d1e2f035474d5ae2ac09'
cmp "$project/lake-manifest.json" "$root/proof/PscVerif/lake-manifest.json"
python3 "$src/make-isolated.py" "$root" "$out/replay"
(cd "$out/replay";sha256sum --check --strict "$src/evidence/generated.sha256")
cd "$project"
lake --no-cache env lean --version > "$out/lean-version.txt"
grep -Fq 'commit 6a10ac8c22beadecabdbb0919c2b50214762f91d' "$out/lean-version.txt"
lake --no-cache env bash -c '
  set -euo pipefail
  out=$1;cd "$out/replay"
  for m in PathSelectionIsolated LengthCoordinatesIsolated GridRefinementIsolated; do
    lean -j1 "$m.lean" > "$out/$m.log" 2>&1
    echo "$m LEAN_EXIT 0" | tee -a "$out/lean-exits.txt"
  done
' _ "$out"
total=0
for pair in 'C4PhysicalPathSelection PathSelectionIsolated' 'C4LengthCoordinates LengthCoordinatesIsolated' 'C4GridRefinement GridRefinementIsolated'; do
  read -r a m <<<"$pair"
  if grep -E 'sorryAx|error:|error\(lean\.|declaration uses .sorry.' "$out/$m.log"; then exit 1; fi
  python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py" "$src/Audit$a.lean" "$out/$m.log" | tee "$out/$m.receipts"
  n=$(grep -c '^#print axioms ' "$src/Audit$a.lean")
  grep -Fqx "VERIFIED_ENDPOINT_RECEIPTS $n" "$out/$m.receipts"
  total=$((total+n))
done
test "$total" = 23
echo "VERIFIED_PHYSICAL_ISOLATED_RECEIPTS $total" | tee "$out/receipt-count.txt"
cd "$root"
sha256sum --check --strict "$src/evidence/source.sha256"
