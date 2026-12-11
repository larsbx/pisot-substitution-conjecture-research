#!/usr/bin/env bash
# Source-bound, empty-output replay. Delegates to the #705 replay (which in
# turn rebuilds the #702 chain), then rebuilds from pinned source every
# canonical PscVerif module in the import closure of PscVerif.StrictSystem
# that #705 compiled only as a slice or not at all. No cached PSC olean is
# credited.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
src="$root/archive/2026-12-10/c4-raw-degree-three"
project=$(cd "${1:?pinned PscVerif project with upstream Mathlib objects}" && pwd -P)
mkdir -p "${2:?empty output directory}"
out=$(cd "$2" && pwd -P)
test -z "$(ls -A "$out")"
cd "$root"
git rev-parse HEAD HEAD^{tree} > "$out/revision.txt"
sha256sum --check --strict "$src/source.sha256" > "$out/source-check.log"
bash "$root/archive/2026-12-08/c4-unit-leading/replay.sh" "$project" "$out/u705"
grep -Fxq 'VERIFIED_ENDPOINT_RECEIPTS 119' "$out/u705/receipt-count.txt"
test "$(grep -c ' LEAN_EXIT 0$' "$out/u705/lean-exits.txt")" = 11
python3 "$src/canonical-order.py" "$project" PscVerif.StrictSystem > "$out/canonical-order.txt"
grep -vxFf "$out/u705/trace/project-order.txt" "$out/canonical-order.txt" > "$out/canonical-rebuild.txt"
mkdir -p "$out/canon" "$out/unit" "$out/logs"
cp -r "$out/u705/trace/compiled/PscVerif" "$out/canon/"
cp "$src/"*.lean "$out/unit/"
for f in "$src/"*.lean; do cmp "$f" "$out/unit/${f##*/}"; done
cd "$project"
lake --no-cache env bash -c '
  set -euo pipefail
  out=$1
  project=$2
  export LEAN_PATH="$out/unit:$out/canon:$out/u705/unit:$out/u705/trace/modules:$LEAN_PATH"
  while read -r m; do
    rel=${m//./\/}
    lean -j1 -o "$out/canon/$rel.olean" "$project/$rel.lean" > "$out/logs/$m.log" 2>&1
    echo "canonical $m LEAN_EXIT 0" | tee -a "$out/lean-exits.txt"
  done < "$out/canonical-rebuild.txt"
  cd "$out/unit"
  lean -j1 -o C4RawDegreeThree.olean C4RawDegreeThree.lean > "$out/logs/C4RawDegreeThree.log" 2>&1
  echo "C4RawDegreeThree LEAN_EXIT 0" | tee -a "$out/lean-exits.txt"
  lean -j1 AuditC4RawDegreeThree.lean > "$out/logs/AuditC4RawDegreeThree.log" 2>&1
  echo "AuditC4RawDegreeThree LEAN_EXIT 0" | tee -a "$out/lean-exits.txt"
' _ "$out" "$project"
if grep -E 'sorryAx|error:|error\(lean\.|uses .sorry.' "$out/logs/"*.log; then exit 1; fi
test "$(grep -c '^canonical .* LEAN_EXIT 0$' "$out/lean-exits.txt")" = "$(wc -l < "$out/canonical-rebuild.txt")"
python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py" \
  "$src/AuditC4RawDegreeThree.lean" "$out/logs/AuditC4RawDegreeThree.log" | tee "$out/receipt-count.txt"
grep -Fxq "VERIFIED_ENDPOINT_RECEIPTS $(grep -c '^#print axioms ' "$src/AuditC4RawDegreeThree.lean")" "$out/receipt-count.txt"
python3 "$src/check_controls.py" | tee "$out/independent-controls.log"
cd "$root"
sha256sum --check --strict "$src/source.sha256" > "$out/final-source-check.log"
for f in "$src/"*.lean; do cmp "$f" "$out/unit/${f##*/}"; done
echo "VERIFIED_CANONICAL_REBUILT $(wc -l < "$out/canonical-rebuild.txt")" | tee -a "$out/receipt-count.txt"
