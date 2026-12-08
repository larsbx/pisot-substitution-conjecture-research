#!/usr/bin/env bash
# Fresh replay of the nonunit rank-two shortcut: #702's source plan, #692's consumer chain and the
# two new modules, in one LEAN_PATH, from an empty output directory.
#   bash archive/2026-12-08/c4-nonunit-rank-two-shortcut/replay-shortcut.sh PSCVERIF_PROJECT NEW_EMPTY_OUTPUT
# Two recorded deviations from #702's own replay (README, "Evidence and replay"):
#   * PscVerif.KernelCofactor is compiled from the canonical proof-bank source, not the archived
#     declaration slice: #692's chain imports PscVerif.SectorBridge, which needs ctrl_irreducible.
#   * C4TracePower is read from repaired/: `smul_pow` -> `_root_.smul_pow` (Mathlib's
#     Polynomial.smul_pow becomes visible under `open Polynomial` in the larger import closure).
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
here="$root/archive/2026-12-08/c4-nonunit-rank-two-shortcut"
project=$(cd "${1:?pinned PscVerif project}" && pwd -P)
mkdir -p "${2:?new empty output directory}"; out=$(cd "$2" && pwd -P)
test -z "$(ls -A "$out")"
mkdir -p "$out"/{compiled/PscVerif,modules,logs}
python3 "$here/order.py" "$root" "$project" > "$out/order.tsv"
cd "$project"
lake --no-cache env bash -c '
set -euo pipefail
here=$1; out=$2
export LEAN_PATH="$out/compiled:$out/modules:$LEAN_PATH"
while IFS=$'"'"'\t'"'"' read -r m src; do
  if [[ "$m" = PscVerif.* ]]; then
    rel=${m//./\/}; mkdir -p "$out/compiled/$(dirname "$rel")"
    lean -o "$out/compiled/$rel.olean" "$src" > "$out/logs/$m.log" 2>&1
  else
    cp "$src" "$out/modules/$m.lean"; cmp "$src" "$out/modules/$m.lean"
    (cd "$out/modules"; lean -o "$m.olean" "$m.lean") > "$out/logs/$m.log" 2>&1
  fi
  echo "$m LEAN_EXIT 0 ${src#*/archive/}" >> "$out/lean-exits.txt"
done < "$out/order.tsv"
cp "$here/AuditNonunitRankTwoShortcut.lean" "$out/modules/"
(cd "$out/modules"; lean AuditNonunitRankTwoShortcut.lean) > "$out/audit.log" 2>&1
' _ "$here" "$out"
if grep -lE "error|sorryAx|declaration uses .sorry." "$out/logs/"*.log "$out/audit.log"; then exit 1; fi
test "$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$out/audit.log")" = 3
echo "VERIFIED_SHORTCUT_RECEIPTS 3 ($(wc -l < "$out/lean-exits.txt") modules)"
