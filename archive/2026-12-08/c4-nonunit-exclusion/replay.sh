#!/usr/bin/env bash
# Fresh default; optional third arg permits only the exact committed #702 object set.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$src/../../.." && pwd -P)
project=$(cd "${1:?pinned Lean/mathlib project}" && pwd -P)
mkdir -p "${2:?empty replay output}"
out=$(cd "$2" && pwd -P)
test -z "$(ls -A "$out")"
prior="$root/archive/2026-12-08/c4-rank-two-assembly"
mkdir -p "$out"/{modules,logs}
(cd "$root"; sha256sum -c --strict "$src/evidence/source.sha256" "$src/evidence/predecessors.sha256") > "$out/input-digests.log"
(cd "$project"; lake env lean --version; git -C .lake/packages/mathlib rev-parse HEAD) > "$out/toolchain.txt"
cmp "$out/toolchain.txt" "$prior/evidence/toolchain.txt"
if [[ $# = 3 ]]; then
  actual=$(cd "$3" && pwd -P)
  python3 "$src/verify-predecessor.py" "$root" "$actual" > "$out/predecessor-objects.log"
else
  bash "$prior/replay-actual-assembly.sh" "$project" "$out/predecessor"
  actual="$out/predecessor/actual"
fi
python3 "$prior/check-assembly-receipts.py" "$actual" > "$out/predecessor-receipt-summary.txt"
cd "$project"
lake --no-cache env bash -c '
  set -euo pipefail
  src=$1; root=$2; actual=$3; out=$4
  export LEAN_PATH="$out/modules:$actual/modules:$actual/compiled:$LEAN_PATH"
  cd "$out/modules"
  while IFS=$'"'"'\t'"'"' read -r m path; do
    if [[ "$path" = @new/* ]]; then input="$src/${path#@new/}"; else input="$root/$path"; fi
    cp "$input" "$m.lean"
    cmp "$input" "$m.lean"
    lean -j1 -o "$m.olean" "$m.lean" > "$out/logs/$m.log" 2>&1
    echo "$m LEAN_EXIT 0" | tee -a "$out/lean-exits.txt"
  done < "$src/module-plan.tsv"
  cp "$src/AuditC4RankTwoNonunitExclusion.lean" .
  lean -j1 AuditC4RankTwoNonunitExclusion.lean > "$out/audit.log" 2>&1
' _ "$src" "$root" "$actual" "$out"
if grep -E "sorryAx|error:|error\(lean\.|uses .sorry." "$out/logs/"*.log "$out/audit.log"; then exit 1; fi
python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py" "$src/AuditC4RankTwoNonunitExclusion.lean" "$out/audit.log" > "$out/receipt-summary.txt"
python3 "$src/check-controls.py" "$root" "$out/audit.log" > "$out/refusal-controls.log"
(cd "$root"; sha256sum -c --strict "$src/evidence/source.sha256" "$src/evidence/predecessors.sha256") > "$out/final-input-digests.log"
