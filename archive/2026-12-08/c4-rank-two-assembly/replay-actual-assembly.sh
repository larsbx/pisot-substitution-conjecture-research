#!/usr/bin/env bash
# Rebuild the actual rank-two chain using the previously accepted final-fork
# source replay, not an arbitrary old archive olean directory.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
src="$root/archive/2026-12-08/c4-rank-two-assembly"
project=$(cd "${1:?pinned PscVerif workspace with the required Mathlib objects}" && pwd -P)
mkdir -p "${2:?new empty output directory}"
out=$(cd "$2" && pwd -P)
test -z "$(ls -A "$out")"
prev="$out/previous"
actual="$out/actual"
mkdir -p "$actual"/{compiled,modules,logs,audit-logs}
cd "$root"
sha256sum --check --strict "$src/evidence/source.sha256" "$src/evidence/predecessors.sha256" > "$actual/input-digests.log"
# In particular, this freshly checks the toolchain and package revisions,
# the exact abstract KernelCofactor quotient slice and all prior receipts.
bash "$root/archive/2026-12-08/c4-final-fork/replay-final-fork.sh" "$project" "$prev"
# Includes the server/private and IR sidecars of module-based sources.
cp -a "$prev/fork/compiled/PscVerif" "$actual/compiled/"
python3 "$src/check-source-plan.py" "$root" "$project" "$prev"
cd "$project"
lake --no-cache env lean --version > "$actual/lean-version.txt"
cmp "$prev/fork/lean-version.txt" "$actual/lean-version.txt"
lake --no-cache env bash -c '
  set -euo pipefail
  root=$1; project=$2; src=$3; prev=$4; actual=$5
  export LEAN_PATH="$actual/compiled:$actual/modules:$LEAN_PATH"
  while IFS=$'"'"'\t'"'"' read -r m path;do
    rel=${m//./\/}
    if [[ "$path" = @previous/* ]]; then
      input="$prev/${path#@previous/}"
    else input="$root/$path";fi
    if [[ "$m" = PscVerif.* ]];then
      if [[ "$path" = @previous/* ]];then
        test "$m" = PscVerif.KernelCofactor
        test -f "$actual/compiled/$rel.olean"
        echo "slice $m VERIFIED_PREVIOUS_OUTPUT" | tee -a "$actual/lean-exits.txt"
      else
        cmp "$input" "$project/$rel.lean"
        if grep -Fxq "$m" "$prev/fork/all-project-order.txt";then
          test -f "$actual/compiled/$rel.olean"
          echo "canonical $m VERIFIED_PREVIOUS_OUTPUT" | tee -a "$actual/lean-exits.txt"
        else
          lean -j1 -o "$actual/compiled/$rel.olean" "$project/$rel.lean" > "$actual/logs/$m.log" 2>&1
          echo "canonical $m LEAN_EXIT 0" | tee -a "$actual/lean-exits.txt"
        fi
      fi
    else
      cp "$input" "$actual/modules/$m.lean"
      cmp "$input" "$actual/modules/$m.lean"
      (cd "$actual/modules"; lean -j1 -o "$m.olean" "$m.lean") > "$actual/logs/$m.log" 2>&1
      echo "archive $m LEAN_EXIT 0" | tee -a "$actual/lean-exits.txt"
    fi
  done < "$src/source-plan.tsv"
  python3 "$src/run-grouped-audits.py" "$root" "$actual"
' _ "$root" "$project" "$src" "$prev" "$actual"
if grep -E "sorryAx|error:|error\(lean\.|uses .sorry." "$actual/logs/"*.log "$actual/audit-logs/"*.log;then exit 1;fi
python3 "$src/check-assembly-receipts.py" "$actual"
python3 "$src/check-new-proof-refusals.py" "$actual" > "$actual/refusal-controls.log"
cd "$root"
sha256sum --check --strict "$src/evidence/source.sha256" "$src/evidence/predecessors.sha256" > "$actual/final-input-digests.log"
