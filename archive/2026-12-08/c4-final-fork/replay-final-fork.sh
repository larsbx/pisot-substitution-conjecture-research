#!/usr/bin/env bash
# Rebuild the trace/cofactor gate and then the exact ordinary-hull fork.
# Requires pinned dependencies with the referenced Mathlib object closure.
# UUID-free local output; no publication, checkout mutation, or claim promotion.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
src="$root/archive/2026-12-08/c4-final-fork"
trace_src="$root/archive/2026-12-08/c4-trace-cofactor"
project=$(cd "${1:?pinned PscVerif workspace with required Mathlib objects}" && pwd -P)
mkdir -p "${2:?empty output directory}"
out=$(cd "$2" && pwd -P)
test -z "$(ls -A "$out")"
trace="$out/trace"
fork="$out/fork"
mkdir "$fork"
cd "$root"
sha256sum --check --strict "$src/evidence/source.sha256" "$src/evidence/predecessors.sha256" > "$fork/input-digests.log"
(cd "$src/prior-geometry"; sha256sum --check --strict source.sha256) > "$fork/review-source-digests.log"
(cd "$project"; sha256sum --check --strict "$src/prior-geometry/psc-source.sha256") > "$fork/review-project-digests.log"
# A fresh predecessor gate, not a supplied arbitrary olean directory.
bash "$trace_src/replay-source-bound.sh" "$project" "$trace"
python3 "$src/prepare-final-replay.py" "$root" "$project" "$fork" "$trace"
(cd "$fork"; sha256sum --check --strict "$src/evidence/generated.sha256") > "$fork/generated-digests.log"
mkdir -p "$fork/compiled" "$fork/logs"
# One complete canonical module namespace. Earlier checked olean outputs
# come only from the successful trace gate immediately above.
cp -a "$trace/compiled/PscVerif" "$fork/compiled/"
git -C "$root" rev-parse HEAD HEAD^{tree} > "$fork/baseline-revision.txt"
cd "$project"
lake --no-cache env lean --version > "$fork/lean-version.txt"
cmp "$trace/lean-version.txt" "$fork/lean-version.txt"
lake --no-cache env bash -c '
  set -euo pipefail
  fork=$1; trace=$2; project=$3
  export LEAN_PATH="$fork/compiled:$fork/modules:$trace/modules:$LEAN_PATH"
  while read -r m;do
    rel=${m//./\/}
    lean -j1 -o "$fork/compiled/$rel.olean" "$project/$rel.lean" > "$fork/logs/$m.log" 2>&1
    echo "canonical $m LEAN_EXIT 0" | tee -a "$fork/lean-exits.txt"
  done < "$fork/project-order.txt"
  cd "$fork/modules"
  while read -r m;do
    lean -j1 -o "$m.olean" "$m.lean" > "$fork/logs/$m.log" 2>&1
    echo "archive $m LEAN_EXIT 0" | tee -a "$fork/lean-exits.txt"
  done < "$fork/module-order.txt"
  while read -r tag m;do
    lean -j1 "$m.lean" > "$fork/logs/$m.log" 2>&1
    echo "audit $m LEAN_EXIT 0" | tee -a "$fork/lean-exits.txt"
  done < "$fork/audit-order.txt"
' _ "$fork" "$trace" "$project"
if grep -E "sorryAx|error:|error\(lean\.|uses .sorry." "$fork/logs/"*.log;then exit 1;fi
declare -A totals
while read -r tag m;do
  f="$fork/modules/$m.lean"
  n=$(grep -c '^#print axioms ' "$f")
  python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py" "$f" "$fork/logs/$m.log" | tee "$fork/logs/$m.receipts"
  grep -Fxq "VERIFIED_ENDPOINT_RECEIPTS $n" "$fork/logs/$m.receipts"
  totals[$tag]=$(("${totals[$tag]:-0}" + n))
done < "$fork/audit-order.txt"
for pair in 'geometry 66' 'consumer 8' 'final 58';do
  read -r name expect <<<"$pair"
  test "${totals[$name]}" = "$expect"
  echo "VERIFIED_${name^^}_RECEIPTS ${totals[$name]}" | tee -a "$fork/receipt-counts.txt"
done
test "$(grep -c '^canonical .* LEAN_EXIT 0$' "$fork/lean-exits.txt")" = 19
test "$(wc -l < "$fork/all-project-order.txt")" = 51
test "$(sort -u "$fork/all-project-order.txt" | wc -l)" = 51
echo 'VERIFIED_ADDITIONAL_COMPLETE_CANONICAL_MODULES 19' | tee -a "$fork/receipt-counts.txt"
echo 'VERIFIED_TOTAL_COMPLETE_CANONICAL_MODULES 51' | tee -a "$fork/receipt-counts.txt"
cd "$root"
sha256sum --check --strict "$src/evidence/source.sha256" "$src/evidence/predecessors.sha256" > "$fork/final-input-digests.log"
(cd "$fork"; sha256sum --check --strict "$src/evidence/generated.sha256") >> "$fork/final-input-digests.log"
