#!/usr/bin/env bash
# Rebuild all selected complete canonical modules and two exact declaration
# slices in a fresh output directory. The full physical/stack chain is separate.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
src="$root/archive/2026-12-08/c4-trace-cofactor"
project=$(cd "${1:?pinned PscVerif workspace with required Mathlib objects}" && pwd -P)
mkdir -p "${2:?empty output directory}"
out=$(cd "$2" && pwd -P)
test -z "$(ls -A "$out")"
cd "$root"
sha256sum --check --strict "$src/evidence/source.sha256" "$src/evidence/predecessors.sha256" > "$out/input-digests.log"
test "$(cat "$project/lean-toolchain")" = 'leanprover/lean4:v4.34.0-rc2'
test "$(git -C "$project/.lake/packages/mathlib" rev-parse HEAD)" = '4edb0dbaa3b3cf729d86d1e2f035474d5ae2ac09'
python3 - "$project" <<'PY'
import json, pathlib, subprocess, sys
p=pathlib.Path(sys.argv[1])
for x in json.loads((p/"lake-manifest.json").read_text())["packages"]:
    sha=subprocess.check_output(["git","-C",str(p/".lake/packages"/x["name"]),"rev-parse","HEAD"],text=True).strip()
    assert sha==x["rev"], (x["name"],sha,x["rev"])
PY
python3 "$src/prepare-replay.py" "$root" "$project" "$out"
(cd "$out"; sha256sum --check --strict "$src/evidence/generated.sha256") > "$out/generated-digests.log"
mkdir -p "$out/compiled/PscVerif" "$out/logs"
git -C "$root" rev-parse HEAD HEAD^{tree} > "$out/baseline-revision.txt"
cd "$project"
lake --no-cache env lean --version > "$out/lean-version.txt"
grep -Fq 'commit 6a10ac8c22beadecabdbb0919c2b50214762f91d' "$out/lean-version.txt"
lake --no-cache env bash -c '
  set -euo pipefail
  out=$1
  project=$2
  export LEAN_PATH="$out/compiled:$out/modules:$LEAN_PATH"
  while read -r m;do
    rel=${m//./\/}
    lean -j1 -o "$out/compiled/$rel.olean" "$project/$rel.lean" > "$out/logs/$m.log" 2>&1
    echo "canonical $m LEAN_EXIT 0" | tee -a "$out/lean-exits.txt"
  done < "$out/project-order.txt"
  cd "$out/slices"
  lean -j1 -o "$out/compiled/PscVerif/KernelCofactor.olean" PscVerif/KernelCofactor.lean > "$out/logs/KernelCofactorSlice.log" 2>&1
  echo "slice KernelCofactor LEAN_EXIT 0" | tee -a "$out/lean-exits.txt"
  cd "$out/modules"
  while read -r m;do
    lean -j1 -o "$m.olean" "$m.lean" > "$out/logs/$m.log" 2>&1
    echo "archive $m LEAN_EXIT 0" | tee -a "$out/lean-exits.txt"
  done < "$out/module-order.txt"
  while read -r tag m;do
    lean -j1 "$m.lean" > "$out/logs/$m.log" 2>&1
    echo "audit $m LEAN_EXIT 0" | tee -a "$out/lean-exits.txt"
  done < "$out/audit-order.txt"
' _ "$out" "$project"
# Elaboration errors, sorry-based warnings, nonstandard axioms and
# missing or duplicate names refuse the claimed evidence.
if grep -E "sorryAx|error:|error\(lean\.|uses .sorry." "$out/logs/"*.log; then exit 1; fi
declare -A totals
while read -r tag m;do
  f="$out/modules/$m.lean"
  n=$(grep -c '^#print axioms ' "$f")
  python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py" "$f" "$out/logs/$m.log" | tee "$out/logs/$m.receipts"
  grep -Fxq "VERIFIED_ENDPOINT_RECEIPTS $n" "$out/logs/$m.receipts"
  totals[$tag]=$((${totals[$tag]:-0} + n))
done < "$out/audit-order.txt"
for pair in 'pure 95' 'strict 39' 'actual 4' 'dependency 9' 'new 59';do
  read -r name expect <<<"$pair"
  test "${totals[$name]}" = "$expect"
  echo "VERIFIED_${name^^}_RECEIPTS ${totals[$name]}" | tee -a "$out/receipt-counts.txt"
done
test "$(grep -c '^canonical .* LEAN_EXIT 0$' "$out/lean-exits.txt")" = 32
echo 'VERIFIED_COMPLETE_CANONICAL_MODULES 32' | tee -a "$out/receipt-counts.txt"
cd "$root"
sha256sum --check --strict "$src/evidence/source.sha256" "$src/evidence/predecessors.sha256" > "$out/final-input-digests.log"
(cd "$out"; sha256sum --check --strict "$src/evidence/generated.sha256") >> "$out/final-input-digests.log"
