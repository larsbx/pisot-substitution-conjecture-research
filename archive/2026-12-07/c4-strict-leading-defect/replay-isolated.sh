#!/usr/bin/env bash
# Rebuild the existing pure 95-endpoint prerequisite, then the new finite
# literal and analytic proof bodies. This does not certify the actual hull.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
src="$root/archive/2026-12-07/c4-strict-leading-defect"
project=$(cd "${1:?pinned PscVerif workspace}" && pwd -P)
mkdir -p "${2:?fresh output directory}"
out=$(cd "$2" && pwd -P)
mkdir "$out/replay"
cd "$root"
sha256sum --check --strict "$src/evidence/source.sha256" "$src/evidence/predecessors.sha256"
test "$(cat "$project/lean-toolchain")" = 'leanprover/lean4:v4.34.0-rc2'
test "$(git -C "$project/.lake/packages/mathlib" rev-parse HEAD)" = '4edb0dbaa3b3cf729d86d1e2f035474d5ae2ac09'
cmp "$project/lake-manifest.json" "$root/proof/PscVerif/lake-manifest.json"
for m in PeriodicPartnerStackWordRigidity PeriodicPartnerGradedLift Binomial Reduction StrictSystemCore;do
  cmp "$project/PscVerif/$m.lean" "$root/proof/PscVerif/PscVerif/$m.lean"
done
bash "$root/archive/2026-12-07/c4-graded-paths/replay-pure.sh" "$project" "$out/base"
grep -Fxq 'VERIFIED_PURE_ENDPOINT_RECEIPTS 95' "$out/base/receipt-count.txt"
python3 "$src/make-leading.py" "$root" "$out/replay"
python3 "$src/make-literal.py" "$root" "$out/replay"
(cat "$src/C4PowerSumBound.lean";tail -n +2 "$src/AuditC4PowerSumBound.lean") > "$out/replay/PowerSumIsolated.lean"
(cd "$out/replay";sha256sum --check --strict "$src/evidence/generated.sha256")
cd "$project"
lake --no-cache env lean --version > "$out/lean-version.txt"
grep -Fq 'commit 6a10ac8c22beadecabdbb0919c2b50214762f91d' "$out/lean-version.txt"
lake --no-cache env bash -c '
  set -euo pipefail
  out=$1
  export LEAN_PATH="$out/replay:$out/base/pure:$LEAN_PATH"
  cd "$out/replay"
  lean -j1 -o StrictLeadingDefectIsolated.olean StrictLeadingDefectIsolated.lean > "$out/StrictLeadingDefectIsolated.log" 2>&1
  echo "StrictLeadingDefectIsolated LEAN_EXIT 0" | tee -a "$out/lean-exits.txt"
  for m in StrictLiteralBindingIsolated PeriodicForkGateIsolated PowerSumIsolated;do
    lean -j1 "$m.lean" > "$out/$m.log" 2>&1
    echo "$m LEAN_EXIT 0" | tee -a "$out/lean-exits.txt"
  done
' _ "$out"
total=0
for pair in 'C4StrictLeadingDefect StrictLeadingDefectIsolated' 'C4StrictLiteralBinding StrictLiteralBindingIsolated' 'C4PeriodicForkGate PeriodicForkGateIsolated' 'C4PowerSumBound PowerSumIsolated';do
  read -r a m <<<"$pair"
  if grep -E 'sorryAx|error:|error\(lean\.|declaration uses .sorry.' "$out/$m.log";then exit 1;fi
  python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py" "$src/Audit$a.lean" "$out/$m.log" | tee "$out/$m.receipts"
  n=$(grep -c '^#print axioms ' "$src/Audit$a.lean")
  grep -Fxq "VERIFIED_ENDPOINT_RECEIPTS $n" "$out/$m.receipts"
  total=$((total+n))
done
test "$total" = 39
echo "VERIFIED_STRICT_ISOLATED_RECEIPTS $total" | tee "$out/receipt-count.txt"
cd "$root"
sha256sum --check --strict "$src/evidence/source.sha256" "$src/evidence/predecessors.sha256"
