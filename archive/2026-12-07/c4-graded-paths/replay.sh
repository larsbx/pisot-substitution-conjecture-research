#!/usr/bin/env bash
# Full source-bound replay gate. Fails on any unbound candidate, missing
# prerequisite, nonstandard axiom, source substitution or incomplete audit.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
src="$root/archive/2026-12-07/c4-graded-paths"
project=$(cd "${1:?pinned PscVerif workspace}" && pwd -P)
mkdir -p "${2:?fresh output directory}"
out=$(cd "$2" && pwd -P)
mkdir "$out/new"
bash "$root/archive/2026-12-07/c4-stack-spectrum/replay.sh" "$project" "$out/spectrum"
expected=$(grep -c '^#print axioms ' "$root/archive/2026-12-07/c4-stack-spectrum/AuditC4StackSpectralExclusion.lean")
grep -Fqx "VERIFIED_ENDPOINT_RECEIPTS $expected" "$out/spectrum/receipt-count.txt"
sha256sum "$src"/*.lean "$src/"*.sh > "$out/sources.sha256"
modules=(C4CollaredSpectrum C4StrictDefectWall C4LiftTower C4TruncatedTop
  C4TensorAction C4WordOperators C4WordLift C4RawCutBinding C4WholeTilePaths
  C4IntervalAssembly C4StrictAssembly)
for m in "${modules[@]}"; do cp "$src/$m.lean" "$out/new/"; done
for a in "$src"/Audit*.lean; do cp "$a" "$out/new/"; done
cd "$project"
lake --no-cache build PscVerif.PeriodicPartnerGradedLift   PscVerif.PeriodicPartnerHullTheoremR Mathlib.Algebra.MonoidAlgebra.Basic   Mathlib.RingTheory.Ideal.Quotient.Defs > "$out/prerequisites.log" 2>&1
lake --no-cache env bash -c '
  set -euo pipefail
  out=$1; shift
  sp="$out/spectrum"
  b="$sp/base"
  export LEAN_PATH="$out/new:$sp/new:$b/new:$b/c4/new:$b/h4/new:$b/h4/base/candidate:$LEAN_PATH"
  cd "$out/new"
  for m in "$@"; do lean -j 1 -o "$m.olean" "$m.lean" 2>&1 | tee "$out/$m.log"; done
  for a in Audit*.lean; do lean -j 1 "$a" 2>&1 | tee "$out/${a%.lean}.log"; done
' _ "$out" "${modules[@]}"
if grep -E 'sorryAx|uses .sorry.|error:' "$out"/*.log; then exit 1; fi
total=0
for a in "$out/new"/Audit*.lean; do
  n=$(grep -c '^#print axioms ' "$a")
  name=$(basename "$a" .lean)
  python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py"     "$a" "$out/$name.log" | tee "$out/$name.receipts"
  grep -Fqx "VERIFIED_ENDPOINT_RECEIPTS $n" "$out/$name.receipts"
  total=$((total+n))
done
echo "VERIFIED_ENDPOINT_RECEIPTS $total" | tee "$out/receipt-count.txt"
for f in "$out/new/"*.lean; do cmp "$f" "$src/$(basename "$f")"; done
sha256sum --check --strict "$out/sources.sha256"
