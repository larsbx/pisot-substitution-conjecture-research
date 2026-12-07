#!/usr/bin/env bash
# Full module-bound source replay, including the actual graph specialization.
# This gate is not represented as passed by the isolated source-body audit.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
src="$root/archive/2026-12-07/c4-literal-interval-closure"
sp="$root/archive/2026-12-07/c4-stack-spectrum"
gr="$root/archive/2026-12-07/c4-graded-paths"
project=$(cd "${1:?pinned PscVerif workspace}" && pwd -P)
mkdir -p "${2:?fresh output directory}"
out=$(cd "$2" && pwd -P)
mkdir "$out/new"
bash "$root/archive/2026-12-07/c4-stack-bonding/replay.sh" "$project" "$out/base"
grep -Fqx 'VERIFIED_ENDPOINT_RECEIPTS 47' "$out/base/receipt-count.txt"
grep -Fqx 'VERIFIED_ENDPOINT_RECEIPTS 395' "$out/base/c4/receipt-count.txt"
grep -Fqx 'VERIFIED_ENDPOINT_RECEIPTS 63' "$out/base/h4/receipt-count.txt"
grep -Fqx 'VERIFIED_ENDPOINT_RECEIPTS 116' "$out/base/h4/base/receipt-count.txt"
for m in C4SpectralAlgebra C4TensorSpectrum C4SpectrumControls; do cp "$sp/$m.lean" "$out/new/"; done
for m in C4CollaredSpectrum C4StrictDefectWall C4TruncatedTop C4TensorAction C4LiftTower   C4WordLift C4WordOperators C4RawCutBinding; do cp "$gr/$m.lean" "$out/new/"; done
for m in C4ActualLegalCollars C4BDAnnihilator C4LiteralTrace C4GraphSpectralTransfer   C4DecoratedTraces C4IntervalLabels C4DegreeOneBinding C4SingletonTransience   C4HullIntervalTheorem C4ActualForwardBinding; do cp "$src/$m.lean" "$out/new/"; done
cp "$sp/AuditC4TensorPure.lean" "$sp/AuditC4SpectrumControls.lean" "$out/new/"
for m in C4CollaredSpectrum C4StrictDefectWall C4TruncatedTop C4TensorAction C4LiftTower   C4WordLift C4WordOperators; do cp "$gr/Audit$m.lean" "$out/new/"; done
cp "$src"/Audit*.lean "$out/new/"
cd "$project"
lake --no-cache build PscVerif.BargeDiamondRelative PscVerif.PeriodicPartnerGradedLift   PscVerif.PeriodicPartnerLocalTopology Mathlib.RingTheory.Norm.Transitivity   Mathlib.LinearAlgebra.Matrix.Kronecker Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs   Mathlib.LinearAlgebra.Eigenspace.Charpoly Mathlib.FieldTheory.SplittingField.Construction   Mathlib.Algebra.MonoidAlgebra.Basic Mathlib.RingTheory.Ideal.Quotient.Defs   > "$out/prerequisites.log" 2>&1
lake --no-cache env bash -c '
  set -euo pipefail
  b="$1/base"; out=$1; shift
  export LEAN_PATH="$out/new:$b/new:$b/c4/new:$b/h4/new:$b/h4/base/candidate:$LEAN_PATH"
  cd "$out/new"
  for m in "$@"; do lean -j1 -o "$m.olean" "$m.lean" 2>&1 | tee "$out/$m.log"; done
  for a in Audit*.lean; do lean -j1 "$a" 2>&1 | tee "$out/${a%.lean}.log"; done
' _ "$out" C4SpectralAlgebra C4TensorSpectrum C4SpectrumControls C4CollaredSpectrum   C4StrictDefectWall C4TruncatedTop C4TensorAction C4LiftTower C4WordLift C4WordOperators   C4ActualLegalCollars C4BDAnnihilator C4LiteralTrace C4GraphSpectralTransfer   C4DecoratedTraces C4IntervalLabels C4DegreeOneBinding C4SingletonTransience   C4HullIntervalTheorem C4RawCutBinding C4ActualForwardBinding
if grep -E 'sorryAx|uses .sorry.|error:' "$out"/*.log; then exit 1; fi
total=0
for a in "$out/new"/Audit*.lean; do
 n=$(grep -c '^#print axioms ' "$a"); m=$(basename "$a" .lean)
 python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py"    "$a" "$out/$m.log" | tee "$out/$m.receipts"
 grep -Fqx "VERIFIED_ENDPOINT_RECEIPTS $n" "$out/$m.receipts"
 total=$((total+n))
done
echo "VERIFIED_FULL_ENDPOINT_RECEIPTS $total" | tee "$out/receipt-count.txt"
