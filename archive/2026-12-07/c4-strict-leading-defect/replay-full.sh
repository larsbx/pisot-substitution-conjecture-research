#!/usr/bin/env bash
# Full actual-hull module specialization. Must not be called passed on
# the basis of the 39 finite/analytic proof-body receipts.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
src="$root/archive/2026-12-07/c4-strict-leading-defect"
project=$(cd "${1:?pinned PscVerif workspace}" && pwd -P)
mkdir -p "${2:?fresh output directory}"
out=$(cd "$2" && pwd -P)
mkdir "$out/new"
cd "$root"
sha256sum --check --strict "$src/evidence/source.sha256" "$src/evidence/predecessors.sha256"
for m in Binomial Reduction StrictSystemCore PeriodicPartnerFixedPointClassification PeriodicPartnerFixedPointHull PeriodicPartnerHull;do
  cmp "$project/PscVerif/$m.lean" "$root/proof/PscVerif/PscVerif/$m.lean"
done
bash "$root/archive/2026-12-07/c4-physical-witnesses/replay-full.sh" "$project" "$out/physical"
grep -Eq '^VERIFIED_PHYSICAL_FULL_RECEIPTS [1-9][0-9]*$' "$out/physical/receipt-count.txt"
cp "$src/"*.lean "$out/new/"
cd "$project"
lake --no-cache build PscVerif.StrictSystemCore PscVerif.PeriodicPartnerFixedPointClassification Mathlib.Basic.Complex.Basic Mathlib.Algebra.Order.Archimedean.Real.Basic Mathlib.Algebra.Order.Floor.Ring Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Pigeonhole Mathlib.Data.Fintype.Lattice Mathlib.Data.Int.Interval Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.FieldSimp > "$out/prerequisites.log" 2>&1
lake --no-cache env bash -c '
  set -euo pipefail
  out=$1
  p="$out/physical"
  q="$p/predecessor"
  b="$q/base"
  export LEAN_PATH="$out/new:$p/new:$q/new:$b/new:$b/c4/new:$b/h4/new:$b/h4/base/candidate:$LEAN_PATH"
  cd "$out/new"
  for m in C4StrictLeadingDefect C4StrictLiteralBinding C4PeriodicForkGate C4PowerSumBound C4ActualPeriodicCounting;do
    lean -j1 -o "$m.olean" "$m.lean" > "$out/$m.log" 2>&1
  done
  for f in Audit*.lean;do lean -j1 "$f" > "$out/${f%.lean}.log" 2>&1;done
' _ "$out"
if grep -E 'sorryAx|error:|error\(lean\.|declaration uses .sorry.' "$out/"*.log;then exit 1;fi
total=0
for f in "$out/new"/Audit*.lean;do
  a=$(basename "$f" .lean)
  n=$(grep -c '^#print axioms ' "$f")
  python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py" "$f" "$out/$a.log" | tee "$out/$a.receipts"
  grep -Fxq "VERIFIED_ENDPOINT_RECEIPTS $n" "$out/$a.receipts"
  total=$((total+n))
done
test "$total" = 43
echo "VERIFIED_STRICT_FULL_RECEIPTS $total" | tee "$out/receipt-count.txt"
for f in "$out/new/"*.lean;do cmp "$f" "$src/$(basename "$f")";done
cd "$root"
sha256sum --check --strict "$src/evidence/source.sha256" "$src/evidence/predecessors.sha256"
