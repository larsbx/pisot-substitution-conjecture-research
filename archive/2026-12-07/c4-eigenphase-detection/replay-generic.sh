#!/usr/bin/env bash
# Fail-closed fresh Lean replay of the general eigenphase theorem.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
project=$(cd "${1:?pinned PscVerif dependency workspace}" && pwd -P)
mkdir -p "${2:?fresh output directory}"
out=$(cd "$2" && pwd -P)
src="$root/archive/2026-12-07/c4-eigenphase-detection"
mkdir "$out/new"
git -C "$root" rev-parse HEAD HEAD^{tree} > "$out/revision.txt"
git -C "$root" status --porcelain > "$out/source-status.txt"
modules=(C4PhaseDetection AuditC4PhaseDetection)
for m in "${modules[@]}"; do
  cp "$src/$m.lean" "$out/new/"
  cmp "$src/$m.lean" "$out/new/$m.lean"
done
sha256sum "$src"/{C4PhaseDetection,AuditC4PhaseDetection}.lean "$src/replay-generic.sh" > "$out/source.sha256"
cd "$project"
lake --no-cache env lean --version > "$out/lean-version.txt"
grep -Fq "version 4.34.0-rc2" "$out/lean-version.txt"
grep -Fq "commit 6a10ac8c22beadecabdbb0919c2b50214762f91d" "$out/lean-version.txt"
# The project must already be pinned to the repository's exact Lean release
# and Mathlib revision. The named Mathlib targets are generic and independent
# of all PSC hypotheses and historical candidate oleans.
lake --no-cache build Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus Mathlib.Analysis.SpecificLimits.Basic Mathlib.MeasureTheory.Function.L2Space Mathlib.MeasureTheory.Function.LpSpace.Indicator Mathlib.MeasureTheory.Measure.OpenPos Mathlib.Topology.UniformSpace.Compact Mathlib.Analysis.InnerProductSpace.LinearMap Mathlib.Analysis.SpecialFunctions.Complex.Circle Mathlib.Analysis.Convex.Contractible Mathlib.Topology.Covering.AddCircle Mathlib.Topology.Homotopy.Lifting Mathlib.Topology.Instances.RealVectorSpace Mathlib.Analysis.Convex.Integral Mathlib.Analysis.InnerProductSpace.Spectrum Mathlib.Analysis.InnerProductSpace.JointEigenspace Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap Mathlib.Tactic.Module > "$out/prerequisites.log" 2>&1
git -C "$project/.lake/packages/mathlib" rev-parse HEAD > "$out/mathlib-revision.txt"
grep -Fqx "4edb0dbaa3b3cf729d86d1e2f035474d5ae2ac09" "$out/mathlib-revision.txt"
lake --no-cache env bash -c '
  set -euo pipefail
  out=$1
  export LEAN_PATH="$out/new:$LEAN_PATH"
  cd "$out/new"
  # Preserve exact proof bytes. Append audit only after the original source.
  { cat C4PhaseDetection.lean; printf "\n"; tail -n +2 AuditC4PhaseDetection.lean; } > WithAudit.lean
  cmp -n "$(wc -c < C4PhaseDetection.lean)" C4PhaseDetection.lean WithAudit.lean
  # Lean declarations do not depend on the output filename. Compile under
  # the source module name for use by the source-bound consumer.
  mv WithAudit.lean C4PhaseDetection.lean
  lean -o C4PhaseDetection.olean C4PhaseDetection.lean 2>&1 | tee "$out/detection.log"
' _ "$out"
if grep -Eq 'sorryAx|uses .sorry.|error:' "$out/detection.log"; then exit 1; fi
python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py" "$src/AuditC4PhaseDetection.lean" "$out/detection.log" | tee "$out/receipt-count.txt"
COUNT=$(grep -c '^#print axioms' "$src/AuditC4PhaseDetection.lean")
grep -Fqx "VERIFIED_ENDPOINT_RECEIPTS $COUNT" "$out/receipt-count.txt"
sha256sum --check --strict "$out/source.sha256"
