#!/usr/bin/env bash
# Use a clean pinned PscVerif dependency project with the exact repository sources.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
project=$(cd "${1:?pinned PscVerif workspace}" && pwd -P)
mkdir -p "${2:?fresh output directory}"
out=$(cd "$2" && pwd -P)
src="$root/archive/2026-12-06/c4-twin-transport"
mkdir "$out/new"
git -C "$root" rev-parse HEAD HEAD^{tree} > "$out/revision.txt"
git -C "$root" status --porcelain > "$out/source-status.txt"
h4src="$root/archive/2026-12-05/h4-topology"
foundation="$root/archive/2026-12-02/h4-foundation"
sha256sum "$src"/*.lean "$src/replay.sh" "$foundation/BargeDiamondInverseLimit.lean" \
  "$h4src/H4StationaryTopology.lean" "$h4src/H4CechDegreeOne.lean" "$h4src/H4CollarHull.lean" "$h4src/H4GraphRealization.lean" \
  "$foundation/BargeDiamondCollarSeparation.lean" > "$out/source.sha256"
cp "$foundation/BargeDiamondInverseLimit.lean" "$foundation/BargeDiamondCollarSeparation.lean" "$out/new/"
cp "$h4src/H4StationaryTopology.lean" "$h4src/H4CechDegreeOne.lean" "$h4src/H4CollarHull.lean" "$h4src/H4GraphRealization.lean" "$out/new/"
cmp "$foundation/BargeDiamondInverseLimit.lean" "$out/new/BargeDiamondInverseLimit.lean"
cmp "$foundation/BargeDiamondCollarSeparation.lean" "$out/new/BargeDiamondCollarSeparation.lean"
for m in H4StationaryTopology H4CechDegreeOne H4CollarHull H4GraphRealization; do cmp "$h4src/$m.lean" "$out/new/$m.lean"; done
modules=(C4FibreGap C4ClosedFibre C4PartnerTransport C4RankTwoAnchor C4StableUniqueness C4LiftObstruction C4TwinControls C4UniformRecognition C4StackSeparation C4IntervalWords C4StackPathBinding C4EigenphaseSaturation C4PhaseClassRank C4HullRankWall C4NextControls C4PhaseGeometry C4BufferedOrientation C4AntiPhase C4ActualEigenphases C4CircleCharts C4CircleCocycle C4CircleClass C4CircleKernel C4ActualRankWall C4PhaseControls C4TwinAsymptotic C4CommonCutRecurrence C4CommonCutWords C4StrictCarrier C4TwinAssembly C4ReturnClasses C4EigenphaseFibre C4EigenphaseWall C4StackRelation C4StackCells C4LiteralStackPaths C4StackInflation C4StackSubstitution C4CollarStackLink C4CollarChainBound C4BoundedChainQuotient C4ChainFibreBinding C4StackInverseLimit C4LocalDensePeriods C4NoSmallDenseShift C4MeyerExactBridge C4PhaseDetectionBinding C4AffineCollarCharts C4AffineSegments C4AffineChains C4AffineSubdivision C4AffinePieces C4AffineGraph C4ActualAffineGraph C4StackLiftDescent C4CircleNaturality C4CircleRepresentation C4StackCechInjection)
for m in "${modules[@]}" AuditC4TwinTransport; do
  cp "$src/$m.lean" "$out/new/"
  cmp "$src/$m.lean" "$out/new/$m.lean"
done
cd "$project"
lake --no-cache env lean --version > "$out/lean-version.txt"
lake --no-cache build PscVerif.PeriodicPartnerRealizationFinite PscVerif.CoincidenceRankFoundations PscVerif.PeriodicPartnerHullPatches PscVerif.PeriodicPartnerGradedLift Mathlib.Topology.Separation.Connected Mathlib.Analysis.Normed.Group.AddCircle Mathlib.Topology.ContinuousMap.Algebra Mathlib.LinearAlgebra.FiniteDimensional.Lemmas PscVerif.BargeDiamondModel PscVerif.PeriodicPartnerLocalAction Mathlib.Topology.UrysohnsLemma Mathlib.Analysis.SpecialFunctions.Complex.Circle Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff Mathlib.LinearAlgebra.Matrix.Nondegenerate Mathlib.LinearAlgebra.Dimension.OrzechProperty PscVerif.StrictSystemCore Mathlib.Data.Set.Finite.List PscVerif.PeriodicPartnerHullTheoremR PscVerif.BargeDiamondConnected Mathlib.Topology.PartitionOfUnity > "$out/prerequisites.log" 2>&1
lake --no-cache env bash -c '
  set -euo pipefail
  out=$1; shift
  export LEAN_PATH="$LEAN_PATH:$out/new"
  cd "$out/new"
  for m in "$@"; do lean -o "$m.olean" "$m.lean" 2>&1 | tee "$out/$m.log"; done
  lean AuditC4TwinTransport.lean 2>&1 | tee "$out/axioms.log"
' _ "$out" BargeDiamondInverseLimit BargeDiamondCollarSeparation H4StationaryTopology H4CechDegreeOne H4CollarHull H4GraphRealization "${modules[@]}"
if grep -E "sorryAx|uses .sorry.|error:" "$out"/*.log; then exit 1; fi
python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py" "$src/AuditC4TwinTransport.lean" "$out/axioms.log" | tee "$out/receipt-count.txt"
COUNT=$(grep -c '^#print axioms' "$src/AuditC4TwinTransport.lean")
grep -Fqx "VERIFIED_ENDPOINT_RECEIPTS $COUNT" "$out/receipt-count.txt"
for m in "${modules[@]}" AuditC4TwinTransport; do cmp "$src/$m.lean" "$out/new/$m.lean"; done
cmp "$foundation/BargeDiamondInverseLimit.lean" "$out/new/BargeDiamondInverseLimit.lean"
cmp "$foundation/BargeDiamondCollarSeparation.lean" "$out/new/BargeDiamondCollarSeparation.lean"
for m in H4StationaryTopology H4CechDegreeOne H4CollarHull H4GraphRealization; do cmp "$h4src/$m.lean" "$out/new/$m.lean"; done
sha256sum --check --strict "$out/source.sha256"
