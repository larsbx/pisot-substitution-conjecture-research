#!/usr/bin/env bash
# Replay exact archived H4 sources in a fresh candidate directory, using an
# already-built, pinned PscVerif dependency workspace. No generated proof-bank
# registration or source mutation is performed.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
project=$(cd "${1:?pinned PscVerif workspace}" && pwd -P)
mkdir -p "${2:?fresh receipt output directory}"
out=$(cd "$2" && pwd -P)
source="$root/archive/2026-12-05/h4-topology"
foundation="$root/archive/2026-12-02/h4-foundation"
collar="$root/archive/2026-12-05/collar-path"
# Refuse accidental reuse of compiled candidate objects.
fresh="$out/candidate"
mkdir "$fresh"
modules=(H4StationaryTopology H4CollarHull H4GraphRealization H4StandardGraph
  H4CechDegreeOne H4CechContinuity H4CechHomotopy H4CellularGeometry
  H4InflatedCells H4Binding H4Subdivision H4NerveGraph H4OpenStars
  H4StarRefinement H4FiniteStage H4CollarInterop H4Controls)
collar_modules=(CollarProjectionDraft CellularPathDraft)
git -C "$root" rev-parse HEAD HEAD^{tree} > "$out/base-or-head.txt"
git -C "$root" status --porcelain > "$out/source-status.txt"
sha256sum "$foundation"/BargeDiamond{InverseLimit,CollarSeparation}.lean \
  "$collar"/{CollarProjectionDraft,CellularPathDraft,AuditCollarPath}.lean \
  "$source"/*.lean "$source/replay_lean.sh" \
  "$root/archive/2026-12-02/padded-obstruction/check_receipts.py" > "$out/source.sha256"
for name in BargeDiamondInverseLimit BargeDiamondCollarSeparation; do
  cp "$foundation/$name.lean" "$fresh/"
  cmp "$foundation/$name.lean" "$fresh/$name.lean"
done
for name in "${modules[@]}" AuditH4; do
  cp "$source/$name.lean" "$fresh/"
  cmp "$source/$name.lean" "$fresh/$name.lean"
done
for name in "${collar_modules[@]}" AuditCollarPath; do
  cp "$collar/$name.lean" "$fresh/"
  cmp "$collar/$name.lean" "$fresh/$name.lean"
done
cd "$project"
pin=$(<lean-toolchain)
release=${pin#leanprover/lean4:v}
lake --no-cache env lean --version | tee "$out/lean-version.txt"
test "$(<"$out/lean-version.txt")" = "$(lake --no-cache env lean --version)"
grep -Fq "Lean (version $release," "$out/lean-version.txt"
lake --no-cache env bash -c '
  set -euo pipefail
  fresh=$1
  out=$2
  shift 2
  export LEAN_PATH="$LEAN_PATH:$fresh"
  cd "$fresh"
  for module in "$@"; do
    lean -o "$module.olean" "$module.lean" 2>&1 | tee "$out/$module.log"
  done
  lean AuditH4.lean 2>&1 | tee "$out/axioms.log"
  lean AuditCollarPath.lean 2>&1 | tee "$out/collar-axioms.log"
' _ "$fresh" "$out" BargeDiamondInverseLimit BargeDiamondCollarSeparation "${collar_modules[@]}" "${modules[@]}"
if grep -E 'sorryAx|uses .sorry.|error:' "$out"/*.log; then
  echo 'unproved or failed declaration in candidate compilation' >&2
  exit 1
fi
python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py" \
  "$source/AuditH4.lean" "$out/axioms.log" | tee "$out/receipt-count.txt"
python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py" \
  "$collar/AuditCollarPath.lean" "$out/collar-axioms.log" | tee "$out/collar-receipt-count.txt"
grep -Fqx 'VERIFIED_ENDPOINT_RECEIPTS 116' "$out/receipt-count.txt"
grep -Fqx 'VERIFIED_ENDPOINT_RECEIPTS 30' "$out/collar-receipt-count.txt"
for name in BargeDiamondInverseLimit BargeDiamondCollarSeparation; do
  cmp "$foundation/$name.lean" "$fresh/$name.lean"
done
for name in "${modules[@]}" AuditH4; do
  cmp "$source/$name.lean" "$fresh/$name.lean"
done
for name in "${collar_modules[@]}" AuditCollarPath; do
  cmp "$collar/$name.lean" "$fresh/$name.lean"
done
sha256sum --check --strict "$out/source.sha256"
