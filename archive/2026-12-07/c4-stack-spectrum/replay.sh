#!/usr/bin/env bash
# Fail-closed full source replay; use a clean, pinned, sufficiently provisioned
# PscVerif project. No unverified local objects are accepted for the new files.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
src="$root/archive/2026-12-07/c4-stack-spectrum"
project=$(cd "${1:?pinned PscVerif workspace}" && pwd -P)
mkdir -p "${2:?fresh output directory}"
out=$(cd "$2" && pwd -P)
mkdir "$out/new"
git -C "$root" rev-parse HEAD HEAD^{tree} > "$out/revision.txt"
sha256sum "$src"/*.lean "$src/replay.sh" > "$out/source.sha256"
bash "$root/archive/2026-12-07/c4-stack-bonding/replay.sh" "$project" "$out/base"
grep -Fqx 'VERIFIED_ENDPOINT_RECEIPTS 47' "$out/base/receipt-count.txt"
grep -Fqx 'VERIFIED_ENDPOINT_RECEIPTS 395' "$out/base/c4/receipt-count.txt"
grep -Fqx 'VERIFIED_ENDPOINT_RECEIPTS 63' "$out/base/h4/receipt-count.txt"
grep -Fqx 'VERIFIED_ENDPOINT_RECEIPTS 116' "$out/base/h4/base/receipt-count.txt"
modules=(C4SpectralAlgebra C4SpectrumCore C4ActualStackSpectrum C4TensorSpectrum C4StackSpectralExclusion C4SpectrumControls)
for m in "${modules[@]}" AuditC4StackSpectralExclusion; do
  cp "$src/$m.lean" "$out/new/$m.lean"
  cmp "$src/$m.lean" "$out/new/$m.lean"
done
cd "$project"
lake --no-cache env lean --version > "$out/lean-version.txt"
lake --no-cache build PscVerif.BargeDiamondRelative PscVerif.PeriodicPartnerSpectral \
  Mathlib.LinearAlgebra.Charpoly.ToMatrix Mathlib.LinearAlgebra.Eigenspace.Charpoly \
  Mathlib.RingTheory.Norm.Transitivity Mathlib.LinearAlgebra.Matrix.Kronecker \
  Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs Mathlib.FieldTheory.SplittingField.Construction \
  > "$out/prerequisites.log" 2>&1
lake --no-cache env bash -c '
  set -euo pipefail
  out=$1; shift
  export LEAN_PATH="$out/new:$out/base/new:$out/base/c4/new:$out/base/h4/new:$out/base/h4/base/candidate:$LEAN_PATH"
  cd "$out/new"
  for m in "$@"; do lean -j 1 -o "$m.olean" "$m.lean" 2>&1 | tee "$out/$m.log"; done
  lean -j 1 AuditC4StackSpectralExclusion.lean 2>&1 | tee "$out/axioms.log"
' _ "$out" "${modules[@]}"
if grep -E 'sorryAx|uses .sorry.|error:' "$out"/*.log; then exit 1; fi
python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py" \
  "$src/AuditC4StackSpectralExclusion.lean" "$out/axioms.log" | tee "$out/receipt-count.txt"
count=$(grep -c '^#print axioms ' "$src/AuditC4StackSpectralExclusion.lean")
grep -Fqx "VERIFIED_ENDPOINT_RECEIPTS $count" "$out/receipt-count.txt"
for m in "${modules[@]}" AuditC4StackSpectralExclusion; do
  cmp "$src/$m.lean" "$out/new/$m.lean"
done
sha256sum --check --strict "$out/source.sha256"
