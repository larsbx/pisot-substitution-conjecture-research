#!/usr/bin/env bash
# Isolated finite-algebra replay. This does NOT build the geometric archive.
# The user must supply the pinned Mathlib workspace with its imported
# dependencies already built (or restored from the matching official cache).
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
project=$(cd "${1:?pinned PscVerif workspace}" && pwd -P)
mkdir -p "${2:?fresh output directory}"
out=$(cd "$2" && pwd -P)
mkdir "$out/pure" "$out/pure/PscVerif"
spectrum="$root/archive/2026-12-07/c4-stack-spectrum"
graded="$root/archive/2026-12-07/c4-graded-paths"
declare -a modules=(C4SpectralAlgebra C4TensorSpectrum C4SpectrumControls
  C4CollaredSpectrum C4StrictDefectWall C4LiftTower C4TruncatedTop
  C4TensorAction C4WordOperators C4WordLift)
git -C "$root" rev-parse HEAD HEAD^{tree} > "$out/revision.txt"
sha256sum "$spectrum"/*.lean "$graded"/*.lean "$project/lean-toolchain"   "$project/lake-manifest.json" "$project/PscVerif/PeriodicPartnerStackWordRigidity.lean"   "$project/PscVerif/PeriodicPartnerGradedLift.lean" > "$out/sources.sha256"
for m in "${modules[@]}"; do
  case "$m" in
    C4SpectralAlgebra|C4TensorSpectrum|C4SpectrumControls) src="$spectrum";;
    *) src="$graded";;
  esac
  cp "$src/$m.lean" "$out/pure/$m.lean"
  cmp "$src/$m.lean" "$out/pure/$m.lean"
done
# Verbatim algebraic declarations of the actual pinned predecessor;
# remove only the hull-specific import and the one hull-only theorem.
python3 - "$project" "$out/pure" <<'PY'
from pathlib import Path
import sys
src=Path(sys.argv[1])/"PscVerif"
out=Path(sys.argv[2])/"PscVerif"
s=(src/"PeriodicPartnerStackWordRigidity.lean").read_text()
old="import PscVerif.PeriodicPartnerEvenTails\n"
assert s.count(old)==1
s=s.replace(old,"import C4SpectralAlgebra\n",1)
a=s.index("/-- Two common vertices on opposite sides")
b=s.index("/-- Equal physical length labels fail")
assert a<b
(out/"PeriodicPartnerStackWordRigidity.lean").write_text(s[:a]+s[b:])
f=src/"PeriodicPartnerGradedLift.lean"
(out/f.name).write_bytes(f.read_bytes())
assert (out/f.name).read_bytes()==f.read_bytes()
PY
sha256sum "$out/pure/PscVerif/"*.lean > "$out/isolated-prerequisites.sha256"
cp "$spectrum/AuditC4TensorPure.lean" "$out/pure/"
cp "$spectrum/AuditC4SpectrumControls.lean" "$out/pure/"
for m in C4CollaredSpectrum C4StrictDefectWall C4LiftTower C4TruncatedTop   C4TensorAction C4WordOperators C4WordLift; do cp "$graded/Audit$m.lean" "$out/pure/"; done
cd "$project"
lake --no-cache env lean --version > "$out/lean-version.txt"
lake --no-cache env bash -c '
  set -euo pipefail
  out=$1; shift
  export LEAN_PATH="$out/pure:$LEAN_PATH"
  cd "$out/pure"
  compile() { lean -j 1 -o "$1.olean" "$1.lean" 2>&1 | tee "$out/$(basename "$1").log"; }
  compile C4SpectralAlgebra
  compile C4TensorSpectrum
  compile PscVerif/PeriodicPartnerStackWordRigidity
  compile PscVerif/PeriodicPartnerGradedLift
  for m in "$@"; do compile "$m"; done
  for f in Audit*.lean; do
    lean -j 1 "$f" 2>&1 | tee "$out/${f%.lean}.log"
  done
' _ "$out" C4SpectrumControls C4CollaredSpectrum C4StrictDefectWall   C4LiftTower C4TruncatedTop C4TensorAction C4WordOperators C4WordLift
if grep -E 'sorryAx|uses .sorry.|error:' "$out"/*.log; then exit 1; fi
total=0
for a in "$out/pure"/Audit*.lean; do
  n=$(grep -c '^#print axioms ' "$a")
  name=$(basename "$a" .lean)
  python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py"     "$a" "$out/$name.log" | tee "$out/$name.receipts"
  grep -Fqx "VERIFIED_ENDPOINT_RECEIPTS $n" "$out/$name.receipts"
  total=$((total+n))
done
echo "VERIFIED_PURE_ENDPOINT_RECEIPTS $total" | tee "$out/receipt-count.txt"
for m in "${modules[@]}"; do
  case "$m" in
    C4SpectralAlgebra|C4TensorSpectrum|C4SpectrumControls) src="$spectrum";;
    *) src="$graded";;
  esac
  cmp "$src/$m.lean" "$out/pure/$m.lean"
done
sha256sum --check --strict "$out/sources.sha256"
sha256sum --check --strict "$out/isolated-prerequisites.sha256"
