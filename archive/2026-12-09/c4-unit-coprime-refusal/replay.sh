#!/usr/bin/env bash
# Fresh replay: #702's two Mathlib-only spectral modules, byte-checked, then the refusal and its audit.
#   bash archive/2026-12-09/c4-unit-coprime-refusal/replay.sh PINNED_PSCVERIF_PROJECT NEW_EMPTY_OUTPUT
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P); root=$(cd "$here/../../.." && pwd -P)
project=$(cd "${1:?pinned PscVerif project}" && pwd -P)
mkdir -p "${2:?new empty output directory}"; out=$(cd "$2" && pwd -P); test -z "$(ls -A "$out")"
spec="$root/archive/2026-12-07/c4-stack-spectrum"
for m in C4SpectralAlgebra C4TensorSpectrum; do cp "$spec/$m.lean" "$out/"; cmp "$spec/$m.lean" "$out/$m.lean"; done
cp "$here/C4UnitCoprimeRefusal.lean" "$here/AuditC4UnitCoprimeRefusal.lean" "$out/"
cd "$project"
lake env bash -c 'set -euo pipefail; cd "$1"; export LEAN_PATH="$LEAN_PATH:$1"
  for m in C4SpectralAlgebra C4TensorSpectrum C4UnitCoprimeRefusal; do
    lean -o "$m.olean" "$m.lean" > "$m.log" 2>&1; echo "$m LEAN_EXIT 0" >> lean-exits.txt; done
  lean AuditC4UnitCoprimeRefusal.lean > audit.log 2>&1' _ "$out"
if grep -E "error|sorry" "$out/C4UnitCoprimeRefusal.log" "$out/audit.log"; then exit 1; fi
test -z "$(cat "$out/C4UnitCoprimeRefusal.log")"   # no warnings in the new module
test "$(grep -c "depends on axioms" "$out/audit.log")" = 9
! grep -v "depends on axioms: \[propext\(, Classical.choice, Quot.sound\)\?\]" "$out/audit.log"
echo "VERIFIED_REFUSAL_RECEIPTS 9"
