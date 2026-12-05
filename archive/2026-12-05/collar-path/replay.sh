#!/usr/bin/env bash
set -euo pipefail
root="$(git rev-parse --show-toplevel)"
source="$root/archive/2026-12-05/collar-path"
receipts="${1:-$(mktemp -d)}"
mkdir -p "$receipts"
receipts="$(cd "$receipts" && pwd)"
fresh="$(mktemp -d)"
trap 'rm -rf "$fresh"' EXIT
cd "$root"
test -z "$(git status --porcelain)"
git rev-parse HEAD HEAD^{tree} > "$receipts/revision.txt"
sha256sum "$source/"*.lean "$source/check_collar_path.py" "$source/collar-path.expected.txt" > "$receipts/source.sha256"
python3 tools/make_proof_bank.py --check --prepare-audit-workspace "$fresh/proof/PscVerif"
cd "$fresh/proof/PscVerif"
for name in ${!LEAN_@} ${!LAKE_@} ${!MATHLIB_CACHE_@}; do unset "$name"; done
export LAKE_CONFIG="" LAKE_CACHE_DIR="" LAKE_ARTIFACT_CACHE=false LAKE_RESTORE_ARTIFACTS=false
export MATHLIB_CACHE_DIR="$fresh/cache"
export MATHLIB_CACHE_GET_URL="https://cache.mathlib.org/mathlib4-master"
pin="$(cat lean-toolchain)"
release="${pin#leanprover/lean4:v}"
[[ "$(elan run "$pin" lean --version)" == "Lean (version $release,"* ]]
[[ "$(elan run "$pin" lake --version)" == *"(Lean version $release)" ]]
elan run "$pin" lake --no-cache env true
python3 - "$root" "$fresh" <<'PY'
import pathlib,sys
sys.path.insert(0,str(pathlib.Path(sys.argv[1])/"tools"))
from make_proof_bank import check_pins
check_pins(pathlib.Path(sys.argv[2]), require_packages=True)
PY
# Dedicated research-candidate gate; do not modify scoped proof-bank cache rules.
RAYON_NUM_THREADS=2 elan run "$pin" lake --no-cache exe cache get
elan run "$pin" lake --no-cache build PscVerif.PeriodicPartnerLocalHausdorff PscVerif.PeriodicPartnerHullLeft PscVerif.PeriodicPartnerHullPatches PscVerif.BargeDiamondPresentation PscVerif.BargeDiamondRelative
for module in CollarProjectionDraft CellularPathDraft AuditCollarPath; do
  cp "$source/$module.lean" .
  cmp "$source/$module.lean" "$module.lean"
done
for module in CollarProjectionDraft CellularPathDraft; do
  elan run "$pin" lake --no-cache env bash -c 'export LEAN_PATH="$PWD:$LEAN_PATH"; lean -o "$1.olean" "$1.lean"' _ "$module" 2>&1 | tee "$receipts/$module.log"
done
elan run "$pin" lake --no-cache env bash -c 'export LEAN_PATH="$PWD:$LEAN_PATH"; lean AuditCollarPath.lean' 2>&1 | tee "$receipts/axioms.log"
python3 "$root/archive/2026-12-02/padded-obstruction/check_receipts.py" AuditCollarPath.lean "$receipts/axioms.log"
python3 "$source/check_collar_path.py" | tee "$receipts/exact-replay.txt" | diff -u "$source/collar-path.expected.txt" -
cd "$root"
test -z "$(git status --porcelain)"
