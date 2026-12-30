#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp *.lean oracle.py audit.py "$tmp/"
for file in K{1..4}.lean k{1..4}.json; do
  test -f "$file"
done
base=$PWD
cd "$tmp"
export LEAN_PATH="$tmp"
lean --version
python3 oracle.py
for file in K{1..4}.lean k{1..4}.json; do
  cmp "$file" "$base/$file"
done
for mod in Family Proof Literal Bridge Words K4 K3 K2 K1 Controls Result Signs Geometry Exact Witness; do
  echo "Compiling $mod"
  lean -j1 -s 65536 -o "$mod.olean" "$mod.lean"
done
python3 audit.py
