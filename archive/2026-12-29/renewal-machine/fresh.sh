#!/usr/bin/env bash
# Retain one standalone executable, its revision and the exact raw stdout.
set -euo pipefail
script=$(cd "$(dirname "$0")" && pwd)
checkout=$(git rev-parse --show-toplevel)
rev=$(git rev-parse HEAD)
reference=$1
if [[ "$reference" != --pinned ]]; then reference=$(realpath "$reference"); fi
mkdir "$2"
out=$(realpath "$2")
cd "$checkout/kernel"
test -z "$(git status --porcelain --untracked-files=normal)"
git rev-parse HEAD HEAD^{tree} > "$out/revision.txt"
pixi run --locked mojo --version | tee "$out/compiler.txt"
pixi run --locked mojo build -I . renewal_certificate.mojo -o "$out/producer"
sha256sum pixi.lock > "$out/lock.sha256"
pixi run --locked mojo run -I . tests/test_renewal_machine.mojo | tee "$out/limits.log"
pixi run --locked mojo run -I . tests/test_renewal_certificate.mojo | tee "$out/controls.log"
for sigma in 01/02/0 0/1/2 1/0112/001 01/22/100; do
  name=${sigma//\//_}
  "$out/producer" "$sigma" "$rev" > "$out/$name.jsonl"
  python3 ../oracles/python/renewal_certificate.py "$out/$name.jsonl" --sigma "$sigma" --source "$rev" | tee "$out/$name.summary"
done
"$out/producer" 1/0112/001 "$rev" 69 53 5764 > "$out/exact.jsonl"
python3 ../oracles/python/renewal_certificate.py "$out/exact.jsonl" --sigma 1/0112/001 --source "$rev" > "$out/exact.summary"
for caps in '68 53 5764' '69 52 5764' '69 53 5763' '69 53 211' '100000000 53 5764'; do
  read -r states length expansion <<< "$caps"
  key="$states-$length-$expansion"
  status=0
  "$out/producer" 1/0112/001 "$rev" "$states" "$length" "$expansion" > "$out/$key.stdout" 2> "$out/$key.stderr" || status=$?
  test "$status" -gt 0 && test "$status" -lt 128 || exit 1
  test ! -s "$out/$key.stdout"
  case "$key" in
    68-*|69-52-*) reason='balanced-pair carrier budget exhausted' ;;
    69-53-5763) reason='ordered row replay budget exhausted' ;;
    69-53-211) reason='single-expansion budget refused' ;;
    *) reason='invalid positive budget' ;;
  esac
  grep -Fq "$reason" "$out/$key.stderr"
  printf 'REFUSE %s exit=%s %s\n' "$key" "$status" "$reason" | tee -a "$out/refusals.log"
done
test "$(git rev-parse HEAD)" = "$rev"
test -z "$(git status --porcelain --untracked-files=normal)"
if [[ "$reference" != --pinned ]]; then
  python3 "$script/compare_producer.py" "$reference" "$out" "$rev"
fi
python3 "$script/pinned_streams.py" "$out" "$rev" | tee "$out/streams.sha256"
(cd "$out"; sha256sum producer > binary.sha256; sha256sum -c streams.sha256)
