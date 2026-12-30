"""Compare a subsequent compiled run without rewriting either source stream."""
import hashlib
from pathlib import Path
import json
import re
import sys
from evidence import source, check

def compare(baseline, candidate, revision):
    check(re.fullmatch('[0-9a-f]{40}',revision), 'invalid revision')
    with baseline.open('rb') as left, candidate.open('rb') as right:
        h, k = left.readline(), right.readline()
        check(json.loads(h)['source_revision'] == source, 'unexpected reference source')
        check(json.loads(k)['source_revision'] == revision, 'unexpected candidate source')
        marker = ('"source_revision":"'+source+'"').encode()
        check(h.count(marker) == 1, 'noncanonical reference header')
        check(h.replace(marker, ('"source_revision":"'+revision+'"').encode()) == k, 'header drift')
        digest = hashlib.sha256(k)
        while True:
            chunk = left.read(1024*1024)
            check(chunk == right.read(1024*1024), 'payload drift')
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()

if __name__ == '__main__':
    base, run, rev = sys.argv[1:]
    for name in ('01_02_0','0_1_2','1_0112_001','01_22_100'):
        f = name+'.jsonl'
        print('MATCH', f, compare(Path(base)/f,Path(run)/f,rev))
