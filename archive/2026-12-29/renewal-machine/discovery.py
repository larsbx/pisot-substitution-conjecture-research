"""Lossless ordered projection of the FIFO fields from checked raw records."""
import json
from pathlib import Path
import sys
root = Path(sys.argv[1])
code = Path('Canonical.lean').read_text()
part = code[code.index('structure Stamp'):code.index('def stamps')]
assert part.count('def rebuild') == 1
Path('DiscoveryBase.lean').write_text('import Std\nnamespace Psc.SerializedRenewal\n'+part+'end Psc.SerializedRenewal\n')
for name in ('01_02_0','0_1_2','1_0112_001','01_22_100'):
    rows, stamps, ids = [], [], []
    with (root/(name+'.jsonl')).open('rb') as f:
        starts = json.loads(next(f))['roots']
        for line in f:
            r = json.loads(line)
            if r['record']=='state':
                if r['id'] != len(rows):
                    raise ValueError('out of order state')
                rows.append([])
                ids.append(r['normalized_id'])
                stamps.append([r[k] for k in ('discovery_parent','discovery_ordinal','seed','discovery_depth')])
            elif r['record']=='edge':
                if r['parent']!=len(rows)-1 or r['ordinal']!=len(rows[-1]):
                    raise ValueError('owner or ordinal mismatch')
                rows[-1].append(r['child'])
            elif r['record']=='summary':
                if r['ordered_state_count']!=len(rows) or r['edge_count']!=sum(map(len,rows)):
                    raise ValueError('truncation')
    (root/(name+'.fifo')).write_text(json.dumps(dict(roots=starts,edges=rows,stamps=stamps),separators=(',',':')))

    # Preserve each occurrence and require agreement of the two orientations.
    norm = []
    for i, row in zip(ids,rows):
        if not all(0 <= child < len(ids) for child in row):
            raise ValueError('child index')
        targets = [ids[child] for child in row]
        if i == len(norm):
            norm.append(targets)
        elif not (0 <= i < len(norm) and norm[i] == targets):
            raise ValueError('normalized child order differs')
    (root/(name+'.adj')).write_text(''.join((' '.join(map(str,row)) or '-')+'\n' for row in norm))
