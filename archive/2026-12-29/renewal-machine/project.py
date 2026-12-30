"""Extract literal +1 words only. No normalization, discovery or inferred rows."""
import json
from pathlib import Path
d = Path(__file__).resolve().parent.parent / 'observed'
for name in ['01_02_0','0_1_2','1_0112_001','01_22_100']:
    with (d/(name+'.jsonl')).open('rb') as inp, (d/(name+'.words')).open('w') as out:
        h = json.loads(next(inp))
        assert (h['normalized_state_cap'], h['state_length_cap']) == (20000, 100000)
        for line in inp:
            if line.startswith(b'{"record":"state"'):
                r = json.loads(line)
                if r['orientation'] == 1:
                    out.write('/'.join(''.join(map(str,r[k])) for k in ['top','bottom'])+'\n')
