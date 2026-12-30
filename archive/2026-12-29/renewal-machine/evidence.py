"""Cross-check both original production artifacts before consuming a single stream."""
import hashlib
import json
from pathlib import Path
import gzip
import subprocess
import sys
from zipfile import ZipFile

here = Path(__file__).resolve().parent
observed = here.parent/'observed'
source = 'aad7810296e9e535cdb97e72386c8ba4a90f3884'
tree = '1c0a40e276c4efa06678a9bbdaad733cb5725c19'
digests = {
    'receipts.zip': '8184c46bf9c0b8b968c9852de8f976a00ad6399e245538050f876b2208145b2e',
    'ordered.zip': '26c5d04946e1f23fb79a02c441b9f512ec8d492c63612c115608d7eab9332ca1',
}
def check(p, message):
    if not p:
        raise ValueError(message)

def verify():
    for name, expected in digests.items():
        check(hashlib.sha256((observed/name).read_bytes()).hexdigest() == expected, name)
    with ZipFile(observed/'receipts.zip') as full, ZipFile(observed/'ordered.zip') as other:
        for k in ['revision.txt', 'revision-after.txt']:
            check(full.read(k).decode().splitlines() == [source,tree], k)
        check(other.read('renewal-cap.jsonl') == b'', 'nonempty refusal')
        entries = {Path(path).name:sha for sha,path in
                   (line.split() for line in full.read('raw-sha256.txt').decode().splitlines())}
        check(set(entries) == {n+'.jsonl' for n in ('01_02_0','0_1_2','1_0112_001','01_22_100')}, 'manifest')
        for f,sha in entries.items():
            raw = gzip.decompress(full.read(f+'.gz'))
            check(raw == gzip.decompress(other.read('renewal-'+f+'.gz')), 'run mismatch '+f)
            check(hashlib.sha256(raw).hexdigest() == sha, 'digest '+f)
            check(json.loads(raw[:raw.index(b'\n')])['source_revision'] == source, 'revision '+f)
            print('MATCH', f, len(raw), sha, flush=True)
            out = observed/f
            out.write_bytes(raw)
            del raw
            subprocess.run([sys.executable,sys.argv[1],str(out),'--source',source,
                            '--sigma',out.stem.replace('_','/')], check=True)

if __name__ == '__main__':
    verify()
