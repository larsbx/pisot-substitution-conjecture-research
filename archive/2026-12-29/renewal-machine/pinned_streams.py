"""Check compiled output against the four immutable #740 raw digests."""
import hashlib
import json
from pathlib import Path
import re
import sys
from evidence import check, source

PINS = {
    '01_02_0': 'eb98cae78ea384b0423cb0736272c01bb315808e6ac4f2c0df43fb46d62289d7',
    '0_1_2': '4b6437650738d2224d002bcd06be59e9a8f6aa689044096fb06bdc1d19f61c73',
    '1_0112_001': '25e2bf09e1326a05bb066853ece98dff94aeacb03ff9f437398747e56bef7f29',
    '01_22_100': '45d981cf9786e712b7453576c564b8ff1bcdf4078c51b7fefad1fe74cb68be1e',
}

def verify(path, revision, expected):
    check(re.fullmatch('[0-9a-f]{40}', revision), 'bad revision')
    with path.open('rb') as f:
        header = f.readline()
        marker = ('"source_revision":"'+revision+'"').encode()
        check(header.count(marker) == 1 and json.loads(header)['source_revision'] == revision,
              'wrong producing revision')
        original = hashlib.sha256(header)
        historical = hashlib.sha256(header.replace(marker, ('"source_revision":"'+source+'"').encode()))
        for chunk in iter(lambda: f.read(1048576), b''):
            original.update(chunk)
            historical.update(chunk)
    check(historical.hexdigest() == expected, 'non-revision bytes changed in '+path.name)
    return original.hexdigest()

if __name__ == '__main__':
    for name, expected in PINS.items():
        path = Path(sys.argv[1])/(name+'.jsonl')
        print(verify(path,sys.argv[2],expected), path.name)
