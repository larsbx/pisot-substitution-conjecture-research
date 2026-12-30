"""Test revision binding and byte-exact payload sensitivity on genuine records."""
from pathlib import Path
import tempfile
import gzip
from zipfile import ZipFile
from compare_producer import compare, source, check
import sys

d = Path(sys.argv[1])
with tempfile.TemporaryDirectory() as temp, ZipFile(d/'ordered.zip') as arc:
    for name in ('01_02_0','0_1_2','1_0112_001','01_22_100'):
        f = name+'.jsonl'
        g = Path(temp)/f
        g.write_bytes(gzip.decompress(arc.read('renewal-'+f+'.gz')))
        print('MATCH',f,compare(d/f,g,source))
    f = d/'01_02_0.jsonl'
    b = f.read_bytes()
    for case,content,rev in [('revision',b,'0'*40),('truncation',b[:-1],source),
                             ('extra',b+b'\n',source),('cap',b.replace(b'20000',b'20001',1),source),
                             ('child',b.replace(b'"child":6',b'"child":7',1),source)]:
        g.write_bytes(content)
        try:
            compare(f,g,rev)
        except ValueError as exc:
            print('REFUSE',case,exc)
        else:
            raise ValueError('accepted '+case)
