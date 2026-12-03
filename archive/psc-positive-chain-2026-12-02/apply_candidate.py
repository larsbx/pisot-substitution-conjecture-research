"""Apply only against the pinned source blob, in a local repository checkout."""
import hashlib
from pathlib import Path
import sys
root=Path(sys.argv[1])
p=root/'proof/PscVerif/PscVerif/BHNineDeficitSelection.lean'
raw=p.read_bytes()
assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='d81d925dbc89b2c291d7572b29a57cbace6e20b4','source blob mismatch: reconcile manually'
end='end Psc.BHNineDeficitSelection'
s=raw.decode();assert s.count(end)==1
append=(Path(__file__).parent/'BHPositiveChainAppend.lean').read_text()
p.write_text(s.replace(end,append+'\n\n'+end))
print(p)
