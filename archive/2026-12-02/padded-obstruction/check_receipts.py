"""Fail closed on missing, duplicate or nonstandard Lean axiom receipts."""
import re
import sys
from pathlib import Path

if len(sys.argv) != 3:
    raise SystemExit('usage: check_receipts.py AUDIT_SOURCE LOG')
audit, log = (Path(p).read_text() for p in sys.argv[1:])
expected = re.findall(r'^#print axioms (\S+)\s*$', audit, re.M)
if not expected or len(expected) != len(set(expected)):
    raise SystemExit('empty or duplicate endpoint specification')
if re.search(r'sorryAx|uses [\'\"]sorry[\'\"]|error:', log):
    raise SystemExit('unproved or failed declaration')
rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log, re.S)
rows += [(n, '') for n in re.findall(r"'([^']+)' does not depend on any axioms", log)]
if sorted(n for n, _ in rows) != sorted(expected):
    raise SystemExit('endpoint coverage mismatch')
for name, axioms in rows:
    if set(a.strip() for a in axioms.split(',') if a.strip()) - {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit('nonstandard axioms in ' + name)
print('VERIFIED_ENDPOINT_RECEIPTS',len(expected))
