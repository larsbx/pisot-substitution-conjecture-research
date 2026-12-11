"""Strict local reuse: the previous assembly's committed object receipt is binding."""
import hashlib
import sys
from pathlib import Path

root, actual = map(Path, sys.argv[1:])
record = root / "archive/2026-12-08/c4-rank-two-assembly/evidence/verified-module-source-objects.tsv"
rows = [line.split("\t") for line in record.read_text().splitlines()]
assert len(rows) == len({r[0] for r in rows}) == 205
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
for m, scope, source_hash, object_hash, source in rows:
    if m.startswith("PscVerif."):
        obj = actual / "compiled" / (m.replace(".", "/") + ".olean")
    else:
        obj = actual / "modules" / (m + ".olean")
        assert digest(actual / "modules" / (m + ".lean")) == source_hash, m
    assert digest(obj) == object_hash, (m, "object substitution")
    if not source.startswith("@previous/"):
        assert digest(root / source) == source_hash, (m, "source substitution")
    else:
        assert m == "PscVerif.KernelCofactor" and scope == "previous canonical slice"
        p = root / "archive/2026-12-08/c4-trace-cofactor/evidence/generated.sha256"
        assert source_hash == p.read_text().split()[0]
print("VERIFIED_PINNED_PREDECESSOR_OBJECTS", len(rows))
