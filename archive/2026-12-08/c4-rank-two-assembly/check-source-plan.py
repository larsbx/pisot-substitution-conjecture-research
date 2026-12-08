"""Refuse incomplete/ambiguous actual source plans before Lean is invoked."""
from pathlib import Path
import hashlib
import re
import sys
root, project, prev = [Path(x).resolve() for x in sys.argv[1:4]]
src = root / "archive/2026-12-08/c4-rank-two-assembly"
plan = [tuple(line.split("\t")) for line in (src/"source-plan.tsv").read_text().splitlines()]
names = [m for m,_ in plan]
assert len(names)==len(set(names))==205, "duplicate source module"
assert sum(m.startswith("PscVerif.") for m in names)==60
def resolve(path):
    if path.startswith("@previous/"):
        return prev/path.removeprefix("@previous/")
    p = (root/path).resolve()
    assert p.is_relative_to(root)
    return p
def imports(p):
    return re.findall(r"^\s*(?:public\s+)?import\s+([\w.]+)",p.read_text(),re.M)
seen=set()
for m,path in plan:
    p=resolve(path)
    assert p.is_file(),p
    if path.startswith("@previous/"):
        assert m=="PscVerif.KernelCofactor" and path=="@previous/trace/slices/PscVerif/KernelCofactor.lean"
        expected=(root/"archive/2026-12-08/c4-trace-cofactor/evidence/generated.sha256").read_text().split()[0]
        assert hashlib.sha256(p.read_bytes()).hexdigest()==expected
    elif m.startswith("PscVerif."):
        q=project/(m.replace(".","/")+".lean")
        assert p.read_bytes()==q.read_bytes(),q
    else:
        assert p.name==m+".lean",(m,p)
    for imp in imports(p):
        if not imp.startswith("Mathlib."):
            assert imp in seen, (m,imp,"missing or out of order")
    seen.add(m)
assert {'C4RankTwoNonunitAssembly','C4EventualRangeProjections','C4ActualPhysicalWitnesses',
        'C4ActualPhaseDetection','C4StrictAssembly','C4LegalStrictRestriction'}.issubset(seen)
audits=[line.split("\t") for line in (src/"audit-plan.tsv").read_text().splitlines()]
assert len({m for _,m,_,_ in audits})==len(audits)==55
assert sum(int(n) for _,_,_,n in audits)==1165
for tag,m,path,count in audits:
    p=resolve(path)
    names_=re.findall(r"^#print axioms (\S+)\s*$",p.read_text(),re.M)
    assert len(names_)==len(set(names_))==int(count)>0,(m,count)
    for imp in imports(p):
        if not imp.startswith("Mathlib."):
            assert imp in seen,(m,imp)
print("VERIFIED_ACTUAL_SOURCE_PLAN",len(plan),len(audits))
