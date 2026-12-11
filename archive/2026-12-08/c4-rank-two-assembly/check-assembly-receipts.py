"""Check all module and named axiom receipts of the actual assembly replay."""
from pathlib import Path
from collections import Counter
import subprocess
import re
import sys
src=Path(__file__).resolve().parent
root=src.parents[2]
out=Path(sys.argv[1]).resolve()
plan=[line.split("\t") for line in (src/"source-plan.tsv").read_text().splitlines()]
receipts=(out/"lean-exits.txt").read_text().splitlines()
assert len(receipts)==len(plan), "module receipt count"
c=Counter()
for (m,path),row in zip(plan,receipts):
    allowed = [f"slice {m} VERIFIED_PREVIOUS_OUTPUT"] if path.startswith("@previous/") else (
        [f"canonical {m} VERIFIED_PREVIOUS_OUTPUT", f"canonical {m} LEAN_EXIT 0"] if
        m.startswith("PscVerif.") else [f"archive {m} LEAN_EXIT 0"])
    assert row in allowed,(m,row)
    c["slice" if path.startswith("@previous/") else "canonical" if m.startswith("PscVerif.") else "archive"]+=1
    if "LEAN_EXIT" in row:
        log=(out/"logs"/(m+".log")).read_text()
        assert not re.search(r"error:|error\(lean\.|sorryAx|uses .sorry.",log),(m,"failed source")
audits=[line.split("\t") for line in (src/"audit-plan.tsv").read_text().splitlines()]
expected=[f"{tag} {m} {n}" for tag,m,_,n in audits]
assert (out/"audit-counts.txt").read_text().splitlines()==expected,"audit plan mismatch"
counts=Counter(); all_names=[]
checker=root/"archive/2026-12-02/padded-obstruction/check_receipts.py"
for tag,m,path,n in audits:
    p=root/path
    log=out/"audit-logs"/(m+".log")
    rec=out/"audit-logs"/(m+".receipts")
    result=subprocess.run([sys.executable,str(checker),str(p),str(log)],capture_output=True,text=True,check=True)
    assert rec.read_text()==result.stdout==f"VERIFIED_ENDPOINT_RECEIPTS {n}\n",(m,"receipt mismatch")
    all_names.extend(re.findall(r"^#print axioms (\S+)\s*$",p.read_text(),re.M))
    counts[tag]+=int(n)
assert c["canonical"]==59 and c["slice"]==1 and c["archive"]==145
assert sum(counts.values())==1165 and counts["new"]==32
print("VERIFIED_COMPLETE_CANONICAL_MODULES",c["canonical"])
print("VERIFIED_CANONICAL_DECLARATION_SLICES",c["slice"])
print("VERIFIED_COMPLETE_ARCHIVE_MODULES",c["archive"])
for tag,n in counts.items():print("VERIFIED_"+tag.upper()+"_RECEIPTS",n)
print("VERIFIED_TOTAL_RECEIPTS",sum(counts.values()))
print("VERIFIED_DISTINCT_AUDITED_NAMES",len(set(all_names)))
