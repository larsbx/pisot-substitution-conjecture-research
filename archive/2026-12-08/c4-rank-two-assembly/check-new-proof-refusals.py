"""Refusal tests on an exact new final endpoint receipt and source byte."""
from pathlib import Path
import hashlib,re,subprocess,sys,tempfile
src=Path(__file__).resolve().parent
root=src.parents[2]
out=Path(sys.argv[1]).resolve()
checker=root/"archive/2026-12-02/padded-obstruction/check_receipts.py"
audit=src/"AuditC4RankTwoNonunitAssembly.lean"
source=src/"C4RankTwoNonunitAssembly.lean"
log=out/"audit-logs/AuditC4RankTwoNonunitAssembly.log"
s=log.read_text()
p=re.search(r"^'Psc\.C4RankTwoNonunitAssembly\.theoremR_rankTwo_nonunit_actual' depends on axioms: \[[^\]]*\]",s,re.M)
assert p
row=p.group()
cases={
 "omitted_final_theorem":s[:p.start()]+s[p.end():],
 "duplicated_final_theorem":s+row+"\n",
 "substituted_name":s.replace(row,row.replace("theoremR_rankTwo_nonunit_actual","other_final_theorem"),1),
 "unexpected_axiom":s.replace(row,row.replace("Classical.choice","unapproved_rank_two_axiom"),1),
 "sorry_receipt":s.replace(row,row.replace("Classical.choice","sorryAx"),1)
}
good=subprocess.run([sys.executable,str(checker),str(audit),str(log)],capture_output=True,text=True,check=True)
print("POSITIVE",good.stdout.strip())
with tempfile.TemporaryDirectory() as d:
    d=Path(d)
    for name,value in cases.items():
        bad=d/(name+".log")
        bad.write_text(value)
        r=subprocess.run([sys.executable,str(checker),str(audit),str(bad)],capture_output=True,text=True)
        assert r.returncode!=0,name
        print("REFUSED",name,(r.stdout+r.stderr).strip())
    rel=source.relative_to(root).as_posix()
    expected=next(row.split("  ",1)[0] for row in (src/"evidence/source.sha256").read_text().splitlines()
                  if row.split("  ",1)[1]==rel)
    assert hashlib.sha256(source.read_bytes()).hexdigest()==expected
    f=d/source.name
    f.write_bytes(source.read_bytes())
    m=d/"source.sha256"
    m.write_text(expected+"  "+f.name+"\n")
    subprocess.run(["sha256sum","--check","--strict",m.name],cwd=d,check=True,capture_output=True)
    f.write_bytes(source.read_bytes()+b"\n-- changed source byte control\n")
    r=subprocess.run(["sha256sum","--check","--strict",m.name],cwd=d,capture_output=True,text=True)
    assert r.returncode!=0
    print("REFUSED substituted_source",r.stdout.strip())
print("VERIFIED_NEW_REFUSAL_CONTROLS",len(cases)+1)
