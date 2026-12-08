"""Fresh exact #print axioms audit, grouping imports to bound memory/time.

All proof modules have already been compiled separately. No proof is
generated or replaced here. Retain the joined raw logs, exact commands and
per-original-audit extracts; verify semantic name coverage and axiom sets.
"""
from pathlib import Path
from collections import defaultdict
import hashlib
import re
import subprocess
import sys
root,out=[Path(x).resolve() for x in sys.argv[1:3]]
src=root/"archive/2026-12-08/c4-rank-two-assembly"
groups=defaultdict(list)
plan=[line.split("\t") for line in (src/"audit-plan.tsv").read_text().splitlines()]
for tag,m,path,n in plan:
    group=("prior_geometry" if tag in {"collar","h4","edge","twin","stack"}
           else "phase" if tag=="phase" else "interval_physical" if tag in {"interval","physical"}
           else "trace_fork" if tag.startswith("earlier_") else "new")
    groups[group].append((tag,m,root/path,int(n)))
joined=out/"joined-audits"; extracts=out/"audit-logs"
joined.mkdir(exist_ok=True); extracts.mkdir(exist_ok=True)
checker=root/"archive/2026-12-02/padded-obstruction/check_receipts.py"
receipt=re.compile(r"^'([^']+)' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)\s*$",re.M)
done=set(); gen=[]
for group,entries in groups.items():
    imp={}; commands=[]; expected=[]
    for tag,m,p,n in entries:
        current=[]
        for line in p.read_text().splitlines():
            if line.startswith("import "):imp[line]=None
            elif line.startswith("#print axioms "):current.append(line)
            elif (not line.strip() or line.lstrip().startswith("--")
                  or line.strip().startswith("/-") and line.strip().endswith("-/")):continue
            else:raise ValueError(f"unexpected audit command {p}: {line}")
        assert len(current)==n and len(set(current))==n,(m,n)
        commands += current
        expected += [v.removeprefix("#print axioms ").strip() for v in current]
    code="\n".join(imp)+"\n\n"+"\n".join(commands)+"\n"
    generated=joined/(group+".lean")
    generated.write_text(code)
    gen.append((hashlib.sha256(generated.read_bytes()).hexdigest(),generated.name))
    log=joined/(group+".log")
    with log.open("wb") as f:
        subprocess.run(["lean","-j1",str(generated)],cwd=joined,stdout=f,stderr=subprocess.STDOUT,check=True)
    output=log.read_text()
    assert not re.search(r"error:|error\(lean\.|sorryAx|uses .sorry.",output),group
    rows=list(receipt.finditer(output))
    assert [r.group(1) for r in rows]==expected,(group,"audit name/order mismatch")
    index=0
    for tag,m,p,n in entries:
        dest=extracts/(m+".log")
        dest.write_text("".join(r.group(0).rstrip("\n")+"\n" for r in rows[index:index+n]))
        index+=n
        res=subprocess.run([sys.executable,str(checker),str(p),str(dest)],
                           capture_output=True,text=True,check=True)
        assert res.stdout==f"VERIFIED_ENDPOINT_RECEIPTS {n}\n",(m,res.stdout)
        (extracts/(m+".receipts")).write_text(res.stdout)
        done.add(m)
    print("VERIFIED_GROUP",group,len(rows),flush=True)
assert len(done)==len(plan)
(out/"audit-counts.txt").write_text("".join(f"{tag} {m} {n}\n" for tag,m,_,n in plan))
(joined/"generated.sha256").write_text("".join(f"{h}  {n}\n" for h,n in gen))
print("VERIFIED_GROUPED_AUDITS",len(done),flush=True)
