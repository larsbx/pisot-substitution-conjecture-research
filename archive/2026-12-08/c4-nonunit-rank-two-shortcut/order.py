#!/usr/bin/env python3
"""Print one compile order (module<TAB>source) for #702's plan plus #692's consumer chain.

Depth-first over imports, visiting #702's plan in its own order and then consumer-plan.tsv;
a PscVerif.* import outside both plans is the canonical proof-bank source. KernelCofactor is the
canonical source (README: the archived slice lacks what SectorBridge uses); a module with a copy in
repaired/ is read from there."""
import re, sys
from pathlib import Path

root, project = Path(sys.argv[1]), Path(sys.argv[2])
here = root / "archive/2026-12-08/c4-nonunit-rank-two-shortcut"
plan = root / "archive/2026-12-08/c4-rank-two-assembly/source-plan.tsv"
rows = [l.split("\t") for f in (plan, here / "consumer-plan.tsv") for l in f.read_text().splitlines()]
src = {m: (project / (m.replace(".", "/") + ".lean")) if m.startswith("PscVerif.") else root / p for m, p in rows}
src.update({m: here / "repaired" / f"{m}.lean" for m in src if (here / "repaired" / f"{m}.lean").exists()})

order, seen = [], set()
def visit(m):
    if m in seen: return
    seen.add(m)
    path = src.setdefault(m, project / (m.replace(".", "/") + ".lean"))
    for i in re.findall(r"^import (\S+)", path.read_text(), re.M):
        if i in src or i.startswith("PscVerif."): visit(i)
    order.append(m)
for m, _ in rows: visit(m)
print("\n".join(f"{m}\t{src[m]}" for m in order))
