#!/usr/bin/env python3
"""Print the PscVerif import closure of the given canonical modules in a
deterministic dependency order (one module per line).  Mathlib imports are
external; every PscVerif module is rebuilt from source by replay.sh."""
import re
import sys
from pathlib import Path

root = Path(sys.argv[1])
targets = sys.argv[2:]
imp = re.compile(r'^import\s+(PscVerif\.\S+)', re.M)
seen, order = set(), []


def visit(m):
    if m in seen:
        return
    seen.add(m)
    src = (root / (m.replace('.', '/') + '.lean')).read_text()
    for d in sorted(imp.findall(src)):
        visit(d)
    order.append(m)


for t in targets:
    visit(t)
print('\n'.join(order))
