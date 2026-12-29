"""Reject incomplete, duplicate or nonstandard recursive Lean axiom receipts."""
import re
import sys
from pathlib import Path
EXPECTED = {f'Psc.GenericRank.{n}' for n in ('ranked_paths','rankBound','occurrenceRows_complete','checkRows_sound','checkInput_sound')} | {f'Psc.GenericCoincidence.{n}' for n in ('residue_eval','inverse_eval','bounds_sound','sign_sound','length_append','literal_child_offset','rankOK_sound','block_bound')}
EXPECTED |= {f'Psc.GenericReflection.{n}' for n in (
    'checkedRem_sound','fieldOK_root','signAt_sound','eqAt_sound',
    'contextOK_scaling','massP_sound','positiveMass_sound','offsetOK_sound',
    'pairOK_sound','rowOK_pairs','rowOK_offset','rowOK_edge_indices','rowOK_loss','rowOK_mass','subdivisionOK_sound',
    'retained_eval','blockOK_sound','inputOK_root','inputOK_block',
    'inputOK_rows','inputOK_seeds','inputOK_rank')}
ALLOWED = {'propext','Classical.choice','Quot.sound'}
found = set()
for p in sys.argv[1:]:
    for line in Path(p).read_text().splitlines():
        if 'error' in line.lower() or 'sorry' in line.lower() or 'warning' in line.lower():
            raise SystemExit(f'unclean receipt: {line}')
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
        if not m:
            if line.strip(): raise SystemExit(f'unexpected output: {line}')
            continue
        name, deps = m.groups()
        if name in found or name not in EXPECTED or not set(filter(None,map(str.strip,deps.split(',')))) <= ALLOWED:
            raise SystemExit(f'invalid receipt {line}')
        found.add(name)
if found != EXPECTED:
    raise SystemExit(f'missing receipts: {EXPECTED-found}')
print(f'Accepted {len(found)} standard-only named recursive receipts')
