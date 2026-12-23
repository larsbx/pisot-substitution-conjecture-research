"""Independent oracle plus adversarial raw records; no positive layout conversion."""
import copy
import json
from pathlib import Path
import runpy
import sys

raw, source, literal, oracle_path, out = sys.argv[1:]
raw, out = Path(raw), Path(out)
oracle = runpy.run_path(oracle_path)
with raw.open() as f:
    print(json.dumps(oracle["verify"](f, source, oracle["literal_sigma"](literal)),sort_keys=True))
if literal != "1/0112/001":
    raise SystemExit(0)
rows = [oracle["parse_record"](x) for x in raw.read_text().splitlines()]
out.mkdir(parents=True,exist_ok=True)
def write(name, f):
    data = copy.deepcopy(rows)
    f(data)
    (out/("bad-"+name+".jsonl")).write_text("".join(json.dumps(x,separators=(",",":"))+"\n" for x in data))
def state(d):
    return next(x for x in d if x["record"]=="state")
def edge(d):
    return next(x for x in d if x["record"]=="edge")
write("label",lambda d:state(d)["labels"].__setitem__(0,8))
write("prefix",lambda d:state(d)["prefix_defect"].__setitem__(0,1))
write("normal-id",lambda d:state(d).update(normalized_id=999))
write("orientation",lambda d:state(d).update(orientation=-1))
write("state-cap",lambda d:d[0].update(normalized_state_cap=1))
write("length-cap",lambda d:d[0].update(state_length_cap=1))
write("expansion-cap",lambda d:d[0].update(ordered_expansion_cap=1))
write("expansion",lambda d:d[-1].update(ordered_expansion_units=d[-1]["ordered_expansion_units"]+1))
write("longest",lambda d:d[-1].update(longest_state=999999))
write("hit-summary",lambda d:d[-1].update(max_coincidence_depth=999))
write("edge-owner",lambda d:edge(d).update(parent=999999))
write("extra-field",lambda d:state(d).update(extra=1))
write("truncated",lambda d:d.pop())
lines=raw.read_text().splitlines()
i=next(i for i,x in enumerate(rows) if x["record"]=="state")
lines[i]=lines[i][:-1]+',"id":'+str(rows[i]["id"])+'}'
(out/"bad-duplicate-key.jsonl").write_text("\n".join(lines)+"\n")
print("RAW_MUTATION_FIXTURES 14")
