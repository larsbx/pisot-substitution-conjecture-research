"""Generate independent mutations targeting Lean's proof-bearing projection."""
import json,copy,sys
from pathlib import Path
src,out=map(Path,sys.argv[1:])
out.mkdir(parents=True,exist_ok=True)
p=json.loads((src/"nonunit.json").read_text())
def recalc(q):
    q["D"]=max(q["ranks"],default=0);q["L"]=2*q["m"]**(q["D"]+q["K"])
def missing(q):
    i=q["seed_ids"][0];q["states"].pop(i);q["ranks"].pop(i);recalc(q)
def rank(q):
    q["ranks"]=[0]*len(q["ranks"]);recalc(q)
def boundary(q):
    q["states"].append([0,0,[1,0,0]]);q["ranks"].append(0)
def empty(q):
    q["states"]=[];q["ranks"]=[];recalc(q)
cases={"field":lambda q:q["lengths"][0].__setitem__(0,-999),
       "polynomial":lambda q:q["chi"].__setitem__(0,999),
       "missing-packet":missing,"closed-rank":rank,"boundary":boundary,"empty":empty,
       "budget":lambda q:q.__setitem__("L",q["L"]-1),
       "primitive":lambda q:q.__setitem__("K",0)}
for name,mutate in cases.items():
    q=copy.deepcopy(p);mutate(q)
    (out/(name+".json")).write_text(json.dumps(q,separators=(",",":"))+"\n")
