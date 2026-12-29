"""Strict existing oracle first; copy only indexed words, ranks, spans and cuts."""
import argparse
import copy
import hashlib
import json
from pathlib import Path
import runpy

def digest(path):
    h=hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda:f.read(1024*1024),b""):
            h.update(block)
    return h.hexdigest()

def write(path, data):
    path.write_text(json.dumps(data,separators=(",",":"))+"\n")

def main():
    p=argparse.ArgumentParser()
    p.add_argument("raw",type=Path); p.add_argument("source"); p.add_argument("sigma")
    p.add_argument("oracle",type=Path); p.add_argument("indexed",type=Path); p.add_argument("out",type=Path)
    p.add_argument("--mutations",action="store_true")
    a=p.parse_args()
    oracle=runpy.run_path(str(a.oracle))
    projector=runpy.run_path(str(a.indexed))
    data,summary=projector["project"](a.raw,a.source,a.sigma,oracle)
    marked=[dict(spans=[],cuts=[]) for _ in data["states"]]
    with a.raw.open() as f:
        for line in f:
            x=oracle["parse_record"](line)
            if x["record"]=="edge":
                row=marked[x["parent"]]["spans"]
                assert x["ordinal"]==len(row)
                row.append(x["span"])
            elif x["record"]=="cut":
                marked[x["parent"]]["cuts"].append(x)
    assert sum(len(x["spans"]) for x in marked)==summary["edge_count"]
    assert sum(len(x["cuts"]) for x in marked)==summary["cut_count"]
    data["marked"]=marked
    write(a.out,data)
    write(a.out.with_suffix(".provenance.json"),dict(source=a.source,sigma=a.sigma,
        raw_sha256=digest(a.raw),projection_sha256=digest(a.out),summary=summary))
    if a.mutations:
        def mutate(name,fn):
            bad=copy.deepcopy(data)
            fn(bad["marked"])
            write(a.out.with_name("bad-"+name+".json"),bad)
        def row(m): return next(x for x in m if x["cuts"])
        def cut(m): return row(m)["cuts"][0]
        mutate("omit",lambda m:row(m)["cuts"].pop())
        mutate("duplicate",lambda m:row(m)["cuts"].append(copy.deepcopy(cut(m))))
        mutate("position",lambda m:cut(m).update(position=0))
        mutate("source-index",lambda m:cut(m)["source_indices"].__setitem__(0,999999))
        mutate("digit",lambda m:cut(m)["top_digits"].__setitem__(1,999999))
        mutate("signed-index",lambda m:cut(m).update(source_index_delta=cut(m)["source_index_delta"]+1))
        for field in ("source_defect","scaled_defect","correction"):
            mutate(field,lambda m,f=field:cut(m)[f].__setitem__(0,cut(m)[f][0]+1))
        mutate("span",lambda m:row(m)["spans"][0].__setitem__(1,999999))
    print(json.dumps(summary,sort_keys=True))

if __name__=="__main__":
    main()
