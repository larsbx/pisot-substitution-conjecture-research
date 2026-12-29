"""Layout-only projection of an already strictly independently replayed Mojo transcript."""
import argparse
import copy
import hashlib
import json
from pathlib import Path
import runpy

def project(raw, source, sigma, oracle):
    with raw.open() as f:
        summary = oracle["verify"](f, source, oracle["literal_sigma"](sigma))
    rows = []
    with raw.open() as f:
        header = oracle["parse_record"](next(f))
        for line in f:
            x = oracle["parse_record"](line)
            if x["record"] == "state":
                assert x["id"] == len(rows)
                rows.append(dict(top="".join(map(str,x["top"])),bottom="".join(map(str,x["bottom"])),
                    row=[],depth=x["discovery_depth"],parent=x["discovery_parent"],
                    ordinal=x["discovery_ordinal"],seed=x["seed"],hit=x["coincidence_depth"]))
            elif x["record"] == "edge":
                row = rows[x["parent"]]["row"]
                assert x["ordinal"] == len(row)
                row.append(x["child"])
    assert len(rows) == summary["ordered_state_count"]
    assert sum(len(r["row"]) for r in rows) == summary["edge_count"]
    return dict(schema="psc-indexed-renewal-projection-v1",source=source,sigma=sigma,
                roots=header["roots"],states=rows),summary

def digest(path):
    h=hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda:f.read(1024*1024),b""):
            h.update(chunk)
    return h.hexdigest()

def write(path,obj):
    path.write_text(json.dumps(obj,separators=(",",":"))+"\n")

def main():
    p=argparse.ArgumentParser()
    p.add_argument("raw",type=Path);p.add_argument("source");p.add_argument("sigma")
    p.add_argument("oracle",type=Path);p.add_argument("output",type=Path)
    p.add_argument("--mutations",action="store_true")
    a=p.parse_args()
    data,summary=project(a.raw,a.source,a.sigma,runpy.run_path(str(a.oracle)))
    write(a.output,data)
    write(a.output.with_suffix(".provenance.json"),dict(source=a.source,sigma=a.sigma,
        transcript_sha256=digest(a.raw),projection_sha256=digest(a.output),summary=summary))
    if a.mutations:
        def mutate(name,f):
            bad=copy.deepcopy(data);f(bad["states"])
            write(a.output.with_name("bad-"+name+".json"),bad)
        mutate("omission",lambda s:next(e for e in s if e["row"])["row"].pop())
        mutate("multiplicity",lambda s:next(e for e in s if e["row"])["row"].append(next(e for e in s if e["row"])["row"][0]))
        mutate("duplicate",lambda s:s[1].update(top=s[0]["top"],bottom=s[0]["bottom"]))
        mutate("hit",lambda s:s[0].update(hit=0))
        mutate("nohit",lambda s:s[0].update(hit=-1))
        mutate("parent",lambda s:next(e for e in s if e["depth"]>0).update(parent=len(s)))
        mutate("ordinal",lambda s:next(e for e in s if e["depth"]>0).update(ordinal=999999))
        mutate("depth",lambda s:next(e for e in s if e["depth"]>0).update(depth=999))
    print(json.dumps(summary,sort_keys=True))

if __name__=="__main__":
    main()
