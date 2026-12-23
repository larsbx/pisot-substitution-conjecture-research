"""Independent exact oracle and deterministic witness mutations for native replay."""
import copy
import json
import pathlib
import runpy
import sys

root, out = map(pathlib.Path, sys.argv[1:])
src = root / "evidence/renewal-certificate-2026-12-12/long-witness.json"
oracle = runpy.run_path(str(root / "oracles/python/renewal_certificate.py"))
w = oracle["parse_record"](src.read_text())
sigma = oracle["literal_sigma"]("01/22/100")
source = "ce761cb9b32f8fd6905454a1efb5386447e1e75e"
p = oracle["replay_long_witness"](w, source, sigma)
assert tuple(map(len,p)) == (48020,48020)
out.mkdir(parents=True, exist_ok=True)
(out / "valid.json").write_bytes(src.read_bytes())

def mutate(name, f):
    bad = copy.deepcopy(w)
    f(bad)
    try:
        oracle["replay_long_witness"](bad, source, sigma)
    except ValueError:
        pass
    else:
        raise AssertionError("independent oracle accepted " + name)
    (out / (name + ".json")).write_text(json.dumps(bad) + "\n")

mutate("ordinal", lambda w: w["cuts"][-1].__setitem__(0,999999))
mutate("span", lambda w: w["cuts"][-1].__setitem__(1,w["cuts"][-1][1]+1))
mutate("seed", lambda w: w.update(seed=[[0,0],[0,0]]))
mutate("word", lambda w: w["words"].__setitem__(0,("1" if w["words"][0][0]=="0" else "0")+w["words"][0][1:]))
mutate("defect", lambda w: w.update(max_linf_defect=11))
mutate("source", lambda w: w.update(source_revision="0"*40))
mutate("truncated", lambda w: w["cuts"].pop())
mutate("length", lambda w: w.update(length=48019))
mutate("sigma", lambda w: w["sigma"].__setitem__(0,[1,0]))
print("INDEPENDENT LONG 48020 48020; 9 refusals")
