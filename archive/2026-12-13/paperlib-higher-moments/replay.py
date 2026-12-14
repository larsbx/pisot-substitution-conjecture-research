#!/usr/bin/env python3
"""Fresh source replay of the higher Laurent projection and strict obstruction.
The upstream small-cycle parcel is audited separately from the conditional
growth theorem; the #729 proof candidate is not loaded.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess

BASE = "6a1a237a499653f100fec80599ed53f7141b9af6"
PAPERLIB = "c563da3cfb34c6d5f92a43ef54308b0029b3ff4e"
G1 = "archive/2026-12-12/paperlib-native-g1/"
STATION = "archive/2026-12-12/paperlib-stationary-psc/PaperLibStationaryPSC.lean"
PREVIOUS = "archive/2026-12-13/paperlib-intermediate-correspondence/"
HERE = "archive/2026-12-13/paperlib-higher-moments/"
EXT = "PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/"
PINS = {
 G1 + "replay_lean.py": "a662dcbf97acd3db3fa7245ef31133f70ea3dce6",
 G1 + "PaperLibG1WordBinding.lean": "6e41ac559d0f486cc14d55f430c45b36fd192715",
 G1 + "PaperLibG1SmallCycle.lean": "5911c98215b767a25e9d8a1f9b8654d9a85c6c79",
 STATION: "1fb9eb6f11cd76278c5b62bee7b73ba10fc2e276",
 PREVIOUS + "IntermediateCorrespondence.lean": "3b81798c87108f9ec9bbecedafcd7265f23b1487",
 PREVIOUS + "replay.py": "ccedd75acacc20b7e312ef18fa2d356c436df9f1",
}
FAILED_INTERMEDIATE_PIN = "ae5e2ad8cb26230672b2ec847e3e35652ef0c200"

# Fixed expected names, independent of #print commands in candidate sources.
def named(namespace, names):
    return {namespace + "." + name for name in names}


NAMES = {
    "HigherPrefixCounts": named("Psc.HigherPrefixCounts",
        ["countVec_cons", "sym1_count", "project3_antisymmetric_prefix_zero",
         "project3_noninjective_control", "project3_literal_control",
         "project4_literal_control", "project5_literal_control"] +
        [name for k in (2, 3, 4) for name in (
            f"fall{k}_step", f"sym{k}_cons", f"sym{k}_count", f"symLast{k}_snoc",
            f"symLast{k}_difference", f"symLast{k}_project", f"project{k+1}_subst")]),
    "HigherMomentCorrespondence": named("Psc.HigherMomentCorrespondence",
        ["population_countVec"] + [f"higherMoment{k}_{tail}" for k in (3, 4, 5)
          for tail in ("wordChain", "pair", "iterate", "step")]),
    "LiteralRecurrentExclusion": named("Psc.LaurentStrictObstruction", (
        "population_eq_of_balanced", "balanced_of_population_eq", "balanced_literal_chain_closed",
        "cutPair_disjoint", "common_origin_positive_overlap", "strictSystem_fast_cycle",
        "strictSystem_forces_fast_closed_chain", "no_strictSystem_of_small_closed_chain")),
    "MomentStrictTransfer": named("Psc.MomentStrictTransfer",
        [name for k in (3, 4, 5) for name in
         (f"project{k}_nonzero_chain", f"strictSystem_forces_fast_project{k}")]),
    "StationaryStrictExclusion": {"Psc.LaurentStrictObstruction.no_strictSystem_from_pinned_small_cycle"},
}
ROOTS = {"PscVerif.Defect5", "PscVerif.StrictSystemCore", "PscVerif.Incidence"}
REUSED = ("PaperLibG1WordBinding", "PaperLibG1SmallCycle")
ORDER = ("HigherPrefixCounts", "HigherMomentCorrespondence", "LiteralRecurrentExclusion",
         "MomentStrictTransfer", "StationaryStrictExclusion")


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()


def blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def tracked(root, path, pin=None):
    data = (root / path).read_bytes()
    need(blob(data) == git(root, "rev-parse", "HEAD:" + path), f"worktree drift {path}")
    if pin is not None:
        need(blob(data) == pin, f"pin drift {path}")
    return data


def candidate_control(module, code, helper):
    helper["check_candidate_code"](code)
    need(helper["declarations_to_audit"](code) == NAMES[module], "wrong exact audit names")
    forbidden = r"^\s*import\s+.*(?:FullConjecture|GeneralConjecture|PaperLibStationaryPSC|PaperLibG1Native|CoincidencePillar|IntermediateCorrespondence)\b"
    need(not re.search(forbidden, code, re.M), "spectral/G1/old candidate proof import")
    need(("import PaperLibG1SmallCycle" in code) == (module == "StationaryStrictExclusion"),
         "small-cycle boundary changed")
    for name in {
        "HigherPrefixCounts": ("n3_append", "n4_append", "n5_append", "k3_subst", "k4_subst", "k5_subst"),
        "HigherMomentCorrespondence": ("wordChain_append", "edgeScore_sub", "iterate_edgeSubstitution_wordChain"),
        "LiteralRecurrentExclusion": ("not_witness", "mem_occurrences_iff", "fast_cycle_of_disjoint_parents",
            "native_initial_iterates_fraction_independent", "native_cycle_comparison_from_finite_independence"),
        "MomentStrictTransfer": ("higherMoment3_pair", "higherMoment4_pair", "higherMoment5_pair",
            "strictSystem_forces_fast_closed_chain"),
        "StationaryStrictExclusion": ("psc_native_small_cycle", "no_strictSystem_of_small_closed_chain"),
    }[module]:
        need(name in code, "missing actual endpoint: " + name)


def negative_controls(codes, helper):
    bads = [
        ("HigherPrefixCounts", codes["HigherPrefixCounts"].replace("k5_subst", "not_bound", 1)),
        ("LiteralRecurrentExclusion", codes["LiteralRecurrentExclusion"].replace(
            "native_initial_iterates_fraction_independent", "not_bound", 1)),
        ("HigherMomentCorrespondence", codes["HigherMomentCorrespondence"] + "\nimport PaperLibG1SmallCycle\n"),
        ("StationaryStrictExclusion", codes["StationaryStrictExclusion"].replace("import PaperLibG1SmallCycle", "")),
        ("MomentStrictTransfer", codes["MomentStrictTransfer"].replace(
            "#print axioms Psc.MomentStrictTransfer.project3_nonzero_chain", "")),
        ("HigherPrefixCounts", codes["HigherPrefixCounts"] + "\naxiom fake : False\n"),
    ]
    for m, text in bads:
        try:
            candidate_control(m, text, helper)
        except ValueError:
            pass
        else:
            raise AssertionError("corrupt candidate accepted: " + m)
    for log in ("'t' depends on axioms: [sorryAx]",
                "'t' depends on axioms: [PaperLib.hiddenProof]",
                "'q' depends on axioms: [propext]",
                "'t' depends on axioms: [propext]\n 't' does not depend on any axioms"):
        try:
            helper["audit_receipts"](log, {"t"})
        except ValueError:
            pass
        else:
            raise AssertionError("forged receipt accepted")
    helper["audit_receipts"]("'t' depends on axioms: [propext, Classical.choice, Quot.sound]", {"t"})
    print("HIGHER_MOMENT_AND_STRICT_SOURCE_CONTROLS_PASSED")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--psc", required=True, type=Path)
    parser.add_argument("--paperlib", required=True, type=Path)
    parser.add_argument("--expected-head", required=True)
    parser.add_argument("--receipts", required=True, type=Path)
    args = parser.parse_args()
    psc, paperlib, receipts = args.psc.resolve(), args.paperlib.resolve(), args.receipts.resolve()
    receipts.mkdir(parents=True, exist_ok=True)
    need(git(psc, "rev-parse", "HEAD") == args.expected_head, "wrong PSC head")
    need(not git(psc, "status", "--porcelain"), "dirty PSC")
    subprocess.run(["git","-C",str(psc),"merge-base","--is-ancestor",BASE,"HEAD"],check=True)
    need(git(paperlib, "rev-parse", "HEAD") == PAPERLIB, "wrong external revision")
    need(not git(paperlib, "status", "--porcelain", "--untracked-files=no"), "dirty upstream")
    need(not git(psc, "ls-files","*.olean","*.ilean") and not git(paperlib,"ls-files","*.olean","*.ilean"),
         "tracked binary objects refused")
    for path, pin in PINS.items():
        tracked(psc, path, pin)
    need(git(psc, "rev-parse", "HEAD:" + PREVIOUS + "replay.py") != FAILED_INTERMEDIATE_PIN,
         "known truncated intermediate helper pin accepted")
    helper = runpy.run_path(str(psc / G1 / "replay_lean.py"))
    predecessor = runpy.run_path(str(psc / PREVIOUS / "replay.py"))
    upstream = {**helper["PINS"], **predecessor["UPSTREAM"]}
    for path, pin in upstream.items():
        tracked(paperlib, path, pin)
    for pkg in json.loads((paperlib / "lake-manifest.json").read_text())["packages"]:
        d = paperlib / ".lake/packages" / pkg["name"].strip("«»")
        need(git(d,"rev-parse","HEAD") == pkg["rev"], "dependency pin drift")
        need(not git(d,"status","--porcelain","--untracked-files=no"), "dirty dependency")

    station = tracked(psc, STATION).decode()
    word = tracked(psc, G1+"PaperLibG1WordBinding.lean")
    small = tracked(psc, G1+"PaperLibG1SmallCycle.lean")
    old = tracked(psc, PREVIOUS+"IntermediateCorrespondence.lean").decode()
    need("def pairChain (z : Population) (u v : W) : Chain :=\n  wordChain z u - wordChain z v" in old,
         "shared-origin literal chain definition drift")
    helper["word_binding_control"](station, word.decode())
    helper["extraction_control"](paperlib, small.decode())
    helper["independent_controls"](paperlib, small.decode(), station, word.decode())
    candidates = {m: tracked(psc,HERE+m+".lean") for m in ORDER}
    codes = {m:d.decode() for m,d in candidates.items()}
    for m, code in codes.items():
        candidate_control(m, code, helper)
    negative_controls(codes,helper)

    seen, ordered = set(), []
    def visit(m):
        if m in seen:
            return
        need(re.fullmatch(r"PscVerif(?:\.\w+)+",m), "unrecognized native source import")
        seen.add(m)
        path = "proof/PscVerif/" + m.replace(".", "/") + ".lean"
        data = tracked(psc, path, git(psc,"rev-parse",BASE+":"+path))
        for dep in helper["imports"](data.decode()):
            if dep.startswith("PscVerif."):
                visit(dep)
        ordered.append((m,data,path))
    for data in [word,small,*candidates.values()]:
        for dep in helper["imports"](data.decode()):
            if dep.startswith("PscVerif."):
                visit(dep)
    need(ROOTS <= seen and len(seen)==20, f"unexpected native scope {len(seen)}")
    build = paperlib / ".lake/build/lib/lean"
    need((build/"PaperLib").is_dir(), "upstream rebuild missing")
    need(not (paperlib/"PscVerif").exists() and not (build/"PscVerif").exists(),
         "old native artifacts")
    env = {k:v for k,v in os.environ.items() if not k.startswith(("LEAN_","LAKE_","MATHLIB_CACHE_"))}
    env.update(LAKE_CONFIG="",LAKE_CACHE_DIR="",LAKE_ARTIFACT_CACHE="false",LAKE_RESTORE_ARTIFACTS="false")
    compiler = subprocess.check_output(["lake","--no-cache","env","lean","--version"],
        cwd=paperlib, env=env, text=True).strip()
    need("version 4.36.0" in compiler and "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in compiler,
         "wrong external toolchain")
    records=[]
    def compile_one(m,data,path,strict,autoimplicit):
        name=m.replace(".","/")
        src, out = paperlib/(name+".lean"), build/(name+".olean")
        need(not src.exists() and not out.exists(), f"nonfresh {m}")
        src.parent.mkdir(parents=True,exist_ok=True)
        out.parent.mkdir(parents=True,exist_ok=True)
        src.write_bytes(data)
        cmd=["lake","--no-cache","env","lean","-j1"]
        if not autoimplicit:cmd+=["-DautoImplicit=false"]
        if strict:cmd+=["-DwarningAsError=true"]
        cmd+=["-o",str(out.relative_to(paperlib)),str(src.relative_to(paperlib))]
        r=subprocess.run(cmd,cwd=paperlib,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (receipts/(m+".log")).write_text(r.stdout)
        print("BUILD",m,r.returncode,flush=True)
        if r.returncode: print(r.stdout,flush=True)
        need(r.returncode==0 and out.is_file() and "declaration uses 'sorry'" not in r.stdout,
             f"actual Lean failure {m}")
        records.append({"module":m,"path":path,"git_blob":blob(data),"sha256":hashlib.sha256(data).hexdigest()})
        return r.stdout
    for m,data,path in ordered:
        compile_one(m,data,path,False,False)
    all_axioms={}
    reused = {"PaperLibG1WordBinding":(word,helper["WORD_RECEIPTS"]),
              "PaperLibG1SmallCycle":(small,helper["SMALL_RECEIPTS"])}
    def collect(m,data,path,names,autoimplicit):
        rec=helper["audit_receipts"](compile_one(m,data,path,True,autoimplicit),names)
        need(not (set(all_axioms)&set(rec)),"duplicate declaration receipt")
        all_axioms.update(rec)
        (receipts/(m+".axioms.json")).write_text(json.dumps(rec,indent=2,sort_keys=True)+"\n")
    collect("PaperLibG1WordBinding",word,G1+"PaperLibG1WordBinding.lean",reused["PaperLibG1WordBinding"][1],True)
    for m in ORDER:
        if m == "StationaryStrictExclusion":
            collect("PaperLibG1SmallCycle",small,G1+"PaperLibG1SmallCycle.lean",reused["PaperLibG1SmallCycle"][1],True)
        collect(m,candidates[m],HERE+m+".lean",NAMES[m],False)
    need(len(all_axioms)==67, f"unexpected audit total {len(all_axioms)}")
    need(not git(psc,"status","--porcelain"),"PSC checkout drift")
    need(not git(paperlib,"status","--porcelain","--untracked-files=no"),"PaperLib tracked source drift")
    (receipts/"axioms.json").write_text(json.dumps(all_axioms,indent=2,sort_keys=True)+"\n")
    (receipts/"source-provenance.json").write_text(json.dumps({
        "head":args.expected_head,"base":BASE,"paperlib":PAPERLIB,"compiler":compiler,
        "modules":records,"upstream_pins":upstream,"new_receipts":56,"reused_receipts":11,
        "native_module_count":len(seen)},indent=2,sort_keys=True)+"\n")
    print("HIGHER_MOMENTS_STRICT_OBSTRUCTION_STANDARD_ONLY",len(all_axioms))

if __name__ == "__main__":
    main()
