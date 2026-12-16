#!/usr/bin/env python3
"""Replay only the conditional spectral bridge, using fresh tracked native sources."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess

BASE = "524c41fa4ced0cb2951faa54dccf8d5a879ffd26"
PAPERLIB = "c563da3cfb34c6d5f92a43ef54308b0029b3ff4e"
ARCHIVE = "archive/2026-12-15/paperlib-native-spectral"
GENERIC = "archive/2026-12-12/c4-family-nonconjugacy"
MODULE = "PaperLibNativeSpectralTransport"
EXPECTED = {
    "Psc.ExternalStationary.MeasuredTransport." + n for n in (
        "map_back", "map_forward", "inverse_semiconj", "map_invariant",
        "inverse_map_invariant", "unique_map", "forward_preserving",
        "inverse_preserving", "pull_surjective_of_ae_inverse", "l2Equiv",
        "l2Equiv_ae", "l2Equiv_intertwines", "eigenEquation_iff",
        "dense_map", "purePoint_map")
} | {
    "Psc.ExternalStationary.NativeSpectral.native_hull_purePoint",
    "Psc.ExternalStationary.NativeSpectral.native_shift_purePoint",
}

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--psc", type=Path, required=True)
    p.add_argument("--paperlib", type=Path, required=True)
    p.add_argument("--expected-head", required=True)
    p.add_argument("--receipts", type=Path, required=True)
    a = p.parse_args()
    psc, paperlib, receipts = a.psc.resolve(), a.paperlib.resolve(), a.receipts.resolve()
    receipts.mkdir(parents=True, exist_ok=True)
    h = runpy.run_path(str(psc / "archive/2026-12-12/paperlib-native-g1/replay_lean.py"))
    git, need, read, imports, audit = (h[k] for k in ("git", "need", "read_tracked", "imports", "audit_receipts"))
    need(git(psc, "rev-parse", "HEAD") == a.expected_head, "wrong candidate head")
    need(not git(psc, "status", "--porcelain"), "dirty PSC source")
    subprocess.run(["git", "-C", str(psc), "merge-base", "--is-ancestor", BASE, "HEAD"], check=True)
    need(git(paperlib, "rev-parse", "HEAD") == PAPERLIB, "wrong PaperLib revision")
    need(not git(paperlib, "status", "--porcelain"), "dirty PaperLib source")
    for path, blob in h["PINS"].items():
        read(paperlib, path, blob)
    for root in (psc, paperlib):
        need(not git(root, "ls-files", "*.olean", "*.ilean"), "tracked project binary")
    for pkg in json.loads((paperlib / "lake-manifest.json").read_text())["packages"]:
        path = paperlib / ".lake/packages" / pkg["name"].strip("«»")
        need(git(path, "rev-parse", "HEAD") == pkg["rev"], "dependency revision drift")
        need(not git(path, "status", "--porcelain", "--untracked-files=no"), "dirty dependency")
    build = paperlib / ".lake/build/lib/lean"
    env = {k:v for k,v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_", "MATHLIB_CACHE_"))}
    env.update(LAKE_CONFIG="", LAKE_CACHE_DIR="", LAKE_ARTIFACT_CACHE="false", LAKE_RESTORE_ARTIFACTS="false")
    compiler = subprocess.check_output(["lake","--no-cache","env","lean","--version"], cwd=paperlib, env=env, text=True).strip()
    need("version 4.36.0" in compiler and "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in compiler, "wrong Lean compiler")
    seen, ordered = set(), []
    def visit(mod, candidate=False):
        if mod in seen:
            return
        rel = mod.replace(".", "/") + ".lean"
        if candidate:
            path = ARCHIVE + "/" + rel
        elif mod.startswith("PscVerif."):
            path = "proof/PscVerif/" + rel
        elif (psc / GENERIC / rel).is_file():
            path = GENERIC + "/" + rel
        else:
            return
        seen.add(mod)
        data = read(psc, path, None if candidate else git(psc,"rev-parse", BASE + ":" + path))
        for dep in imports(data.decode()):
            visit(dep)
        ordered.append((mod, path, data, candidate))
    visit(MODULE, True)
    need("C4GenericSymbolicLanguage" in seen and "PscVerif.PeriodicPartnerLocalTopology" in seen, "missing actual native carriers")
    provenance = []
    for mod, path, data, candidate in ordered:
        rel = mod.replace(".", "/")
        src, out = paperlib / (rel + ".lean"), build / (rel + ".olean")
        need(not src.exists() and not out.exists(), "stale native artifact " + mod)
        src.parent.mkdir(parents=True, exist_ok=True)
        out.parent.mkdir(parents=True, exist_ok=True)
        src.write_bytes(data)
        argv = ["lake","--no-cache","env","lean"]
        if mod.startswith("PscVerif."):
            argv += ["-DautoImplicit=false","-Dpp.unicode.fun=true"]
        if candidate:
            h["check_candidate_code"](data.decode())
            need(h["declarations_to_audit"](data.decode()) == EXPECTED, "changed receipt inventory")
            argv += ["-DwarningAsError=true"]
        argv += ["-o",str(out.relative_to(paperlib)),str(src.relative_to(paperlib))]
        result = subprocess.run(argv,cwd=paperlib,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (receipts / (mod + ".log")).write_text(result.stdout)
        print("BUILD",mod,result.returncode,flush=True)
        if result.returncode:
            print(result.stdout)
        need(result.returncode == 0 and out.is_file() and "declaration uses 'sorry'" not in result.stdout, "failed Lean replay " + mod)
        if candidate:
            rec = audit(result.stdout, EXPECTED)
            (receipts / "spectral-axioms.json").write_text(json.dumps(rec,indent=2,sort_keys=True)+"\n")
        provenance.append({"module":mod,"path":path,"git_blob":h["git_blob"](data),"sha256":hashlib.sha256(data).hexdigest()})
    need(not git(psc,"status","--porcelain"), "PSC source changed")
    need(not git(paperlib,"status","--porcelain","--untracked-files=no"), "tracked upstream changed")
    (receipts / "provenance.json").write_text(json.dumps({"head":a.expected_head,"base":BASE,"paperlib":PAPERLIB,"compiler":compiler,"modules":provenance,"axiom_count":len(EXPECTED),"scope":"conditional only"},indent=2)+"\n")
    print("PAPERLIB_NATIVE_SPECTRAL_STANDARD_ONLY_RECEIPTS",len(EXPECTED))

if __name__ == "__main__":
    main()
