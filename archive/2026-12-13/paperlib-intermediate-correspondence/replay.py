#!/usr/bin/env python3
"""Isolated source-bound crosswalk; no native or PaperLib proof cache is loaded."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys

# Actual main inspected for the native G1 compatibility repair.  Every
# transitive native dependency remains bound to this accepted tree except the
# one repaired Cyclicity source, which is named and pinned separately below.
BASE = "fd23f3c080c213cc4358dc2c8ba23f2926cde177"
CYCLICITY = "proof/PscVerif/PscVerif/Cyclicity.lean"
BASE_CYCLICITY = "03dba144aa6e62780636daa4ad8780b99bbc7840"
FIXED_CYCLICITY = "b7658535c1ee20f2eeed386c652b3af7fd10acf9"
PAPERLIB = "c563da3cfb34c6d5f92a43ef54308b0029b3ff4e"
G1 = "archive/2026-12-12/paperlib-native-g1/"
STATION = "archive/2026-12-12/paperlib-stationary-psc/PaperLibStationaryPSC.lean"
HERE = "archive/2026-12-13/paperlib-intermediate-correspondence/"
EXT = "PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/"
OLD_GATE = "8be90530d9e2c3dce488ebf3a695494227bf7382"
WORD_PIN = "6e41ac559d0f486cc14d55f430c45b36fd192715"
STATION_PIN = "1fb9eb6f11cd76278c5b62bee7b73ba10fc2e276"
UPSTREAM = {
    "lean-toolchain": "00f848359b1cdaf7c12cd6b7acc5b4364752e154",
    "lake-manifest.json": "e479ef2b019d18bfda3b7efaea7d97f769c189a6",
    **{EXT + k + ".lean": v for k, v in {
        "Target": "f4b238bcc96955838a53f77f812714b3fd819590",
        "Native": "eda8ca6bc4dcab3ebc7b9e258e23b1be9a8aa5c1",
        "NativeIterates": "7217c253caeda0ab663a847ec274a5ebe3a8c863",
        "NativeMarkedWords": "bd66b8d67fae24dd74693953c4e9a120c3caad9e",
        "NativeFastPairing": "5eca0c1007ea1c20a99e7fad0eaa9febe4a78d4e",
        "NativeIndependent": "de88707c59bb78e993ec3cfdcab7be05a1e83953",
        "NativeFiniteComparison": "935eb341d9af3b5f552d78ef424c33ddc0b7bcac",
        "Strip": "75829576831a20facca3c2c7af353c0d9b138eac",
    }.items()},
}
NAMES = {"Psc.IntermediateCorrespondence." + k for k in (
    "population_parikhZ", "population_eq_iff_equiv1", "coeff_ne_zero_iff_mark",
    "iterated_coeff_ne_zero_iff_mark", "prefixMatrix_coeff_ne_zero_iff_mark",
    "closed_iff_equiv1", "augmentation_pairChain", "pairChain_coeff",
    "pairChain_swap", "pairChain_iterate", "pairChain_step", "pairChain_append",
    "orderedChainSum_eq", "pairChain_step_red", "prefixMoment_wordChain",
    "prefixMoment_pairChain", "prefixMoment_wedge_step", "pairChain_nonzero_of_defect",
    "literal_two_iterates_span", "literal_cycle_comparison", "literal_cycle_comparison_native",
    "zero_defect_nonzero_chain_control", "unbalanced_control",
)}
ROOTS = {
    "PscVerif.Incidence", "PscVerif.Intertwiner2", "PscVerif.OccurrenceTransport",
    "PscVerif.Reduction", "PscVerif.Binomial",
}


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()


def blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def tracked(root, p, expected=None):
    d = (root / p).read_bytes()
    h = blob(d)
    need(h == git(root, "rev-parse", "HEAD:" + p), f"worktree drift {p}")
    if expected:
        need(h == expected, f"source pin drift {p}")
    return d


def source_control(code, helper):
    helper["check_candidate_code"](code)
    need(helper["declarations_to_audit"](code) == NAMES, "changed declaration-keyed receipt surface")
    need(not re.search(r"^\s*import\s+.*(?:FullConjecture|GeneralConjecture|PaperLibG1Native|PaperLibG1SmallCycle|PaperLibStationaryPSC|CoincidencePillar)\b", code, re.M),
         "spectral/G1 proof bypass in intermediate correspondence")
    for name in ("native_cycle_comparison_from_finite_independence", "native_closed_mem_fraction_iterate_span", "native_initial_iterates_fraction_independent",
                 "Psc.Intertwiner2.kw_subst", "Psc.Reduction.red_isBlock", "wordChain_coeff_ne_zero_iff",
                 "edgeScore_sub", "population_parikhZ"):
        need(name in code, "missing actual endpoint use: " + name)


def controls(code, helper):
    for bad in (
        code.replace("Psc.Intertwiner2.kw_subst", "unbound_wedge", 1),
        code.replace("#print axioms Psc.IntermediateCorrespondence.literal_cycle_comparison\n", "", 1),
        code + "\nimport PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.FullConjecture\n",
        code + "\naxiom fake : False\n",
    ):
        try:
            source_control(bad, helper)
        except ValueError:
            pass
        else:
            raise AssertionError("corrupt intermediate source accepted")
    audit = helper["audit_receipts"]
    for bad in (
        "'t' depends on axioms: [sorryAx]",
        "'t' depends on axioms: [PaperLib.hidden]",
        "'t' depends on axioms: [propext]\n 't' does not depend on any axioms",
        "'q' depends on axioms: [propext]",
    ):
        try:
            audit(bad, {"t"})
        except ValueError:
            pass
        else:
            raise AssertionError("forged receipt accepted")
    need(audit("'t' depends on axioms: [propext, Classical.choice, Quot.sound]", {"t"})["t"] ==
         sorted({"propext", "Classical.choice", "Quot.sound"}), "valid receipt refused")
    print("INTERMEDIATE_SOURCE_AND_RECEIPT_NEGATIVE_CONTROLS_PASSED")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--psc", type=Path, required=True)
    p.add_argument("--paperlib", type=Path, required=True)
    p.add_argument("--expected-head", required=True)
    p.add_argument("--receipts", type=Path, required=True)
    args = p.parse_args()
    psc, paperlib = args.psc.resolve(), args.paperlib.resolve()
    receipts = args.receipts.resolve()
    receipts.mkdir(parents=True, exist_ok=True)
    need(git(psc, "rev-parse", "HEAD") == args.expected_head, "wrong PSC head")
    need(not git(psc, "status", "--porcelain"), "dirty PSC checkout")
    subprocess.run(["git", "-C", str(psc), "merge-base", "--is-ancestor", BASE, "HEAD"], check=True)
    need(git(paperlib, "rev-parse", "HEAD") == PAPERLIB, "wrong upstream revision")
    need(not git(paperlib, "status", "--porcelain", "--untracked-files=no"), "dirty upstream tracked source")
    need(not git(psc, "ls-files", "*.olean", "*.ilean") and not git(paperlib, "ls-files", "*.olean", "*.ilean"),
         "tracked proof objects refused")
    for path, pin in UPSTREAM.items():
        tracked(paperlib, path, pin)
    manifest = json.loads((paperlib / "lake-manifest.json").read_text())
    for pkg in manifest["packages"]:
        checkout = paperlib / ".lake/packages" / pkg["name"].strip("«»")
        need(git(checkout, "rev-parse", "HEAD") == pkg["rev"], "dependency pin drift")
        need(not git(checkout, "status", "--porcelain", "--untracked-files=no"), "dirty dependency")
    tracked(psc, G1 + "replay_lean.py", OLD_GATE)
    helper = runpy.run_path(str(psc / G1 / "replay_lean.py"))
    need(git(psc, "rev-parse", BASE + ":" + CYCLICITY) == BASE_CYCLICITY,
         "accepted-main Cyclicity source pin mismatch")
    tracked(psc, CYCLICITY, FIXED_CYCLICITY)
    station = tracked(psc, STATION, STATION_PIN).decode()
    word = tracked(psc, G1 + "PaperLibG1WordBinding.lean", WORD_PIN)
    intermediate = tracked(psc, HERE + "IntermediateCorrespondence.lean")
    helper["word_binding_control"](station, word.decode())
    source_control(intermediate.decode(), helper)
    controls(intermediate.decode(), helper)

    # Resolve every native transitive module at both the reviewed base and the
    # candidate head. No native theorem may be substituted by a binary.
    seen = set()
    ordered = []

    def visit(module):
        if module in seen:
            return
        need(re.fullmatch(r"PscVerif(?:\.\w+)+", module), "noncanonical native import")
        seen.add(module)
        path = "proof/PscVerif/" + module.replace(".", "/") + ".lean"
        pin = FIXED_CYCLICITY if path == CYCLICITY else git(psc, "rev-parse", BASE + ":" + path)
        d = tracked(psc, path, pin)
        for dep in helper["imports"](d.decode()):
            if dep.startswith("PscVerif."):
                visit(dep)
        ordered.append((module, d, path))

    for data in (word, intermediate):
        for dep in helper["imports"](data.decode()):
            if dep.startswith("PscVerif."):
                visit(dep)
    need(ROOTS <= seen, f"missing native roots {ROOTS - seen}")
    build = paperlib / ".lake/build/lib/lean"
    need((build / "PaperLib").is_dir(), "upstream source build missing")
    for root in (paperlib / "PscVerif", build / "PscVerif"):
        need(not root.exists(), "stale native proof objects")
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_", "MATHLIB_CACHE_"))}
    env.update(LAKE_CONFIG="", LAKE_CACHE_DIR="", LAKE_ARTIFACT_CACHE="false",
               LAKE_RESTORE_ARTIFACTS="false")
    compiler = subprocess.check_output(["lake", "--no-cache", "env", "lean", "--version"],
                                       cwd=paperlib, env=env, text=True).strip()
    need("version 4.36.0" in compiler and "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in compiler,
         "wrong exact compiler")
    built = []

    def compile_lean(module, data, path, strict):
        name = module.replace(".", "/")
        source = paperlib / (name + ".lean")
        compiled = build / (name + ".olean")
        need(not source.exists() and not compiled.exists(), f"stale module {module}")
        source.parent.mkdir(parents=True, exist_ok=True)
        compiled.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes(data)
        cmd = ["lake", "--no-cache", "env", "lean"]
        if module.startswith("PscVerif."):
            cmd += ["-DautoImplicit=false", "-Dpp.unicode.fun=true"]
        if strict:
            cmd += ["-DwarningAsError=true"]
        cmd += ["-o", str(compiled.relative_to(paperlib)), str(source.relative_to(paperlib))]
        proc = subprocess.run(cmd, cwd=paperlib, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (receipts / (module + ".log")).write_text(proc.stdout)
        print(f"BUILD {module} {proc.returncode}", flush=True)
        if proc.returncode:
            print(proc.stdout, file=sys.stderr)
        need(proc.returncode == 0 and compiled.is_file() and "declaration uses 'sorry'" not in proc.stdout,
             "Lean build refused: " + module)
        built.append({"module": module, "source": path, "git_blob": blob(data),
                      "sha256": hashlib.sha256(data).hexdigest()})
        return proc.stdout

    for module, d, path in ordered:
        compile_lean(module, d, path, False)
    wr = helper["audit_receipts"](compile_lean("PaperLibG1WordBinding", word,
                                  G1 + "PaperLibG1WordBinding.lean", True), helper["WORD_RECEIPTS"])
    ir = helper["audit_receipts"](compile_lean("IntermediateCorrespondence", intermediate,
                                  HERE + "IntermediateCorrespondence.lean", True), NAMES)
    need(not (set(wr) & set(ir)) and len(ir) == 23 and len(wr) == 6, "unexpected endpoint inventory")
    need(not git(psc, "status", "--porcelain"), "PSC tree changed")
    need(not git(paperlib, "status", "--porcelain", "--untracked-files=no"), "upstream source changed")
    (receipts / "axioms.json").write_text(json.dumps({**wr, **ir}, indent=2, sort_keys=True) + "\n")
    (receipts / "provenance.json").write_text(json.dumps({
        "base": BASE, "psc_head": args.expected_head, "paperlib": PAPERLIB,
        "compiler": compiler, "modules": built, "upstream_pins": UPSTREAM,
        "word_dictionary_receipts": len(wr), "correspondence_receipts": len(ir),
    }, indent=2, sort_keys=True) + "\n")
    print("INTERMEDIATE_CORRESPONDENCE_STANDARD_ONLY_RECEIPTS", len(ir), "WORD_DICTIONARY", len(wr))


if __name__ == "__main__":
    main()
