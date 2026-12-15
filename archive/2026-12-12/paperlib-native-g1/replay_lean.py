#!/usr/bin/env python3
"""Fresh source-bound PaperLib/native G1 replay, in PaperLib's Lean toolchain.

Run only after building the pinned PaperLib source closure, with the exact
dependency revisions and Mathlib-only cache described in the workflow.
No previously compiled project candidate or native PscVerif theorem is loaded.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

# Historical pre-compatibility baseline: the native-only 4.34 evidence and
# first 4.36 attempt remain attributed to that source tree.  The actual
# merged #717 tree includes the first Cyclicity compatibility attempt.  Later
# candidates preserve the original public Fin-3 table definitions: the
# conditional-table candidate failed two native polynomial proofs under 4.34,
# and the private point-entry candidate failed the 4.36 matrix expansion.  The
# current candidate rewrites kernel-proved whole-table equalities instead.
HISTORICAL_BASE = "ce761cb9b32f8fd6905454a1efb5386447e1e75e"
MERGED_BASE = "17a355f2ecebfda199a3eb16ef2b087bab74bec9"
PRIVATE_ENTRY_BASE = "8166b10e3991ffb10d02771dc6ae1518e61af01f"
# Actual main inspected after the external #730 and #719 merges. Every reached
# native predecessor, including the accepted Cyclicity repair, is bound to this
# tree; the older failed Cyclicity variants remain separately pinned controls.
BASE = "fd23f3c080c213cc4358dc2c8ba23f2926cde177"
CYCLICITY = "proof/PscVerif/PscVerif/Cyclicity.lean"
HISTORICAL_CYCLICITY = "de96945a8f40ecf2d0b47f9dfbc1775e5e701324"
MERGED_CYCLICITY = "a5e8f6577b58cc1ac9fbc051a39409491501b5e2"
CONDITIONAL_CYCLICITY = "13df97e4710d0a35d646f1417bfb352502a534cf"
PRIVATE_ENTRY_CYCLICITY = "880f5a47a139f565816efedc856a8628a6ad8973"
BASE_CYCLICITY = "03dba144aa6e62780636daa4ad8780b99bbc7840"
NORM_NUM_CYCLICITY = "03dba144aa6e62780636daa4ad8780b99bbc7840"
TWO_PASS_NORM_NUM_CYCLICITY = "efcf07c153d18dcd6e6e0f3dd31a09ffb443e3d7"
POST_EXPANSION_SIMP_CYCLICITY = "256cdf92057381ca33da93c18ebcd9290faf4248"
GUARDED_SIMP_CYCLICITY = "b18ecd64e3b5b396a055166253d82eeb605ee774"
PARENTHESIZED_GUARDED_SIMP_CYCLICITY = "871e40a52632cf6a9fd4185de86cd5534504e513"
RING_FIRST_CYCLICITY = "b7658535c1ee20f2eeed386c652b3af7fd10acf9"
SOLVE_FALLBACK_CYCLICITY = "eda23393dd0273c7248d00432eae3e7761d1dd48"
FIXED_CYCLICITY = "5f3552dfbf7fa2d46c2b5693e30e0c89686187f6"
PAPERLIB = "c563da3cfb34c6d5f92a43ef54308b0029b3ff4e"
ARCHIVE = "archive/2026-12-12/paperlib-native-g1"
STATIONARY = "archive/2026-12-12/paperlib-stationary-psc/PaperLibStationaryPSC.lean"
EXT = "PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum"
PINS = {
    "lean-toolchain": "00f848359b1cdaf7c12cd6b7acc5b4364752e154",
    "lake-manifest.json": "e479ef2b019d18bfda3b7efaea7d97f769c189a6",
    "LICENSE": "d645695673349e3947e8e5ae42332d0ac3164cd7",
    EXT + "/NativePacketRank.lean": "2bdf7ee401d67a852ead523a4ae2ca9309ea7722",
    EXT + "/NativeHistoryRank.lean": "88314eab2f77027d048e26e84ffbd66ceb423d7a",
    EXT + "/GeneralConjecture.lean": "6b703cdeb42a23572b71ffbb11abede0543f0cbf",
    EXT + "/Conjecture.lean": "273e6401329c87de92a11e237644d08fc8c7e61e",
    EXT + "/NativeFiniteComparison.lean": "935eb341d9af3b5f552d78ef424c33ddc0b7bcac",
    EXT + "/NativeIndependent.lean": "de88707c59bb78e993ec3cfdcab7be05a1e83953",
    EXT + "/CycleComparisonGrowth.lean": "c817dff426445d0ad78ff708334ae4c4f5f916dd",
    EXT + "/NativeFast.lean": "b109970a8a5cec95f18b80c2ed9e87c04a6bcbf3",
    EXT + "/NativeObservedCycle.lean": "3d9156f6631b582e8ede8705e42a7b113c11342a",
    EXT + "/ObservationProjectedPackets.lean": "e547316ee58e88e95f62eae6f69bb30351c35860",
    EXT + "/ProjectedPacketRegular.lean": "f987ac97e9a9ac73b5abb0d1fa2830679f19c84d",
    EXT + "/NativeFibres.lean": "df8aacc106717f3ea87993e1288ea1e65263a00c",
    EXT + "/Target.lean": "f4b238bcc96955838a53f77f812714b3fd819590",
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SMALL_RECEIPTS = {
    "PaperLib.Pisot.Native.psc_exists_small_cycle_from_regular_packets",
    "PaperLib.Pisot.Native.NativeTorusLift.psc_small_cycle_of_history",
    "PaperLib.Pisot.Native.psc_native_cycle_comparison",
    "PaperLib.Pisot.Native.psc_native_small_cycle",
    "PaperLib.Pisot.Native.psc_all_positive_parent_descendants",
}
WORD_RECEIPTS = {
    'Psc.ExternalStationary.column_incidence_agrees',
    'Psc.ExternalStationary.charpoly_agrees',
    'Psc.ExternalStationary.substitute_agrees',
    'Psc.ExternalStationary.iterate_agrees',
    'Psc.ExternalStationary.legal_word_agrees',
    'Psc.ExternalStationary.perron_length_agrees',
}

GEOMETRY_RECEIPTS = {
    'Psc.NativeG1Geometry.digitStep_of_literalOverlapChild',
    'Psc.NativeG1Geometry.overlapReach_packet_path',
    'Psc.NativeG1Geometry.diagonal_of_edgeCoincident',
    'Psc.NativeG1Geometry.all_blocks_terminate',
    'Psc.NativeG1Geometry.finite_bpa_terminal_of_all_blocks',
    'Psc.NativeG1Geometry.finite_bpa_full_of_all_blocks',
    'Psc.NativeG1Geometry.restricted_renewal_finite',
    'Psc.NativeG1Geometry.normalized_bpa_finite',
    'Psc.NativeG1Geometry.depth_zero_common_iff_diagonal',
}

NATIVE_RECEIPTS = {
    'Psc.ExternalG1.population_agrees',
    'Psc.ExternalG1.height_agrees',
    'Psc.ExternalG1.incidence_agrees',
    'Psc.ExternalG1.push_iterate_agrees',
    'Psc.ExternalG1.positive_parent_overlap',
    'Psc.ExternalG1.edge_descendant_of_occurrence',
    'Psc.ExternalG1.all_parent_edges_coincident',
    'Psc.ExternalG1.scaling_of_perron',
    'Psc.ExternalG1.all_source_diagonal',
    'Psc.ExternalG1.all_blocks_terminate',
    'Psc.ExternalG1.all_swap_seeds_terminate',
    'Psc.ExternalG1.finite_bpa_terminal',
    'Psc.ExternalG1.finite_bpa_full',
    'Psc.ExternalG1.nativePIP_upstream',
    'Psc.ExternalG1.native_stationary_G1',
    'Psc.ExternalG1.native_restricted_renewal_finite',
    'Psc.ExternalG1.native_normalized_bpa_finite',
}



def need(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def git(root: Path, *args: str) -> str:
    return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()


def git_blob(data: bytes) -> str:
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def read_tracked(root: Path, relative: str, pinned: str | None = None) -> bytes:
    data = (root / relative).read_bytes()
    h = git_blob(data)
    need(h == git(root, "rev-parse", f"HEAD:{relative}"), f"worktree drift: {relative}")
    if pinned is not None:
        need(h == pinned, f"source pin drift: {relative}")
    return data


def imports(source: str) -> list[str]:
    # PSC's actual canonical modules use explicit line-oriented imports.
    ret = []
    for line in source.splitlines():
        if re.match(r"^(?:(?:public|private|meta) )?import ", line):
            ret.extend(line.split("import ", 1)[1].split())
    return [s for s in ret if not s.startswith("--")]


def declarations_to_audit(source: str) -> set[str]:
    requested = re.findall(r"^#print axioms ([\w.]+)$", source, re.M)
    need(len(requested) == len(set(requested)) > 0, "missing or duplicate axiom declarations")
    return set(requested)


def audit_receipts(output: str, expected: set[str]) -> dict[str, list[str]]:
    actual = {}
    for name, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output, re.S):
        need(name not in actual, f"duplicate receipt {name}")
        actual[name] = sorted(x.strip() for x in body.split(",") if x.strip())
    for name in re.findall(r"'([^']+)' does not depend on any axioms", output):
        need(name not in actual, f"duplicate receipt {name}")
        actual[name] = []
    need(set(actual) == expected, f"receipt mismatch: missing {expected-set(actual)}, extra {set(actual)-expected}")
    for name, deps in actual.items():
        need(set(deps) <= AXIOMS, f"unapproved axiom(s) for {name}: {set(deps)-AXIOMS}")
    return actual


def check_candidate_code(source: str) -> None:
    # A lexical refusal complements, not replaces, recursive kernel receipts.
    need(not re.search(r"^\s*(?:axiom|opaque)\s|\b(?:sorry|admit|sorryAx|native_decide)\b", source, re.M),
         "candidate contains proof bypass")


def extraction_control(paperlib: Path, candidate: str) -> None:
    """Check the proof parcel, not merely the name of the upstream theorem."""
    original = (paperlib / (EXT + "/NativePacketRank.lean")).read_text()
    begin = "  let : CompactSpace (completePackets p c) :="
    finish = "  exact cut_cycle_excludes_disjoint_overlapping_parents"
    parcel = original[original.index(begin):original.index(finish)]
    # Every line of the actual small-cycle construction is retained.
    need(parcel in candidate, "changed pinned small-cycle proof parcel")
    precursor = original[original.index("  let : MetricSpace X :="):
                         original.index("  have hreg :")]
    need(precursor in candidate, "changed actual complete-packet observation precursor")
    need("(hpos : 0 < c)" in candidate, "lost positive fibre-rank requirement")
    need("exact ⟨C,hne,hcl,hsmall⟩" in candidate, "did not return the constructed small cycle")
    need("by_contra! hc" not in candidate and
         "exists_disjoint_parents_of_regular_packet" not in candidate,
         "rank > 1 contradiction reintroduced into positive-rank extraction")
    history = (paperlib / (EXT + "/NativeHistoryRank.lean")).read_text()
    history_parcel = history[history.index("  let : MeasurableSpace (NativeHistory hp hl) :="):
                             history.index("  have hle := native_packet_rank_le_one")]
    need(history_parcel in candidate, "changed pinned history/positive-fibre construction")
    need("d.historyHaar c hc hcard hdis" in candidate, "positive fibre cardinality not carried")
    general = (paperlib / (EXT + "/GeneralConjecture.lean")).read_text()
    comparison = general[general.index("  intro C D hne hC hD"):general.index("\n\n\nend PaperLib.Pisot.Native")]
    need(comparison in candidate, "changed pinned finite-independence comparison proof")
    comparison_start = candidate.index("theorem psc_native_cycle_comparison")
    comparison_header = candidate[comparison_start:
                                  candidate.index("    CycleNormComparison σ := by", comparison_start)]
    need("(hℓ : IsPerronLength σ β ℓ)" in comparison_header,
         "comparison binder does not match the pinned proof parcel")
    need("exists_common_descendant_of_small_cycle σ β ℓ hP hl" in candidate,
         "no actual common-descendant theorem consumption")
    print("PAPERLIB_SMALL_CYCLE_SOURCE_EXTRACTION_VERIFIED")


def word_binding_control(original: str, candidate: str) -> None:
    parcel = original[original.index("section Native"):
                      original.index("/-- The full stationary theorem")]
    need(parcel in candidate, "changed pinned PSC word/incidence/length dictionary")
    need("import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.Target"
         in candidate, "missing actual geometric target import")
    need(not re.search(r"^import .*PureDiscreteSpectrum(?:\.FullConjecture)?$",
                       candidate, re.M), "unneeded full stationary theorem import")
    need(declarations_to_audit(candidate) == WORD_RECEIPTS,
         "word dictionary receipt surface changed")
    print("PAPERLIB_WORD_DICTIONARY_SOURCE_EXTRACTION_VERIFIED")


def independent_controls(paperlib: Path, candidate: str, original: str, word: str) -> None:
    # Explicitly exercise rejection of a missing rank premise, modified proof
    # parcel, and a fake accepted receipt; these are provenance/kernel-gate
    # controls, not a numerical or geometric proof of G1.
    for bad in (
        candidate.replace("(hpos : 0 < c)", "(hpos : 1 < c)", 1),
        candidate.replace("let Y := samePhasePairs", "let Y := bogusSamePhasePairs", 1),
        candidate.replace("d.historyHaar c hc hcard hdis", "d.historyHaar c hcard hdis", 1),
        candidate.replace("(hℓ : IsPerronLength σ β ℓ) :\n    CycleNormComparison σ := by",
                          "(hl : IsPerronLength σ β ℓ) :\n    CycleNormComparison σ := by", 1),
    ):
        try:
            extraction_control(paperlib, bad)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted corrupt source extraction")
    for bad in (
        word.replace("theorem perron_length_agrees", "theorem perron_length_missing", 1),
        word.replace("import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.Target",
                     "import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum", 1),
    ):
        try:
            word_binding_control(original, bad)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted corrupt literal word dictionary")
    for log in (
        "'test' depends on axioms: [sorryAx]",
        "'test' depends on axioms: [PaperLib.megatheorem]",
        "'different' depends on axioms: [propext]",
        "'test' depends on axioms: [propext]\n 'test' does not depend on any axioms",
    ):
        try:
            audit_receipts(log, {"test"})
        except ValueError:
            pass
        else:
            raise AssertionError("accepted forged/bad receipt")
    need(audit_receipts("'test' depends on axioms: [propext, Classical.choice, Quot.sound]",
                        {"test"})["test"] == sorted(AXIOMS), "valid receipt refused")
    print("PAPERLIB_NATIVE_G1_INDEPENDENT_GATE_CONTROLS_PASSED")


def dependency_pin_control(psc: Path) -> None:
    """The exact 4.36-compatible dependency must replace all three earlier versions."""
    need(git(psc, "rev-parse", f"{HISTORICAL_BASE}:{CYCLICITY}") == HISTORICAL_CYCLICITY,
         "historical Cyclicity source pin changed")
    need(git(psc, "rev-parse", f"{MERGED_BASE}:{CYCLICITY}") == MERGED_CYCLICITY,
         "merged Cyclicity source pin mismatch")
    need(git(psc, "rev-parse", f"{PRIVATE_ENTRY_BASE}:{CYCLICITY}") == PRIVATE_ENTRY_CYCLICITY,
         "private-entry Cyclicity source pin mismatch")
    need(git(psc, "rev-parse", f"{BASE}:{CYCLICITY}") == BASE_CYCLICITY,
         "accepted-main Cyclicity source pin mismatch")
    read_tracked(psc, CYCLICITY, FIXED_CYCLICITY)
    for stale in (HISTORICAL_CYCLICITY, MERGED_CYCLICITY, CONDITIONAL_CYCLICITY,
                  PRIVATE_ENTRY_CYCLICITY, NORM_NUM_CYCLICITY, TWO_PASS_NORM_NUM_CYCLICITY, POST_EXPANSION_SIMP_CYCLICITY, GUARDED_SIMP_CYCLICITY,
                  PARENTHESIZED_GUARDED_SIMP_CYCLICITY, RING_FIRST_CYCLICITY,
                  SOLVE_FALLBACK_CYCLICITY):
        try:
            read_tracked(psc, CYCLICITY, stale)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted stale Cyclicity source pin")
    print("PAPERLIB_NATIVE_G1_COMPATIBILITY_SOURCE_PIN_VERIFIED")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--psc", type=Path, required=True)
    parser.add_argument("--paperlib", type=Path, required=True)
    parser.add_argument("--expected-head", required=True)
    parser.add_argument("--receipts", type=Path, required=True)
    parser.add_argument("--lake", default="lake")
    args = parser.parse_args()
    psc, paperlib = args.psc.resolve(), args.paperlib.resolve()
    receipt_dir = args.receipts.resolve()
    receipt_dir.mkdir(parents=True, exist_ok=True)
    need(git(psc, "rev-parse", "HEAD") == args.expected_head, "wrong PSC head")
    need(not git(psc, "status", "--porcelain"), "dirty PSC checkout")
    subprocess.run(["git", "-C", str(psc), "merge-base", "--is-ancestor", BASE, "HEAD"], check=True)
    dependency_pin_control(psc)
    need(git(paperlib, "rev-parse", "HEAD") == PAPERLIB, "wrong PaperLib head")
    need(not git(paperlib, "status", "--porcelain"), "dirty PaperLib checkout")
    for name, blob in PINS.items():
        read_tracked(paperlib, name, blob)
    need((paperlib / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0",
         "wrong Lean toolchain")
    need(not git(paperlib, "ls-files", "*.olean", "*.ilean"), "tracked PaperLib binary")
    need(not git(psc, "ls-files", "*.olean", "*.ilean"), "tracked native binary")
    manifest = json.loads((paperlib / "lake-manifest.json").read_text())
    for package in manifest["packages"]:
        path = paperlib / ".lake/packages" / package["name"].strip("«»")
        need(git(path, "rev-parse", "HEAD") == package["rev"], f"dependency pin drift: {path}")
        need(not git(path, "status", "--porcelain", "--untracked-files=no"), f"dirty dependency: {path}")
    build = paperlib / ".lake/build/lib/lean"
    need((build / "PaperLib").is_dir(), "PaperLib source build missing")
    # Fresh native/candidate build only: refuse stale local project artifacts.
    for path in (paperlib / "PscVerif", build / "PscVerif",
                 paperlib / "PaperLibG1WordBinding.lean", build / "PaperLibG1WordBinding.olean",
                 paperlib / "PaperLibG1SmallCycle.lean", build / "PaperLibG1SmallCycle.olean",
                 paperlib / "NativeG1Geometry.lean", build / "NativeG1Geometry.olean",
                 paperlib / "PaperLibG1Native.lean", build / "PaperLibG1Native.olean"):
        need(not path.exists(), f"nonfresh project artifact: {path}")

    station = read_tracked(psc, STATIONARY, "1fb9eb6f11cd76278c5b62bee7b73ba10fc2e276")
    word = read_tracked(psc, ARCHIVE + "/PaperLibG1WordBinding.lean")
    small = read_tracked(psc, ARCHIVE + "/PaperLibG1SmallCycle.lean")
    geometry = read_tracked(psc, ARCHIVE + "/NativeG1Geometry.lean")
    native = read_tracked(psc, ARCHIVE + "/PaperLibG1Native.lean")
    license_bytes = read_tracked(psc, ARCHIVE + "/PAPERLIB-LICENSE.txt", PINS["LICENSE"])
    need(license_bytes == (paperlib / "LICENSE").read_bytes(), "upstream license mismatch")
    for data in (word, small, geometry, native):
        check_candidate_code(data.decode())
    extraction_control(paperlib, small.decode())
    word_binding_control(station.decode(), word.decode())
    independent_controls(paperlib, small.decode(), station.decode(), word.decode())

    candidates = {"PaperLibG1WordBinding": word, "PaperLibG1SmallCycle": small,
                  "NativeG1Geometry": geometry, "PaperLibG1Native": native}
    seen = set()
    ordered: list[tuple[str, bytes, str]] = []

    def visit(module: str) -> None:
        if module in seen:
            return
        seen.add(module)
        need(re.fullmatch(r"PscVerif(?:\.\w+)+", module) is not None,
             f"unrecognized native import {module}")
        p = "proof/PscVerif/" + module.replace(".", "/") + ".lean"
        pinned = FIXED_CYCLICITY if p == CYCLICITY else git(psc, "rev-parse", f"{BASE}:{p}")
        data = read_tracked(psc, p, pinned)
        for dep in imports(data.decode()):
            if dep.startswith("PscVerif."):
                visit(dep)
        ordered.append((module, data, p))

    for data in candidates.values():
        for dep in imports(data.decode()):
            if dep.startswith("PscVerif."):
                visit(dep)
    need("PscVerif.BHPisotFiniteBPA" in seen, "native G1 consumer absent from dependency closure")
    need("PscVerif.Descendants" in seen, "actual terminal BPA graph absent")
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("LEAN_", "LAKE_", "MATHLIB_CACHE_"))}
    env.update(LAKE_CONFIG="", LAKE_CACHE_DIR="", LAKE_ARTIFACT_CACHE="false",
               LAKE_RESTORE_ARTIFACTS="false")
    compiler = subprocess.check_output([args.lake, "--no-cache", "env", "lean", "--version"],
                                       cwd=paperlib, env=env, text=True).strip()
    need("version 4.36.0" in compiler and "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in compiler,
         f"wrong Lean binary: {compiler}")
    print("PAPERLIB_NATIVE_G1_COMPILER", compiler)


    def compile_lean(module: str, data: bytes, *, warning_fatal: bool) -> str:
        name = module.replace(".", "/")
        source = paperlib / (name + ".lean")
        compiled = build / (name + ".olean")
        need(not source.exists() and not compiled.exists(), f"freshness lost: {module}")
        source.parent.mkdir(parents=True, exist_ok=True)
        compiled.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes(data)
        need(source.read_bytes() == data, f"copy mismatch: {module}")
        argv = [args.lake, "--no-cache", "env", "lean"]
        if module.startswith("PscVerif."):
            argv += ["-DautoImplicit=false", "-Dpp.unicode.fun=true"]
        if warning_fatal:
            argv += ["-DwarningAsError=true"]
        argv += ["-o", str(compiled.relative_to(paperlib)), str(source.relative_to(paperlib))]
        proc = subprocess.run(argv, cwd=paperlib, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (receipt_dir / (module + ".log")).write_text(proc.stdout)
        print(f"BUILD {module} {proc.returncode}", flush=True)
        if proc.returncode:
            print(proc.stdout, file=sys.stderr)
            raise RuntimeError(f"Lean build failed: {module}")
        need(compiled.is_file(), f"Lean did not emit olean: {module}")
        # Known pre-existing native linter warnings are allowed; never allow
        # any declaration to use sorry, even if a baseline module allowed it.
        need("declaration uses 'sorry'" not in proc.stdout, f"sorry used: {module}")
        return proc.stdout

    built = []
    for module, data, path in ordered:
        compile_lean(module, data, warning_fatal=False)
        built.append({"module": module, "source": path, "git_blob": git_blob(data),
                      "sha256": hashlib.sha256(data).hexdigest()})
    all_receipts = {}
    for module, data in candidates.items():
        requested = declarations_to_audit(data.decode())
        if module == "PaperLibG1WordBinding":
            need(requested == WORD_RECEIPTS, "word dictionary audit surface changed")
        if module == "PaperLibG1SmallCycle":
            need(requested == SMALL_RECEIPTS, "small-cycle audit surface changed")
        if module == "NativeG1Geometry":
            need(requested == GEOMETRY_RECEIPTS, "native geometry audit surface changed")
        if module == "PaperLibG1Native":
            need(requested == NATIVE_RECEIPTS, "native G1 audit surface changed")
        rec = audit_receipts(compile_lean(module, data, warning_fatal=True), requested)
        need(not (set(all_receipts) & set(rec)), "duplicate receipt across modules")
        all_receipts.update(rec)
        built.append({"module": module, "git_blob": git_blob(data),
                      "sha256": hashlib.sha256(data).hexdigest()})
    # Keep exact endpoints and dependency provenance in the artifact, not just a count.
    (receipt_dir / "native-g1-axioms.json").write_text(json.dumps(all_receipts, ensure_ascii=False,
                                                                  indent=2, sort_keys=True) + "\n")
    (receipt_dir / "native-g1-source-provenance.json").write_text(json.dumps({
        "base": BASE, "historical_native_base": HISTORICAL_BASE,
        "psc_head": args.expected_head, "paperlib": PAPERLIB,
        "compiler": compiler, "modules": built, "paperlib_pins": PINS, "axiom_count": len(all_receipts),
    }, indent=2, sort_keys=True) + "\n")
    # The temporary native/candidate copies are untracked in the external
    # checkout. No tracked file in either checkout may have changed.
    need(not git(paperlib, "status", "--porcelain", "--untracked-files=no"),
         "tracked PaperLib source changed")
    need(not git(psc, "status", "--porcelain"), "PSC source changed")
    print("PAPERLIB_NATIVE_G1_STANDARD_ONLY_RECEIPTS", len(all_receipts))
    print("PAPERLIB_NATIVE_G1_NATIVE_MODULES_REBUILT", len(ordered))


if __name__ == "__main__":
    main()
