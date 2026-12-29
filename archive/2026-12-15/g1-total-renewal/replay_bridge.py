#!/usr/bin/env python3
"""Compose freshly rebuilt G1 and immutable renewal sources in one toolchain."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess

BASE = "524c41fa4ced0cb2951faa54dccf8d5a879ffd26"
ARCH = "archive/2026-12-15/g1-total-renewal"
G1 = "archive/2026-12-12/paperlib-native-g1"
ORDERED = "archive/2026-12-13/renewal-lean-reflection"
ENUM = "archive/2026-12-13/renewal-effective-enumeration"
ORDERED_HEAD = "f81b5b17246338a2238bbaecf56fd11fdda2489b"
ENUM_HEAD = "63b409d2da66bce971d2504fa84603ce3523d781"
BRIDGE_NAMES = {
    "Psc.G1Renewal." + name for name in (
        "enumeratePIP", "enumeratePIP_exact", "enumeratePIP_agrees",
        "reached_productive", "enumeratePIP_selected_hit",
        "enumeratePIP_capped_complete")
}

PACKET_NAMES = {
    "Psc.RenewalPacketBound." + name for name in (
        "zero_tileCut", "prepend_tileCut", "rank_tileCut", "common_tileCut",
        "rank_diagonal", "beta_le_imageBound", "primitive_ratio", "actual_length_bound",
        "certified_enumeration", "certified_selected_hit", "primitiveCheck_iff")
}
RANK_NAMES = {
    "Psc.G1RankedCover." + name for name in (
        "hit_of_path", "rank_of_paths", "native_ranked_cover", "native_track_budget",
        "mixed_zero_refused", "trapped_refused")
}


def main():
    p = argparse.ArgumentParser()
    for name in ("psc", "paperlib", "ordered", "enumeration", "g1-receipts", "receipts"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--expected-head", required=True)
    a = p.parse_args()
    for name in ("psc", "paperlib", "ordered", "enumeration", "g1_receipts", "receipts"):
        setattr(a, name, getattr(a, name).resolve())
    a.receipts.mkdir(parents=True, exist_ok=True)
    g = runpy.run_path(str(a.psc / G1 / "replay_lean.py"))
    need, git, read = g["need"], g["git"], g["read_tracked"]
    audit = g["audit_receipts"]
    need(git(a.psc, "rev-parse", "HEAD") == a.expected_head, "PSC head drift")
    need(git(a.paperlib, "rev-parse", "HEAD") == g["PAPERLIB"], "PaperLib head drift")
    for root, head in ((a.ordered, ORDERED_HEAD), (a.enumeration, ENUM_HEAD)):
        need(git(root, "rev-parse", "HEAD") == head, "upstream candidate head drift")
        need(not git(root, "status", "--porcelain"), "dirty upstream candidate")
    read(a.psc, G1 + "/PaperLibG1Native.lean", "8051c1e0ffde4aa4dc853bc96c611c619efa29da")
    provenance = json.loads((a.g1_receipts / "native-g1-source-provenance.json").read_text())
    receipts = json.loads((a.g1_receipts / "native-g1-axioms.json").read_text())
    expected = set().union(*(g[k] for k in ("WORD_RECEIPTS", "SMALL_RECEIPTS",
                                           "GEOMETRY_RECEIPTS", "NATIVE_RECEIPTS")))
    need(set(receipts) == expected and len(receipts) == 37, "G1 receipt inventory drift")
    need(all(set(v) <= g["AXIOMS"] for v in receipts.values()), "nonstandard G1 receipt")
    need(provenance["psc_head"] == a.expected_head and provenance["paperlib"] == g["PAPERLIB"],
         "G1 replay source mismatch")
    build = a.paperlib / ".lake/build/lib/lean"
    for module in ("PaperLibG1Native", "PscVerif/Termination"):
        need((build / (module + ".olean")).is_file(), "missing fresh G1 dependency: " + module)
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_", "MATHLIB_CACHE_"))}
    env.update(LAKE_CONFIG="", LAKE_CACHE_DIR="", LAKE_ARTIFACT_CACHE="false",
               LAKE_RESTORE_ARTIFACTS="false")
    argv = ["lake", "--no-cache", "env", "lean", "-j1", "-DautoImplicit=false", "-DwarningAsError=true"]
    built = []
    def compile_module(name, root, path, blob=None, run_args=None):
        data = read(root, path, blob)
        original = data
        if name == "RenewalReflection":
            # Lean 4.36 names the strong-induction recursor alternative ind.
            # Only these two exact case labels may differ from the pinned
            # native 4.34 source. Keep both source identities in the receipt.
            old = b"  induction n using Nat.strong_induction_on generalizing e with\n  | h n ih =>"
            new = b"  induction n using Nat.strong_induction_on generalizing e with\n  | ind n ih =>"
            need(data.count(old) == 2, "unexpected strong-induction source")
            data = data.replace(old, new)
            need(data.replace(new, old) == original, "non-label compatibility drift")
        if name == "PacketLengthBound":
            # Same Lean 4.34 -> 4.36 recursor-label change, without generalizing e.
            old = b"    induction n using Nat.strong_induction_on with\n    | h n ih =>"
            new = b"    induction n using Nat.strong_induction_on with\n    | ind n ih =>"
            need(data.count(old) == 2, "unexpected packet induction source")
            data = data.replace(old, new)
            need(data.replace(new, old) == original, "packet compatibility drift")
        g["check_candidate_code"](data.decode())
        source, out = a.paperlib / (name + ".lean"), build / (name + ".olean")
        need(not source.exists() and not out.exists(), "stale bridge source/artifact: " + name)
        source.write_bytes(data)
        need(source.read_bytes() == data, "source copy mismatch")
        command = argv + (["-o", str(out.relative_to(a.paperlib)), source.name] if run_args is None
                          else ["--run", source.name, *run_args])
        result = subprocess.run(command, cwd=a.paperlib, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = a.receipts / (name + ".log")
        log.write_text(result.stdout)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        if run_args is None:
            need(out.is_file(), "missing compiled module")
        built.append({"module": name, "source": path, "git_blob": g["git_blob"](original),
                      "compiled_git_blob": g["git_blob"](data),
                      "original_sha256": hashlib.sha256(original).hexdigest(),
                      "sha256": hashlib.sha256(data).hexdigest()})
        return log
    ref = compile_module("RenewalReflection", a.ordered, ORDERED + "/RenewalReflection.lean",
                         "436fc957039f14d2d0edcbfac38b71af179fe726")
    dec = compile_module("DecodeRenewal", a.ordered, ORDERED + "/DecodeRenewal.lean",
                         "d42fa35b1f5bb339ac1d1338721f9b13d8988d46")
    en = compile_module("NativeEnumeration", a.enumeration, ENUM + "/NativeEnumeration.lean",
                        "5396522528f1d833197a7546838c1db2976c7bb5")
    for root, path, blob, logs in (
        (a.ordered, ORDERED + "/check_receipts.py", "ae8ccebfe787562fae07dce895bdc0656dcab922", (ref, dec)),
        (a.enumeration, ENUM + "/check_receipts.py", "23c56c4517c6d6cddc12d1769f6e4461c8e9c301", (en,))):
        read(root, path, blob)
        subprocess.run(["python3", str(root / path), *map(str, logs)], check=True)
    bridge = compile_module("G1TotalRenewal", a.psc, ARCH + "/G1TotalRenewal.lean")
    audited = audit(bridge.read_text(), BRIDGE_NAMES)
    packet = compile_module("PacketLengthBound", a.psc,
                            "archive/2026-12-13/renewal-packet-length-bound/PacketLengthBound.lean",
                            "28ac41cee8876233dd468089c318b33bab8dca70")
    packet_audit = audit(packet.read_text(), PACKET_NAMES)
    ranked = compile_module("G1RankedCover", a.psc, ARCH + "/G1RankedCover.lean")
    rank_audit = audit(ranked.read_text(), RANK_NAMES)
    print("G1_RANKED_COVER_STANDARD_ONLY_RECEIPTS", len(packet_audit), len(rank_audit))
    # Reuse the independent finite fixtures; they test the same executable
    # core by the proof-irrelevance theorem, not PIP screening of each fixture.
    oracle = "oracles/python/renewal_certificate.py"
    read(a.psc, oracle, "cc977f7aa3da6c9f32e28dc10b1a9841dc4f15b8")
    controls = ORDERED + "/make_controls.py"
    read(a.ordered, controls, "925741da2c965cbcb46dece367cb7a158c5583fc")
    fixtures = a.receipts / "fixtures"
    subprocess.run(["python3", str(a.ordered / controls), str(a.psc / oracle), str(fixtures)], check=True)
    replay = compile_module("ReplayEnumeration", a.enumeration, ENUM + "/ReplayEnumeration.lean",
                            "a96b9fa200729f06da28902471e88f45ca46c1d8", [str(fixtures)])
    lines = replay.read_text().splitlines()
    need(sum(x.startswith("EXACT ") for x in lines) == 3, "missing exact finite controls")
    need(sum(x.startswith("REFUSE short-fuel ") for x in lines) == 2, "missing fuel refusals")
    need("WORD-ENVELOPE 6 exact controls" in lines, "missing word controls")
    for root in (a.psc, a.paperlib, a.ordered, a.enumeration):
        need(not git(root, "status", "--porcelain", "--untracked-files=no"), "tracked source drift")
    (a.receipts / "bridge-provenance.json").write_text(json.dumps({
        "psc_head": a.expected_head, "paperlib": g["PAPERLIB"],
        "ordered_head": ORDERED_HEAD, "enumeration_head": ENUM_HEAD,
        "g1_receipts": len(receipts), "bridge_receipts": audited, "modules": built,
        "packet_receipts": packet_audit, "rank_receipts": rank_audit,
    }, indent=2, sort_keys=True) + "\n")
    print("G1_TOTAL_RENEWAL_STANDARD_ONLY_RECEIPTS", len(audited))

if __name__ == "__main__":
    main()
