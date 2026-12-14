#!/usr/bin/env python3
"""Materialize exact declaration slices. No proof changes, no project objects."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess

BASE = "ce761cb9b32f8fd6905454a1efb5386447e1e75e"
TREE = "463129c57190618bc9decef3ed7bd5ad8748e60a"
UP = "84f475a9b5fa8d0163fb2604c584fbd2ad70ce65"
UP_TREE = "675194eb56917e55656bda13c7b13f7594bd659f"
REVERSE = "archive/2026-12-11/best-peres-reverse-quantitative/BestPeresReverse.lean"
HASHES = {
  "Pisot/Words.lean": "56a7e6097edf2ce465dc813efbcccb961a8f52237b7336c9a3b7701fd1840ca3",
  "Pisot/Statement.lean": "16f8e7f66afc7bf124a6e20eb0281c36e13c47d0cba5bfa84a98a52cb6db8dec",
  REVERSE: "06e56a9d066e64e37061c5cf1b99535b1a205ae0359089ed4a27a4db0399ea0b",
}

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])

def sha(data):
    return hashlib.sha256(data).hexdigest()

def pin(repo, rev, tree):
    if git(repo, "rev-parse", rev + "^{commit}").decode().strip() != rev:
        raise ValueError("commit pin mismatch")
    if git(repo, "rev-parse", rev + "^{tree}").decode().strip() != tree:
        raise ValueError("tree pin mismatch")

def blob(repo, rev, path):
    data = git(repo, "show", f"{rev}:{path}")
    if sha(data) != HASHES[path]:
        raise ValueError("source hash mismatch: " + path)
    return data

def slice_between(data, start, stop):
    if data.count(start) != 1 or data.count(stop) != 1:
        raise ValueError("ambiguous source boundary")
    i, j = data.index(start), data.index(stop)
    if i >= j:
        raise ValueError("misordered source boundary")
    return data[i:j]

def parcels(words, reverse):
    prefix = slice_between(words, b"import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic",
                            "/-- §5, Lemma 5.1 [le:chainaction] setting. Integer lattice.".encode())
    metric = (b"import BestPeresTransfer\nimport Mathlib.Data.List.Sort\n"
              b"import Mathlib.Data.List.FinRange\nimport Mathlib.Data.Finset.Card\n\n"
              b"namespace Psc.BestPeresReverse\n"
              b"open Psc.Binomial Psc.OccurrenceNewborn Psc.OccurrenceTransport\n"
              b"open scoped BigOperators\n" +
              slice_between(reverse, b"section Tags\n", b"section Mass\n") +
              b"\nopen Psc.BestPeresTransfer\n" +
              slice_between(reverse, b"/-- Compare the transcribed indexed count",
                            b"/-- Actual positional packet;") +
              b"\nend Psc.BestPeresReverse\n")
    return {"Pisot/Words.lean": prefix + b"end Pisot\n",
            "BestPeresMetricParcel.lean": metric}

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--upstream", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    pin(args.repo, BASE, TREE)
    pin(args.upstream, UP, UP_TREE)
    words = blob(args.upstream, UP, "Pisot/Words.lean")
    blob(args.upstream, UP, "Pisot/Statement.lean")
    reverse = blob(args.repo, BASE, REVERSE)
    generated = parcels(words, reverse)
    expected = {
        "Pisot/Words.lean": "c2da2a3fdca72b61aae8b86e48b1fd6a34a9cfaad0756cac6e5d717ee6e7060e",
        "BestPeresMetricParcel.lean": "1764bdf0567fbd3ed7327d562de7dc542bc058db6a3e7e570cbba2292f0a9a25",
    }
    for path, data in generated.items():
        if sha(data) != expected[path]:
            raise ValueError(f"extracted source hash mismatch: {path} {sha(data)}")
    shutil.copytree(Path(__file__).parent / "native", args.out)
    for path, data in generated.items():
        dst = args.out / path
        dst.parent.mkdir(parents=True, exist_ok=True)
        with dst.open("xb") as f:
            f.write(data)
    print(json.dumps({"native": BASE, "native_tree": TREE, "upstream": UP,
                      "upstream_tree": UP_TREE, "source_hashes": HASHES,
                      "generated_hashes": expected}, indent=2))

if __name__ == "__main__":
    main()
