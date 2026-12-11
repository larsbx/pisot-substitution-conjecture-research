"""Narrowed-import replay of exact canonical Galois theorem declarations.

The canonical source imports the full Mathlib umbrella. Only the four
declarations through exists_conj are used here. Bodies are verbatim; no
axiom, replacement lemma, or change to the canonical source.
"""
import hashlib
from pathlib import Path
import sys

root, out = (Path(x).resolve() for x in sys.argv[1:])
src = root / "proof/PscVerif/PscVerif/GaloisOrbit.lean"
original = src.read_text()
a = original.index("namespace Psc.GaloisOrbit")
b = original.index("/-- Complex conjugation", a)
body = original[a:b]
assert "theorem exists_conj" in body
assert body.count("theorem ") == 3
out.parent.mkdir(parents=True, exist_ok=True)
out.write_text(
    "import Mathlib.Analysis.Complex.Polynomial.Basic\n"
    "import Mathlib.FieldTheory.Normal.Basic\n"
    "import Mathlib.FieldTheory.PolynomialGaloisGroup\n"
    "import Mathlib.Tactic.Ring\n"
    "-- Exact declaration slice: " + str(src.relative_to(root)) + " SHA256 "
    + hashlib.sha256(src.read_bytes()).hexdigest() + "\n"
    + body + "end Psc.GaloisOrbit\n"
)
