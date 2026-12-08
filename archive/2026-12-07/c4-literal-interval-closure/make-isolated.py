"""Generate the small exact-source replay used for this increment.

This is a proof build/source assembly helper, not an executable mathematical
oracle. Original project and archive declarations are not replaced by stubs.
"""
from pathlib import Path
import hashlib
import re
import sys

root, project, out = (Path(s).resolve() for s in sys.argv[1:])
src = root / "archive/2026-12-07/c4-literal-interval-closure"
out.mkdir(parents=True, exist_ok=True)
(out / "PscVerif").mkdir(exist_ok=True)

def group(entries, destination, redirect=None):
    """Keep source command bodies and wrap each in a scoped section."""
    redirect = redirect or {}
    names = {name for name, _ in entries}
    imports, bodies = [], []
    for name, path in entries:
        source = path.read_text()
        lines = source.splitlines(keepends=True)
        assert not any(re.fullmatch(r"\s*(module|prelude)\s*", l) for l in lines), path
        body = []
        for line in lines:
            im = re.fullmatch(r"import\s+(\S+)\s*", line)
            if not im:
                body.append(line)
                continue
            m = im.group(1)
            if m in names:
                continue
            m = redirect.get(m, m)
            if m not in imports:
                imports.append(m)
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        bodies.append(f"-- BEGIN {name} sha256={digest}\nsection\n"
                      + "".join(body) + f"\nend\n-- END {name}\n")
    destination.write_text(
        "/- Exact source-body replay; grouped imports, no stub declarations. -/\n"
        + "".join(f"import {m}\n" for m in imports)
        + "\n" + "\n".join(bodies)
    )

def project_module(name):
    return "PscVerif." + name, project / "PscVerif" / (name + ".lean")

group([project_module(n) for n in [
    "PeriodicPartner", "PeriodicPartnerDynamics", "PeriodicPartnerCollapse",
    "PeriodicPartnerAsymptotic", "PeriodicPartnerDichotomy", "PeriodicPartnerHull",
    "PeriodicPartnerHullContinuity", "PeriodicPartnerLocalTopology"]],
    out / "PscVerif/PeriodicPartnerLocalTopology.lean")

group([project_module(n) for n in [
    "PeriodicPartnerFixedPointParity", "GraphCohomology", "BargeDiamondModel",
    "BargeDiamondRelative"]],
    out / "PscVerif/BargeDiamondRelative.lean",
    {"PscVerif.PeriodicPartner": "PscVerif.PeriodicPartnerLocalTopology"})

# Exact predecessor types and finite operations, without a topology axiom.
bond = (root / "archive/2026-12-07/c4-stack-bonding/C4StackBondingClosure.lean").read_text()
stars = (root / "archive/2026-12-05/h4-topology/H4OpenStars.lean").read_text()
a = bond.index("namespace Psc.C4OrientedTrace")
b = bond.index("end Psc.C4OrientedTrace", a) + len("end Psc.C4OrientedTrace")
i = stars.index("abbrev I :=")
j = stars.index("\n", stars.index("def oneI", i))
c = bond.index("/-- The occurrence word, together with its vertex map and composability. -/")
d = bond.index("variable {K : Type*} [TopologicalSpace K]", c)
(out / "C4StackBondingClosure.lean").write_text(
    "import PscVerif.BargeDiamondRelative\n"
    "import Mathlib.Tactic.Linarith\nimport Mathlib.Tactic.Ring\n"
    "import Mathlib.Tactic.FieldSimp\nimport Mathlib.Tactic.NormNum\n\n"
    "namespace Psc.H4OpenStars\nopen Set\n" + stars[i:j]
    + "\nend Psc.H4OpenStars\n\n" + bond[a:b]
    + "\nnamespace Psc.C4GraphPathCech\n"
    "open Function Set Module Psc.GraphCohomology Psc.C4OrientedTrace\n"
    "variable {V E : Type*} [Fintype V] [Fintype E] (s t : E→V)\n"
    + bond[c:d] + "end Psc.C4GraphPathCech\n"
)

# Actual previous IntervalCertificate and its word-equality theorem.
# Exclude only its later geometry-dependent stable-uniqueness consumer.
cert = (root / "archive/2026-12-06/c4-twin-transport/C4StackPathBinding.lean").read_text()
c = cert.index("abbrev PolyWord")
d = cert.index("variable {S : LengthSubst", c)
(out / "C4StackPathBinding.lean").write_text(
    "import PscVerif.PeriodicPartnerGradedLift\n\n"
    "namespace Psc.C4StackPathBinding\nopen Function Set MonoidAlgebra\n"
    "open Psc.PeriodicPartnerGradedLift Psc.PeriodicPartnerStackWordRigidity\n"
    + cert[c:d] + "\nend Psc.C4StackPathBinding\n"
)

def audit_tail(module):
    lines = (src / f"Audit{module}.lean").read_text().splitlines(keepends=True)
    assert lines[0].strip() == f"import {module}", module
    assert all(line.startswith("#print axioms ") for line in lines[1:] if line.strip())
    return "".join(lines[1:])

for m in ["C4ActualLegalCollars", "C4BDAnnihilator", "C4LiteralTrace", "C4IntervalLabels"]:
    (out / f"{m}.lean").write_bytes((src / f"{m}.lean").read_bytes() + audit_tail(m).encode())
    assert (out / f"{m}.lean").read_bytes().startswith((src / f"{m}.lean").read_bytes())

mods = [
    "C4DegreeOneBinding", "C4DecoratedTraces", "C4GraphSpectralTransfer",
    "C4SingletonTransience", "C4HullIntervalTheorem"
]
group([(m, src / (m + ".lean")) for m in mods], out / "C4GeometryCombined.lean")
with (out / "C4GeometryCombined.lean").open("a") as f:
    for m in mods:
        f.write(audit_tail(m))
(out / "AuditCombined.lean").write_text("".join(audit_tail(m) for m in mods))
