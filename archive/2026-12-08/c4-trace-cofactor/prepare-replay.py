"""Byte-bound predecessor preparation for the deductive replay.

No numerical computation, theorem stubs, or new mathematical kernel.
Two isolated modules use verbatim declaration bodies from pinned sources;
only imports/scoping are narrowed. Everything else is copied/compiled in full.
"""
from pathlib import Path
import hashlib
import re
import sys

root, project, out = [Path(p).resolve() for p in sys.argv[1:]]
src = root / "archive/2026-12-08/c4-trace-cofactor"
prev = root / "archive/2026-12-07"
modules = out / "modules"
slices = out / "slices/PscVerif"
modules.mkdir(parents=True)
slices.mkdir(parents=True)
predecessors = set()
new_inputs = set()
project_order = []
seen = set()


def source(path):
    predecessors.add(path)
    return path.read_text()


def copy_from(path, is_new=False):
    (new_inputs if is_new else predecessors).add(path)
    (modules / path.name).write_bytes(path.read_bytes())


def section(path, start, end, include_end=False):
    s = source(path)
    a = s.index(start)
    b = s.index(end, a)
    if include_end:
        b += len(end)
    assert a < b
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    return f"-- Verbatim source: {path.relative_to(root)} SHA256 {digest}\n" + s[a:b] + "\n"


def visit(name):
    if name in seen:
        return
    rel = Path(name.replace(".", "/") + ".lean")
    p = root / "proof/PscVerif" / rel
    t = source(p)
    assert p.read_bytes() == (project / rel).read_bytes(), f"source mismatch: {rel}"
    for imp in re.findall(r"^import\s+(PscVerif\.[\w.]+)", t, re.M):
        visit(imp)
    seen.add(name)
    project_order.append(name)


for target in ("ParikhRank", "StrictSystemCore",
               "PeriodicPartnerFixedPointClassification", "PeriodicPartnerGradedLift"):
    visit("PscVerif." + target)
assert len(project_order) == 32, project_order
(out / "project-order.txt").write_text("\n".join(project_order) + "\n")

# Exact needed abstract quotient declarations, including the matrix restriction.
# The omitted signed/Perron/control portions pull the Mathlib umbrella, with no
# bearing on this proof. No body is replaced by an axiom.
kc = root / "proof/PscVerif/PscVerif/KernelCofactor.lean"
(slices / "KernelCofactor.lean").write_text("""import PscVerif.ParikhRank
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

namespace Psc.KernelCofactor
open Matrix Polynomial
""" + section(kc, "section Quotient", "end Quotient", True) + "\n"
    + section(kc, "section Matrix", "/-- **(a), converse**")
    + "end Matrix\nend Psc.KernelCofactor\n")

# Same verbatim degree-one / interval helpers used by #700's make-leading.py.
iv = prev / "c4-literal-interval-closure"
q = section(iv / "C4IntervalLabels.lean", "/-- A ring homomorphism preserves",
            "variable {C E : Type}")
g = section(iv / "C4DegreeOneBinding.lean", "def letterVec", "section Certificate")
(modules / "C4DegreeOneBinding.lean").write_text("""import C4WordLift
import C4WordOperators
import C4StrictDefectWall
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Psc.C4IntervalLabels
open Function Polynomial Module MonoidAlgebra
open Psc.C4TruncatedTop Psc.C4WordLift
open Psc.PeriodicPartnerStackWordRigidity Psc.PeriodicPartnerGradedLift
""" + q + """end Psc.C4IntervalLabels

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Psc.C4DegreeOneBinding
open Function Polynomial Module Matrix
open Psc.C4TensorSpectrum Psc.C4TruncatedTop Psc.C4WordLift
open Psc.C4CollaredSpectrum Psc.C4WordOperators Psc.C4IntervalLabels
open Psc.PeriodicPartnerGradedLift Psc.PeriodicPartnerStackWordRigidity
""" + g + "end Psc.C4DegreeOneBinding\n")

old_groups = [
    (prev / "c4-stack-spectrum", ["C4SpectralAlgebra", "C4TensorSpectrum", "C4SpectrumControls"]),
    (prev / "c4-graded-paths", ["C4CollaredSpectrum", "C4StrictDefectWall", "C4LiftTower",
                              "C4TruncatedTop", "C4TensorAction", "C4WordOperators", "C4WordLift"]),
    (prev / "c4-strict-leading-defect", ["C4StrictLeadingDefect", "C4StrictLiteralBinding",
                                      "C4PeriodicForkGate", "C4PowerSumBound", "C4ActualPeriodicCounting"]),
]
order = []
for folder, names in old_groups:
    if folder.name == "c4-strict-leading-defect":
        order.append("C4DegreeOneBinding")
    for m in names:
        copy_from(folder / f"{m}.lean")
        order.append(m)

new_modules = ["C4TracePower", "C4IntegralCofactor", "C4PoweredStrictCofactor",
               "C4PoweredTraceIdentity", "C4ActualPoweredCounting", "C4LiteralTrackPlacement",
               "C4LiteralTrackLegality", "C4TraceCofactorControls"]
for m in new_modules:
    copy_from(src / f"{m}.lean", True)
    order.append(m)
(out / "module-order.txt").write_text("\n".join(order) + "\n")

audit_groups = [
    ("pure", old_groups[0][0], ["AuditC4TensorPure", "AuditC4SpectrumControls"]),
    ("pure", old_groups[1][0], ["Audit" + n for n in old_groups[1][1]]),
    ("strict", old_groups[2][0], ["AuditC4StrictLeadingDefect", "AuditC4StrictLiteralBinding",
                                  "AuditC4PeriodicForkGate", "AuditC4PowerSumBound"]),
    ("actual", old_groups[2][0], ["AuditC4ActualPeriodicCounting"]),
    ("dependency", src, ["AuditC4TraceDependencies"]),
    ("new", src, ["Audit" + n for n in new_modules]),
]
audit_order = []
for tag, folder, names in audit_groups:
    for m in names:
        copy_from(folder / f"{m}.lean", folder == src)
        audit_order.append(f"{tag} {m}")
(out / "audit-order.txt").write_text("\n".join(audit_order) + "\n")
for p in [root / "proof/PscVerif/lean-toolchain", root / "proof/PscVerif/lake-manifest.json",
          root / "proof/PscVerif/lakefile.toml"]:
    assert p.read_bytes() == (project / p.name).read_bytes(), p
    predecessors.add(p)
predecessors.add(root / "archive/2026-12-02/padded-obstruction/check_receipts.py")
(out / "predecessor-inputs.txt").write_text("".join(str(p.relative_to(root))+"\n"
    for p in sorted(predecessors)))
(out / "new-inputs.txt").write_text("".join(str(p.relative_to(root))+"\n"
    for p in sorted(new_inputs)))
