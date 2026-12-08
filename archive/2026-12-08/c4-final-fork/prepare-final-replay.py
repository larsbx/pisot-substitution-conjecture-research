"""Source preparation for the final periodic stable fork.

Full canonical modules and the retained geometry review are compiled verbatim.
Only three earlier archive modules are restricted to exact declaration bodies;
their bytes and generated outputs are checked. This is replay orchestration,
not an executable mathematical kernel.
"""
from pathlib import Path
import hashlib
import re
import shutil
import sys

root, project, out, trace = [Path(p).resolve() for p in sys.argv[1:]]
src = root / "archive/2026-12-08/c4-final-fork"
modules = out / "modules"
modules.mkdir(parents=True)
pred = set()
new = set()
seen = set((trace / "project-order.txt").read_text().splitlines())
order = []


def section(path, start, end):
    pred.add(path)
    s = path.read_text()
    a = s.index(start)
    b = s.index(end, a)
    assert a < b
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    return f"-- Verbatim source: {path.relative_to(root)} SHA256 {digest}\n" + s[a:b]


def visit(name):
    if name in seen:
        return
    rel = Path(name.replace(".", "/") + ".lean")
    p = root / "proof/PscVerif" / rel
    t = p.read_text()
    pred.add(p)
    assert p.read_bytes() == (project / rel).read_bytes(), f"source mismatch: {rel}"
    for imp in re.findall(r"^import\s+(PscVerif\.[\w.]+)", t, re.M):
        visit(imp)
    seen.add(name)
    order.append(name)


for target in ["CoincidenceRankFoundations", "PeriodicPartnerHullPatches"]:
    visit("PscVerif." + target)
assert len(order) == 19, order
(out / "project-order.txt").write_text("\n".join(order) + "\n")
(out / "all-project-order.txt").write_text((trace / "project-order.txt").read_text()
                                           + "\n".join(order) + "\n")
assert len(seen) == 51

def copy(path):
    new.add(path)
    shutil.copyfile(path, modules / path.name)


geometry = ["C4TrackExpansion", "C4TrackPairRecovery", "C4StrictTrackRealization",
            "C4PeriodicTrackFibre", "C4StrictPeriodicFork", "C4PoweredTrackFibre",
            "C4PoweredStrictTrack", "C4TrackControls", "C4StrictTrackCounting"]
for name in geometry:
    copy(src / "prior-geometry" / (name + ".lean"))

prev = root / "archive/2026-12-06/c4-twin-transport"
closed = prev / "C4ClosedFibre.lean"
rank = prev / "C4RankTwoAnchor.lean"
assembly = root / "archive/2026-12-07/c4-graded-paths/C4StrictAssembly.lean"

(modules / "C4ClosedFibre.lean").write_text("""import PscVerif.PeriodicPartnerLocalRealization

namespace Psc.C4ClosedFibre
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalRealization
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S:=S)))
""" + section(closed, "/-- Disjointness of actual tiles", "theorem isClosed_rel")
    + "\nend Psc.C4ClosedFibre\n")

(modules / "C4RankTwoAnchor.lean").write_text("""import C4ClosedFibre

namespace Psc.C4RankTwoAnchor
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalRealization
open Psc.C4ClosedFibre
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S:=S)))
""" + section(rank, "/-- Forward-stable disjointness", "theorem stable_isClosed")
    + "\n" + section(rank, "theorem toHull_iterate", "/-- By compactness, a pair")
    + "\nend Psc.C4RankTwoAnchor\n")

(modules / "C4StrictAssembly.lean").write_text("""import C4RankTwoAnchor
import PscVerif.CoincidenceRankFoundations
import PscVerif.StrictSystemCore

namespace Psc.C4StrictAssembly
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerRealization Psc.CoincidenceRank
open Psc.C4RankTwoAnchor Psc.StrictSystem
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S:=S)))
""" + section(assembly, "/-- Two distinct actual stable companions", "variable (hβ")
    + "\nend Psc.C4StrictAssembly\n")

slices = ["C4ClosedFibre", "C4RankTwoAnchor", "C4StrictAssembly"]
final = ["C4FinalPeriodicFork", "C4FinalForkBinding", "C4PartitionSeams",
         "C4LegalStrictRestriction"]
for name in final:
    copy(src / (name + ".lean"))
(out / "module-order.txt").write_text("\n".join(geometry + slices + final) + "\n")
audits = [("geometry", src / "prior-geometry", "AuditC4PeriodicTrackGeometry"),
          ("geometry", src / "prior-geometry", "AuditC4StrictTrackCounting"),
          ("consumer", src, "AuditC4ForkConsumers")] + [
          ("final", src, "Audit"+name) for name in final]
for tag, folder, name in audits:
    copy(folder / (name + ".lean"))
(out / "audit-order.txt").write_text("".join(f"{tag} {name}\n" for tag, _, name in audits))
for p in (root / "archive/2026-12-08/c4-trace-cofactor/evidence").glob("*.sha256"):
    if p.name in ("source.sha256", "predecessors.sha256", "generated.sha256"):
        pred.add(p)
for p in (root / "proof/PscVerif/lean-toolchain",
          root / "proof/PscVerif/lake-manifest.json",
          root / "proof/PscVerif/lakefile.toml"):
    pred.add(p)
    assert p.read_bytes() == (project / p.name).read_bytes()
pred.add(root / "archive/2026-12-02/padded-obstruction/check_receipts.py")
(out / "predecessor-inputs.txt").write_text("".join(str(p.relative_to(root))+"\n"
    for p in sorted(pred)))
(out / "new-inputs.txt").write_text("".join(str(p.relative_to(root))+"\n"
    for p in sorted(new)))
