"""Generate minimal exact-source groups for the new proofs."""
from pathlib import Path
import re,hashlib,sys
root=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
src=root/'archive/2026-12-07/c4-physical-witnesses'
base=root/'archive/2026-12-07/c4-literal-interval-closure'
project=root/'proof/PscVerif/PscVerif'
sp=root/'archive/2026-12-07/c4-graded-paths'
tw=root/'archive/2026-12-06/c4-twin-transport'
st=root/'archive/2026-12-07/c4-stack-bonding'
h4=root/'archive/2026-12-05/h4-topology'

def take(path,start,end):
    t=path.read_text()
    a=t.index(start);b=t.index(end,a)
    return f'-- Exact extract {path.relative_to(root)} SHA256 {hashlib.sha256(path.read_bytes()).hexdigest()}\n'+t[a:b]+'\n'

def body(path):
    t=path.read_text()
    return f'-- Exact body {path.relative_to(root)} SHA256 {hashlib.sha256(path.read_bytes()).hexdigest()}\n'+re.sub(r'^import \S+\s*$', '', t, flags=re.M)+'\n'

def audit(m):
    p=src/('Audit'+m+'.lean')
    return re.sub(r'^import \S+\s*$', '', p.read_text(),flags=re.M) if p.exists() else ''

triple= 'namespace Psc.C4CollaredSpectrum\n'+take(sp/'C4CollaredSpectrum.lean','abbrev Triple','def leftSeam')+'end Psc.C4CollaredSpectrum\n'
legal='namespace Psc.C4ActualLegalCollars\nopen Set Function\nopen Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst\nopen Psc.PeriodicPartnerLocalTopology Psc.C4CollaredSpectrum\n'+take(base/'C4ActualLegalCollars.lean','variable {α : Type*}', '/-- Ordered decorated child occurrences')+'end Psc.C4ActualLegalCollars\n'
I='namespace Psc.H4OpenStars\nopen Set\n'+take(h4/'H4OpenStars.lean','abbrev I :=','abbrev Cells')+'end Psc.H4OpenStars\n'
trace=take(st/'C4StackBondingClosure.lean','namespace Psc.C4OrientedTrace','namespace Psc.C4ActualFlowPaths')
literal=take(base/'C4LiteralTrace.lean','namespace Psc.C4LiteralTrace','/-- Source inflation acts')+'end Psc.C4LiteralTrace\n'
seams='namespace Psc.PeriodicPartnerFixedPointHull\nopen Function Set Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst\nvariable {α : Type*} (S : LengthSubst α) [Fintype α]\n'+take(project/'PeriodicPartnerFixedPointHull.lean','/-- A legal seam is a pair','variable [DecidableEq α]')+'end Psc.PeriodicPartnerFixedPointHull\n'
# Actual literal hull construction, up through centred agreement.
hull='namespace Psc.PeriodicPartnerHull\nopen Function Set\n'+take(project/'PeriodicPartnerHull.lean','structure LengthSubst','/-! ## Local laws of agreement')+'end LengthSubst\nend Psc.PeriodicPartnerHull\n'
local='namespace Psc.PeriodicPartnerLocalTopology\nopen Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst\nvariable {α : Type*} (S : LengthSubst α)\n'+take(project/'PeriodicPartnerLocalTopology.lean','@[ext] structure LocalHull','/-- The translation chart')+take(project/'PeriodicPartnerLocalTopology.lean','/-- Translation on the ordinary local hull.','@[simp] theorem translate_zero')+'end Psc.PeriodicPartnerLocalTopology\n'
common_imports='import Mathlib.Basic.Real.Basic\nimport Mathlib.Algebra.Order.GroupWithZero.Basic\nimport Mathlib.Algebra.Order.Archimedean.Basic\nimport Mathlib.Data.Fintype.Pi\nimport Mathlib.Data.Fintype.Prod\nimport Mathlib.Algebra.Order.BigOperators.Group.List\nimport Mathlib.Data.Fin.VecNotation\nimport Mathlib.Dynamics.PeriodicPts.Lemmas\nimport Mathlib.Tactic.Linarith\nimport Mathlib.Tactic.Ring\nimport Mathlib.Tactic.FieldSimp\nimport Mathlib.Tactic.NormNum\n'
# Reuse the previously grouped actual hull when requested. Otherwise
# compile the complete literal carrier definitions and proofs needed here.
use_prior = '--prior-hull' in sys.argv[3:]
imports=common_imports
hull_body=hull+local
if use_prior:
    imports='import PscVerif.PeriodicPartnerLocalTopology\n'+common_imports
    hull_body=''
(out/'PathSelectionIsolated.lean').write_text(imports+'\n'+hull_body+triple+legal+I+trace+literal+seams+body(src/'C4PhysicalPathSelection.lean')+audit('C4PhysicalPathSelection'))
# Only the literal degree-one source (letterVec + sum_letterVec) is needed.
matrix='namespace Psc.C4CollaredSpectrum\nopen Matrix\nvariable {E : Type*} [Fintype E] [DecidableEq E]\n'+take(sp/'C4CollaredSpectrum.lean','/-- Columns count every occurrence','theorem sum_basis_count')+'end Psc.C4CollaredSpectrum\n'
degree='namespace Psc.C4DegreeOneBinding\nopen Matrix\n'+take(base/'C4DegreeOneBinding.lean','def letterVec','/-- Degree-one ordered indices')+take(base/'C4DegreeOneBinding.lean','theorem sum_letterVec','theorem raw_additive')+'end Psc.C4DegreeOneBinding\n'
powers='namespace Psc.C4ActualEigenphases\nopen Function Set Matrix Polynomial Module\n'+take(tw/'C4ActualEigenphases.lean','/-- An irreducible cubic root','/-- Irreducible incidence forces')+'end Psc.C4ActualEigenphases\n'
lattice='namespace Psc.PeriodicPartnerRealization\nopen Function Set Matrix\n'+take(project/'PeriodicPartnerRealization.lean','/-- The integer vectors','theorem isClosed_lattice')+'end Psc.PeriodicPartnerRealization\n'
grid='namespace Psc.C4LengthGrid\nopen Function Set Matrix Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst Psc.PeriodicPartnerRealization\n'+take(st/'C4StackBondingClosure.lean','/-- The physical length module','theorem grid_scale')+'end Psc.C4LengthGrid\n'
# The arithmetic proof only uses the actual LengthSubst record and the
# first length-positive helpers. No local topology is assumed in this unit.
length_hull='namespace Psc.PeriodicPartnerHull\nopen Function Set\n'+take(project/'PeriodicPartnerHull.lean','structure LengthSubst','/-! ## Tiles and their placement')+'end LengthSubst\nend Psc.PeriodicPartnerHull\n'
if use_prior: length_hull=''
imports+='import Mathlib.Algebra.Algebra.Rat\nimport Mathlib.Algebra.Polynomial.FieldDivision\nimport Mathlib.LinearAlgebra.Matrix.Nondegenerate\nimport Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff\nimport Mathlib.LinearAlgebra.Dimension.OrzechProperty\n'
(out/'LengthCoordinatesIsolated.lean').write_text(imports+'\n'+length_hull+matrix+degree+powers+lattice+grid+body(src/'C4LengthCoordinates.lean')+audit('C4LengthCoordinates'))
# Actual finite affine declarations, without the unrelated full chain
# quotient or Cech realization import closure.
segments=take(tw/'C4AffineSegments.lean','namespace Psc.C4AffineSegments','namespace Actual')+'end Psc.C4AffineSegments\n'
sub=body(tw/'C4AffineSubdivision.lean')
pieces=body(tw/'C4AffinePieces.lean')
graph=take(tw/'C4AffineGraph.lean','namespace Psc.C4AffineGraph','abbrev I :=')+'end Psc.C4AffineGraph\n'
forward=take(st/'C4StackBondingClosure.lean','namespace Psc.C4ForwardRefinement','end Abstract')+'end Abstract\nend Psc.C4ForwardRefinement\n'
# The source graph Binding has an actual continuity field; preserve it.
affine_imports=common_imports+'import Mathlib.Topology.Algebra.Ring.Real\nimport Mathlib.Data.Set.Finite.Lattice\n'
(out/'GridRefinementIsolated.lean').write_text(affine_imports+'\n'+segments+sub+pieces+graph+forward+body(src/'C4GridRefinement.lean')+audit('C4GridRefinement'))
