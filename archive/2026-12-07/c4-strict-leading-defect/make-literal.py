from pathlib import Path
import sys,hashlib,re
root=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
src=root/'archive/2026-12-07/c4-strict-leading-defect'
p=root/'proof/PscVerif/PscVerif'
out.mkdir(parents=True,exist_ok=True)
def take(path,a,b):
    t=path.read_text()
    return f'-- Exact source {path.relative_to(root)} SHA256 {hashlib.sha256(path.read_bytes()).hexdigest()}\n'+t[t.index(a):t.index(b,t.index(a))]+'\n'
def body(path):
    return f'-- Exact source {path.relative_to(root)} SHA256 {hashlib.sha256(path.read_bytes()).hexdigest()}\n'+re.sub(r'^import \S+\s*$', '',path.read_text(),flags=re.M)+'\n'
def audit(name):
    return re.sub(r'^import \S+\s*$', '',(src/('Audit'+name+'.lean')).read_text(),flags=re.M)
t='''import StrictLeadingDefectIsolated
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Fintype.Pigeonhole

namespace Psc.Binomial
variable {α : Type*} [DecidableEq α]
'''
t+=take(p/'Binomial.lean','/-- Same letter counts','/-- Two-binomial equivalence')
t+=take(p/'Binomial.lean','/-- Words with the same letter counts','/-- A balanced noncoincident pair')
t+=take(p/'Binomial.lean','/-- The image of a word under','omit [DecidableEq α] in')
t+=take(p/'Binomial.lean','/-- The pair `(u, v)` is irreducible','/-- Over a finite alphabet the three pair predicates')
t+='end Psc.Binomial\n\nnamespace Psc.Reduction\nopen Psc.Binomial\nvariable {α : Type*} [DecidableEq α]\n'
t+=take(p/'Reduction.lean','/-- `Equiv1` is the permutation relation.','theorem red_ne_nil')
t+=take(p/'Reduction.lean','/-- A substitution preserves balance.','/-- The child system of')
t+='end Psc.Reduction\n\nnamespace Psc.StrictSystem\nopen Psc.Binomial Psc.Reduction\nvariable {α : Type*} [DecidableEq α]\n'
t+=take(p/'StrictSystemCore.lean','/-- A **strict system**','/-- Over a finite alphabet')
t+='end Psc.StrictSystem\n\n'+body(src/'C4StrictLiteralBinding.lean')+audit('C4StrictLiteralBinding')
(out/'StrictLiteralBindingIsolated.lean').write_text(t)
p2=src/'C4PeriodicForkGate.lean'
(out/'PeriodicForkGateIsolated.lean').write_text(p2.read_text()+'\n'+audit('C4PeriodicForkGate'))
