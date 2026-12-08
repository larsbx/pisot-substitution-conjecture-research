from pathlib import Path
import sys,hashlib,re
root=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
src=root/'archive/2026-12-07/c4-strict-leading-defect'
prev=root/'archive/2026-12-07/c4-literal-interval-closure'
out.mkdir(parents=True,exist_ok=True)
def extract(p,a,b):
    t=p.read_text()
    return f'-- Exact source {p.relative_to(root)} SHA256 {hashlib.sha256(p.read_bytes()).hexdigest()}\n'+t[t.index(a):t.index(b,t.index(a))]+'\n'
g=extract(prev/'C4DegreeOneBinding.lean','def letterVec','section Certificate')
q=extract(prev/'C4IntervalLabels.lean','/-- A ring homomorphism preserves','variable {C E : Type}')
p=src/'C4StrictLeadingDefect.lean'
body=re.sub(r'^import \S+\s*$', '', p.read_text(),flags=re.M)
t='''import C4WordLift
import C4WordOperators
import C4StrictDefectWall
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Psc.C4IntervalLabels
open Function Polynomial Module MonoidAlgebra
open Psc.C4TruncatedTop Psc.C4WordLift
open Psc.PeriodicPartnerStackWordRigidity Psc.PeriodicPartnerGradedLift
'''
t+=q+'end Psc.C4IntervalLabels\n\n'
t+='''set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Psc.C4DegreeOneBinding
open Function Polynomial Module Matrix
open Psc.C4TensorSpectrum Psc.C4TruncatedTop Psc.C4WordLift
open Psc.C4CollaredSpectrum Psc.C4WordOperators Psc.C4IntervalLabels
open Psc.PeriodicPartnerGradedLift Psc.PeriodicPartnerStackWordRigidity
'''
t+=g+'end Psc.C4DegreeOneBinding\n\n'
t+=f'-- Exact body {p.relative_to(root)} SHA256 {hashlib.sha256(p.read_bytes()).hexdigest()}\n'+body
audit=src/'AuditC4StrictLeadingDefect.lean'
if audit.exists():t+='\n'+re.sub(r'^import \S+\s*$', '',audit.read_text(),flags=re.M)
(out/'StrictLeadingDefectIsolated.lean').write_text(t)
