"""Independent exact bounded oracle of the Mojo regression and weight controls.

No new canonical computational kernel. Reuse the independent position-combination
word and exact cubic screen oracles. No floating point. The fixtures are word
pairs (often reducible or productive), NOT hypothetical legal strict carriers.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt, prod
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "reference"))
from psc_research.bpa import apply_substitution, decompose_pair
from psc_research.defect_intertwiner import sparse_defect, lowest_nonzero_defect_degree
from psc_research.pip_screen import mat, charpoly, primitive, irreducible, pisot

def sub(*words):
    return {i+1:tuple(int(a)+1 for a in w) for i,w in enumerate(words)}

PLUS = sub("01","12","021")
MINUS = sub("1","02","022")
OTHER = [sub("0","1","2"),sub("01","01","2"),sub("1","2","001")]
L = (1,2,3)

def PIP(s):
    m=mat(s)
    return primitive(m) and irreducible(*charpoly(m)) and pisot(*charpoly(m))

def disc(t,u,d):
    return t*t*u*u-4*u**3-4*t**3*d-27*d*d+18*t*u*d

assert PIP(PLUS) and PIP(MINUS)
assert charpoly(mat(PLUS)) == (3,2,1)
assert charpoly(mat(MINUS)) == (2,-1,-1)
assert disc(*charpoly(mat(PLUS))) == -23
assert disc(*charpoly(mat(MINUS))) == 49
# Irreducible cubic: square discriminant => cyclic, nonsquare => S3.
assert isqrt(49)**2==49
assert all(not PIP(s) for s in OTHER)
print("PIP_UNIT_SIGNS_AND_CUBIC_GALOIS_GROUPS 2", "S3 +1", "C3 -1")

def tm(k):
    u,v=(1,),(2,)
    for _ in range(k):
        u,v=u+v,v+u
    return u,v

checked=0
for s in [PLUS,MINUS,*OTHER]:
    m=mat(s)
    for k in (range(1,5) if s in (PLUS,MINUS) else [4]):
        p=tm(k)
        d=k+1
        assert lowest_nonzero_defect_degree([p])==d
        before=sparse_defect(p,d)
        after=sparse_defect(tuple(apply_substitution(s,w) for w in p),d)
        for out in product(L,repeat=d):
            prediction=sum(coeff*prod(m[i-1][j-1] for i,j in zip(out,inp))
                           for inp,coeff in before.items())
            assert after.get(out,0)==prediction,(s,k,out)
            checked+=1
assert sparse_defect(tm(4),5)[(1,2,1,2,1)]==64
print("ORDERED_FIRST_LAYER_COORDINATES",checked)

# Lower-degree hypothesis is indispensable even for a determinant-one PIP.
p=tm(1); d=3; m=mat(PLUS)
before=sparse_defect(p,d)
after=sparse_defect(tuple(apply_substitution(PLUS,w) for w in p),d)
assert any(after.get(i,0)!=sum(c*prod(m[a-1][b-1] for a,b in zip(i,j))
                              for j,c in before.items())
           for i in product(L,repeat=d))
print("LOWER_DEGREE_OMISSION_REFUSED")

p=((1,3,3),(3,3,1))
u,v=(apply_substitution(PLUS,w) for w in p)
red=decompose_pair(u,v,3)
assert red==[((1,),(1,)),((2,1,3),(3,2,1)),((2,1,3),(3,2,1)),((2,),(2,))]
assert decompose_pair(v,u,3)==[(b,a) for a,b in red]
assert tuple(a for q in red for a in q[0])==u
assert tuple(a for q in red for a in q[1])==v
def total(items):
    out=Counter()
    for q in items:out.update(sparse_defect(q,2))
    return {k:v for k,v in out.items() if v}
assert total(red)==sparse_defect((u,v),2)
assert total(red[:2]+red[3:])!=total(red)
reordered=[red[i] for i in [1,0,2,3]]
assert total(reordered)==total(red)
assert reordered!=red
assert tuple(a for q in reordered for a in q[0])!=u
assert any(a==b for a,b in red)  # refuse strict carrier
print("ACTUAL_RED_OCCURRENCES 4; omission/reorder/swap/strict controls passed")

# Multilinear Lie element [X,[Y,Z]] in the ordered word algebra.
# All coordinates use each eigenletter once and each proper unshuffle cancels.
lie={(1,2,3):1,(1,3,2):-1,(2,3,1):-1,(3,2,1):1}
unshuffle=Counter()
for w,c in lie.items():
    for n in (1,2):
        for idx in combinations(range(3),n):
            left=tuple(w[i] for i in idx)
            right=tuple(w[i] for i in range(3) if i not in idx)
            unshuffle[(left,right)]+=c
assert lie[(1,2,3)]==1 and all(v==0 for v in unshuffle.values())
assert all(sorted(w)==list(L) for w in lie)
# Exact diagonal controls, not assertions these rational triples are PIP.
for sign in (1,-1):
    roots=(F(8),F(1,2),F(sign,4))
    determinant=prod(roots)
    assert determinant==sign
    for w in lie:
        assert prod(roots[i-1] for i in w)==determinant
    for n in (1,2,3,4):
        quartic=prod(roots[i-1] for i in (1,1,2,3))
        assert (quartic**n==roots[0]**n)==(sign**n==1)
        quintic=prod(roots[i-1] for i in (1,1,2,2,3))
        assert quintic==determinant**2/roots[2]
    # Dropping conjugacy/irreducibility invalidates the equal-weight rule.
    assert roots[0]*roots[1]**3==1
print("NONZERO_MULTILINEAR_LIE; DEGREE_3_4_5; DET_SIGN; REDUCIBLE_REFUSAL")

# Mild abstract double-cover calibration: even/odd are distinct, and the
# odd matrix eigenvalue lies in the cofactor after the even quotient.
N=((2,1),(1,2))
def action(x): return tuple(sum(a*b for a,b in zip(row,x)) for row in N)
assert action((1,1))==(3,3) and action((1,-1))==(1,-1)
assert sum((1,-1))==0
assert (1-(-1))==2 and sum((1,1))==2
print("SIGNED_ODD_COFACTOR_CONTROL; no geometric inference")
