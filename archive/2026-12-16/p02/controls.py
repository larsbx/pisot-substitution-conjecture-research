#!/usr/bin/env python3
"""Exact finite calibration and gate refusal tests, not an unbounded Lean proof."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import replay

def refusal(f):
    try: f()
    except ValueError: return
    raise AssertionError('mutation accepted')

def gate_controls():
    name='Psc.ExternalP02.test'; expected={name}
    valid=f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    assert len(replay.audit(valid,expected))==1
    bad=[valid.replace('Quot.sound','sorryAx'),valid.replace(name,'Other.test'),'',valid+'\n'+valid,valid.replace('propext','Private.assume')]
    for s in bad: refusal(lambda:replay.audit(s,expected))
    source='theorem test : True := True.intro\n#print axioms '+name+'\n'
    replay.check_source(source,expected)
    for s in [source.replace('True.intro','sorry'),source.replace('theorem','axiom'),source.replace(name,'Other.test'),source+'#print axioms '+name]:
        refusal(lambda:replay.check_source(s,expected))
    d=b'literal'; replay.checked_bytes(d,replay.blob(d),'test')
    refusal(lambda:replay.checked_bytes(b'reversed',replay.blob(d),'test'))
    candidates=replay.candidate_bytes(Path(__file__).resolve().parent)
    assert sum(len(replay.audit_names(s.decode())) for s in candidates.values())==51
    return 10

# Independent literal iterate implementations and signed-window tests.
def flatten(s,w): return tuple(a for x in w for a in s[x])
def expand(s,w,k):
    for _ in range(k): w=flatten(s,w)
    return w

def expand_recursive(s,w,k):
    if not k: return tuple(w)
    return sum((expand_recursive(s,s[x],k-1) for x in w),())

def words():
    count=0
    for s in [((0,0),),((0,1,1),(0,)),((1,),(0,1,2),(0,0,1)),((1,),(0,1,1,2),(0,0,1))]:
        for k in range(5):
            for m in range(4):
                for w in product(range(len(s)),repeat=m):
                    assert expand(s,w,k)==expand_recursive(s,w,k)
                    count+=1
    s=((1,),(0,1,2),(0,0,1))
    assert expand(s,(0,),1)!=(0,)
    assert flatten(s,(1,))!=tuple(reversed(flatten(s,(1,))))
    assert flatten(s,())==()
    # A finite language checker rejects an empty alphabet and out-of-carrier labels.
    def legal_fixture(s,w):
        replay.require(len(s)>0,'empty alphabet')
        replay.require(all(0<=a<len(s) for a in w),'unrelated alphabet label')
        return any(expand(s,(a,),k)[j:j+len(w)]==w
                   for a in range(len(s)) for k in range(5)
                   for j in range(len(expand(s,(a,),k))+1))
    refusal(lambda:legal_fixture((),()))
    refusal(lambda:legal_fixture(s,(3,)))
    assert legal_fixture(s,())
    periodic=((0,1),(0,1))
    assert legal_fixture(periodic,(0,1)) and not legal_fixture(periodic,(0,0))
    return count

# Exact algebraic eigenvector check for every selected k; determinant two.
# Coordinate tuple denotes 1,b,b^2 mod b^3-k*b^2-2*b-2.
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def beta(a,k): return (2*a[2],a[0]+2*a[2],a[1]+k*a[2])
def det3(m):
    return sum(m[0][j]*(m[1][(j+1)%3]*m[2][(j+2)%3]-m[1][(j+2)%3]*m[2][(j+1)%3]) for j in range(3))
def nonunit():
    for k in (1,2,3,8,64):
        s=((1,),(0,)+(1,)*k+(2,),(0,0,1))
        lens=((1,0,0),(0,1,0),(-1,-k,1))
        matrix=[[s[j].count(i) for j in range(3)] for i in range(3)]
        assert det3(matrix)==2
        for a in range(3):
            assert sum_poly([lens[i] for i in s[a]])==beta(lens[a],k)
    return 5

def sum_poly(xs):
    out=(0,0,0)
    for x in xs: out=add(out,x)
    return out

# Geometry calibration on periodic synthetic rows with unequal exact rational roofs.
# These are not asserted to be legal rows of the nontrivial Pisot family.
# Unary doubling is the actual one-letter nonunit legal system.
def normalize(row,L,i,t):
    while t<0:
        i-=1; t+=L[row[i%len(row)]]
    while t>=L[row[i%len(row)]]:
        t-=L[row[i%len(row)]]; i+=1
    return i%len(row),t

def absolute_boundary(row,L,i):
    if i>=0: return sum((L[row[j%len(row)]] for j in range(i)),F(0))
    return -sum((L[row[j%len(row)]] for j in range(i,0)),F(0))

def independent(row,L,i,t):
    total=sum((L[a] for a in row),F(0))
    absolute=(absolute_boundary(row,L,i)+t)%total
    boundaries=[absolute_boundary(row,L,j) for j in range(len(row)+1)]
    j=next(j for j in range(len(row)) if boundaries[j]<=absolute<boundaries[j+1])
    return j,absolute-boundaries[j]

def geometry():
    norms=actions=windows=0
    for row,L in [((0,),(F(1),)),((0,1,1,2),(F(1),F(3,2),F(7,3))),((0,1,2,0,2),(F(5,7),F(2),F(3,4)))]:
        for i in range(-12,13):
            for k in range(9):
                b1=[row[(i+j)%len(row)] for j in range(k)]
                b2=list(map(lambda j:row[(i+j)%len(row)],range(k)))
                assert b1==b2; windows+=1
            for q in range(-30,31):
                t=F(q,3)
                z=normalize(row,L,i,t)
                assert z==independent(row,L,i,t); norms+=1
                assert normalize(row,L,i+1,t-L[row[i%len(row)]])==z
                for delta in (F(-9,2),F(-1,5),F(0),F(7,3),F(9)):
                    assert normalize(row,L,z[0],z[1]+delta)==independent(row,L,i,t+delta)
                    actions+=1
            roof=L[row[i%len(row)]]
            assert normalize(row,L,i,roof)==((i+1)%len(row),F(0))
    # Mutations: reverse shift; use previous rather than current roof;
    # omit height correction; constant-unit time in unequal-roof flow.
    row=(0,1,1,2); L=(F(1),F(3,2),F(7,3)); z=normalize(row,L,1,F(0))
    assert normalize(row,L,0,F(-3,2))!=z
    assert normalize(row,L,2,-L[row[0]])!=z
    assert normalize(row,L,2,F(0))!=z
    assert normalize(row,L,1,F(1))!=normalize(row,L,2,F(0))
    return norms,actions,windows

if __name__=='__main__':
    n,a,w=geometry()
    print(json.dumps({'gate_refusals':gate_controls(),'word_iterate_checks':words(),'nonunit_algebraic_eigenvector_fixtures':nonunit(),'exact_height_normalizations':n,'time_action_checks':a,'signed_window_checks':w,'geometry_mutation_refusals':4},indent=2))
