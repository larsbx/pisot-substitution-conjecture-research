#!/usr/bin/env python3
"""Independent exact research calibration; no canonical kernel or universal proof.
Run: python3 check_galois_refresh.py (Python + SymPy).
"""
from itertools import product, permutations
from collections import defaultdict
from math import prod
import sympy as s
from check_norm_tensor import split_matrices, triples, irred, invariants, incidence
from check_prefix_shift import act, subst, reduced, inv, lead, top, basis

def mul(A,B,k):
    out=defaultdict(int)
    for u,c in A.items():
        for v,e in B.items():
            if len(u)+len(v)<=k: out[u+v]+=c*e
    return {w:c for w,c in out.items() if c}

def runs(w):
    out=[]
    for a in w:
        if out and out[-1][0]==abs(a):
            b,e=out[-1];out[-1]=(b,e+(1 if a>0 else -1))
        else:out.append((abs(a),1 if a>0 else -1))
    assert all(e for _,e in out)
    return out

def binom(e,j):
    x=1
    for i in range(1,j+1):
        x,r=divmod(x*(e-i+1),i)
        assert r==0
    return x

def run_polynomial(w,k):
    out={():1}
    for a,e in runs(w):
        out=mul(out,{(a,)*j:binom(e,j) for j in range(k+1) if binom(e,j)},k)
    return out

def replace_polynomial(P,images,k):
    # Each X_a -> E(s(a))-1. No constant monomial in a generator image.
    H=[]
    for v in images:
        h=run_polynomial(v,k);assert h.pop(())==1;H.append(h)
    out=defaultdict(int)
    for u,c in P.items():
        q={():c}
        for a in u:q=mul(q,H[a-1],k)
        for v,e in q.items():out[v]+=e
    return {w:c for w,c in out.items() if c}

def linear_action(P,images,d):
    # Ordered tensor action computed by literal occurrence choices.
    out=defaultdict(int)
    for u,c in top(P,d).items():
        for v in product(*(images[a-1] for a in u)):out[v]+=c
    return {w:c for w,c in out.items() if c}

def signed_word_checks():
    count=0; refresh=0; conjugation=0
    images=[((1,2),(1,3),(1,)),((2,),(1,2,2,3),(1,1,2)),((2,),(2,3,3),(3,1,2)),((2,),(1,2,2,2,3),(1,1,1,2)),((1,1),(2,),(3,3))]
    for n in range(1,6):
        for w in product((-3,-2,-1,1,2,3),repeat=n):
            if not reduced(w):continue
            rs=runs(w);k=len(rs);P=run_polynomial(w,k)
            assert P[tuple(a for a,e in rs)]==prod(e for a,e in rs)
            assert P==act(w,{():1},k)
            count+=1
            d=lead(P);P=run_polynomial(w,d)
            # In a degree-d truncation the leading term is exactly invariant under conjugacy.
            for g in ((1,),(-2,3)):
                # Evaluate conjugated word by prior prefix-shift oracle (no run reduction needed).
                assert act(g+w+inv(g),{():1},d)==P
                conjugation+=1
            if n<=4:
                for im in images:
                    Q=replace_polynomial(P,im,d)
                    assert Q==act(subst(w,im),{():1},d)
                    assert not any(0<len(v)<d for v in Q)
                    assert top(Q,d)==linear_action(P,im,d)
                    refresh+=1
    print('run-block polynomial vs prefix-shift, reduced words:',count,flush=True)
    print('conjugacy invariance:',conjugation,'substitution refresh:',refresh,flush=True)
    # Nonzero abelianization may die under a singular matrix; don't assert leading degree preserved in general.
    w=(1,-2); P=run_polynomial(w,1); im=((1,),(1,),(3,))
    assert replace_polynomial(P,im,1)=={():1}
    # Transposing the incidence matrix silently reverses the coefficient convention.
    P=run_polynomial((1,),1); im=((1,2),(3,),(3,))
    assert linear_action(P,im,1)=={(1,):1,(2,):1}
    assert linear_action(P,im,1)!={(1,):1}
    # Truncation below the actual leading degree can miss a nontrivial word.
    w=(1,2,-1,-2);assert run_polynomial(w,1)=={():1} and lead(run_polynomial(w,2))==2
    print('controls: singular refresh, transpose, insufficient truncation passed',flush=True)

def permutation_checks():
    # Abstract finite closure: any two choices sending 0 to 1 and 0 to 2
    # generate a subgroup containing both cyclic rotations.
    ps=list(permutations(range(3)))
    def comp(a,b):return tuple(a[b[i]] for i in range(3))
    checked=0
    for a,b in product([p for p in ps if p[0]==1],[p for p in ps if p[0]==2]):
        S={(0,1,2),a,b}
        while True:
            T=S|{comp(u,v) for u,v in product(S,repeat=2)}
            if T==S:break
            S=T
        assert {(1,2,0),(2,0,1)}<=S;checked+=1
    print('transitivity choice combinations yielding both cyclic rotations:',checked,flush=True)

def cyclic_algebra_checks():
    # Basis (1,x,x²,y,xy,x²y). Explicit cyclic-root automorphism
    # R sends x->y, y->z, z->x. Unlike a splitting-field proof this is only a
    # finite algebra calibration, including reducible and unimodular controls.
    I=s.eye(6); e=I[:,0]
    words=[w for n in (1,2) for w in product(range(3),repeat=n)]
    cubics={invariants(incidence(ws)) for ws in product(words,repeat=3)}
    chosen=sorted(t for t in cubics if irred(*t))
    chosen+= [(2,-1,2),(2,-2,2),(3,-2,3)]
    cyclic=0; orbit=0; nonfixed=0
    for T,U,D in chosen:
        X,Y,Z=split_matrices(T,U,D)
        R=s.Matrix.hstack(e,Y*e,Y**2*e,Z*e,Y*Z*e,Y**2*Z*e)
        assert R*X==Y*R and R*Y==Z*R and R*Z==X*R and R**3==I
        cyclic+=1
        pows=lambda A:[A**n for n in range(13)]
        xx,yy,zz=map(pows,(X,Y,Z))
        for d in range(1,7):
            for a,b,c in triples(d):
                A=xx[a]*yy[b]*zz[c];B=xx[c]*yy[a]*zz[b];C=xx[b]*yy[c]*zz[a]
                assert R*A==B*R and R*B==C*R
                assert A*B*C==D**d*I
                assert (A-I).det()!=0
                orbit+=1;nonfixed+=1
    X,Y,Z=split_matrices(1,-1,1);assert X*Y*Z==I
    X,Y,Z=split_matrices(6,11,6);assert (X-I).det()==0
    print('explicit cyclic-root algebra automorphisms:',cyclic,'orbit product and determinant checks:',orbit,nonfixed,flush=True)
    print('controls: unimodular and reducible determinant failures reproduced',flush=True)

if __name__=='__main__':
    permutation_checks();signed_word_checks();cyclic_algebra_checks()
