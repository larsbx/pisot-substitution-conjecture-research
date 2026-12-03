#!/usr/bin/env python3
"""Exact list-of-terms and weighted strict-upper matrix oracle.
Independent dense matrix multiplication, with integer coefficients.
No random inputs or implicit stopping criteria.
"""
from itertools import product
from collections import defaultdict
from math import prod
from check_cut_matrices import words, signed_words, eval_cut
from check_prefix_shift import act, subst, lead, top
from check_galois_refresh import runs

def eye(n):return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
def zero(n):return tuple((0,)*n for _ in range(n))
def add(A,B):return tuple(tuple(a+b for a,b in zip(r,s)) for r,s in zip(A,B))
def scale(c,A):return tuple(tuple(c*a for a in r) for r in A)
def mm(A,B):
    # Deliberately dense: unlike prior cut-matrix multiplication, no triangular shortcut.
    n=len(A);return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)) for i in range(n))
def mulall(As,n):
    R=eye(n)
    for A in As:R=mm(R,A)
    return R

def band(A,k):return all(x==0 for i,r in enumerate(A) for j,x in enumerate(r) if j<i+k)
def stricts(n):
    slots=[(i,j) for i in range(n) for j in range(i+1,n)]
    for coeff in product((-1,0,1),repeat=len(slots)):
        d=dict(zip(slots,coeff));yield tuple(tuple(d.get((i,j),0) for j in range(n)) for i in range(n))
def geometric(A):
    n=len(A);P=eye(n);S=zero(n)
    for _ in range(n): S=add(S,P);P=mm(P,scale(-1,A))
    assert P==zero(n)
    return S

def signed_eval(w,H,n):return mulall((add(eye(n),H[a-1]) if a>0 else geometric(H[-a-1]) for a in w),n)

def multiply_terms(P,Q):return [(u+v,c*d) for u,c in P for v,d in Q]
def letter_terms(a,k):return [((),1),((a,),1)] if a>0 else [((-a,)*i,(-1)**i) for i in range(k+1)]
def word_terms(w,k):
    P=[((),1)]
    for a in w:P=[t for t in multiply_terms(P,letter_terms(a,k)) if len(t[0])<=k]
    return P

def eval_terms(P,H,n):
    S=zero(n)
    for u,c in P:S=add(S,scale(c,mulall((H[a-1] for a in u),n)))
    return S

def aggregate(P):
    d=defaultdict(int)
    for u,c in P:d[u]+=c
    return {u:c for u,c in d.items() if c}

def shift(v,a):
    return tuple(tuple(int(j==i+1 and i<len(v) and v[i]==a) for j in range(len(v)+1)) for i in range(len(v)+1))

def main():
    # All ternary-valued strict upper matrices of orders 1..4.
    inverse=central=bandtests=0
    for n in range(1,5):
        E=tuple(tuple(int(i==0 and j==n-1) for j in range(n)) for i in range(n))
        for A in stricts(n):
            U=add(eye(n),A);V=geometric(A)
            assert mm(U,V)==mm(V,U)==eye(n);inverse+=2
            assert mm(E,A)==mm(A,E)==zero(n)
            assert mm(add(eye(n),E),U)==mm(U,add(eye(n),E));central+=1
            P=eye(n)
            for k in range(n+1):
                assert band(P,k);bandtests+=1;P=mm(P,A)
    # All signed binary words through length 3, all strict-upper 3x3 matrix pairs
    # with entries -1,0,1 (729 pairs). Noncommuting pairs included.
    matrix=noncomm=0
    n=3;Ws=list(signed_words(2,3));Ps={w:word_terms(w,n-1) for w in Ws}
    matrices=list(stricts(n))
    for A,B in product(matrices,repeat=2):
        H=[A,B];noncomm+=mm(A,B)!=mm(B,A)
        for w in Ws:
            assert eval_terms(Ps[w],H,n)==signed_eval(w,H,n);matrix+=1
    # Every target and monomial (including over-cap monomials) in the stated domain.
    readout=0
    for v in words(2,4):
        H=[shift(v,a) for a in (1,2)];n=len(v)+1
        for u in words(2,5):
            A=mulall((H[a-1] for a in u),n)
            for i in range(n):
                for j in range(n):
                    assert A[i][j]==int(j==i+len(u) and v[i:j]==u);readout+=1
    # Raw term list versus earlier independent coefficient oracle and run detector.
    polys=detectors=0
    for w in signed_words(3,5):
        r=runs(w);v=tuple(a for a,e in r);k=len(r)
        P=word_terms(w,k);D=aggregate(P)
        assert D==act(w,{():1},k);polys+=1
        assert D[v]==prod(e for a,e in r)!=0;detectors+=1
    # Explicit cancellations, degree zero, nilpotence cap and noncommutation.
    assert aggregate(word_terms((1,-1),3))=={():1}
    assert aggregate(word_terms((1,2,-1,-2),1))=={():1}
    assert aggregate(word_terms((1,2,-1,-2),2))[(1,2)]==1
    A=shift((1,2),1);B=shift((1,2),2)
    assert mm(A,B)!=mm(B,A)
    assert mulall([A,B,A],3)==zero(3)
    print('two-sided inverse identities',inverse,'corner centrality cases',central,'power band checks',bandtests)
    print('weighted matrix signed expansion comparisons',matrix,'noncommuting matrix pairs',noncomm)
    print('literal word-shift entry checks',readout)
    print('raw term aggregation comparisons',polys,'run-label coefficient detectors',detectors)
    print('negative controls PASS')
if __name__=='__main__':main()
