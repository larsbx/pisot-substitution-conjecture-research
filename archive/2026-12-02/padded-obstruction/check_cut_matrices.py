#!/usr/bin/env python3
"""Exact cut-position matrix calibration. Standalone except comparison oracles.
Positive alphabet labels 1..m; negative integers are inverse letters.
All loops have explicit finite domains; no random samples or floating point.
"""
from itertools import product
from math import prod
from functools import lru_cache
from collections import defaultdict
from check_prefix_shift import act, reduced, inv, subst, lead, top
from check_galois_refresh import runs, run_polynomial, replace_polynomial, linear_action

@lru_cache(None)
def words(m,k):
    return tuple(w for d in range(k+1) for w in product(range(1,m+1),repeat=d))
def eye(n):return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
def mm(A,B):
    n=len(A)
    return tuple(tuple(sum(A[i][t]*B[t][j] for t in range(i,j+1)) if i<=j else 0 for j in range(n)) for i in range(n))
def add(A,B):return tuple(tuple(a+b for a,b in zip(r,s)) for r,s in zip(A,B))
def minus(A,B):return tuple(tuple(a-b for a,b in zip(r,s)) for r,s in zip(A,B))
def scale(k,A):return tuple(tuple(k*x for x in r) for r in A)
@lru_cache(None)
def gen(a,target):
    n=len(target)+1
    if a>0:
        return tuple(tuple(int(i==j or (j==i+1 and target[i]==a)) for j in range(n)) for i in range(n))
    return tuple(tuple((-1)**(j-i) if i<=j and all(b==-a for b in target[i:j]) else 0 for j in range(n)) for i in range(n))
def eval_cut(w,target):
    A=eye(len(target)+1)
    for a in w:A=mm(A,gen(a,target))
    return A

def cut_polynomial(P,H,target):
    n=len(target)+1
    result=scale(0,eye(n))
    for u,c in P.items():
        q=eye(n)
        for a in u:q=mm(q,H[a-1])
        result=add(result,scale(c,q))
    return result

def signed_words(m,k):
    for d in range(1,k+1):
        for w in product(tuple(range(-m,0))+tuple(range(1,m+1)),repeat=d):
            if reduced(w):yield w

def main():
    inverses=0; substring_checks=0;detectors=0;refresh=0;leading=0;conj=0
    for target in words(3,4):
        for a in (1,2,3):
            A,B=gen(a,target),gen(-a,target)
            assert mm(A,B)==eye(len(target)+1) and mm(B,A)==eye(len(target)+1)
            inverses+=2
    # Check every matrix entry, not just the full word coefficient, for the
    # 52 nonempty reduced binary words of length <= 3 and 31 target words <=4.
    for w in signed_words(2,3):
        P=act(w,{():1},4)
        for t in words(2,4):
            A=eval_cut(w,t)
            for i in range(len(t)+1):
                for j in range(i,len(t)+1):
                    assert A[i][j]==P.get(t[i:j],0),(w,t,i,j)
                    substring_checks+=1
    # A target with exactly the run labels is an explicit detector.
    # This checks arbitrary signed runs, including negative powers.
    for w in signed_words(3,5):
        rs=runs(w); t=tuple(a for a,e in rs)
        A=eval_cut(w,t)
        assert A[0][-1]==prod(e for a,e in rs)!=0
        detectors+=1
    # Check replacement of EVERY truncated polynomial coefficient against
    # literal substitution, for 160 signed binary words of length <=4,
    # 4 morphisms, and all output words at cap 3. Check entire cut matrix.
    morphisms=(((1,2),(2,1)),((1,1),(2,2)),((1,),(1,)),((2,),(1,2)))
    for w in signed_words(2,4):
        P=act(w,{():1},3)
        for im in morphisms:
            out=subst(w,im)
            Q=replace_polynomial(P,im,3)
            for t in words(2,3):
                H=[minus(eval_cut(u,t),eye(len(t)+1)) for u in im]
                B=cut_polynomial(P,H,t)
                assert B==eval_cut(out,t),(w,im,t)
                assert B[0][-1]==Q.get(t,0)
                refresh+=1
            if P!={():1}:
                d=lead(P)
                D=linear_action(P,im,d)
                for t in product((1,2),repeat=d):
                    assert eval_cut(out,t)[0][-1]==D.get(t,0)
                    leading+=1
        if P!={():1}:
            d=lead(P)
            for t in product((1,2),repeat=d):
                for g in ((1,),(-2,1)):
                    assert eval_cut(g+w+inv(g),t)[0][-1]==P.get(t,0)
                    conj+=1
    # Negative controls: wrong order, inverse sign, too-small cap, singular refresh.
    assert eval_cut((1,2),(1,2))[0][-1]==1 and eval_cut((1,2),(2,1))[0][-1]==0
    assert eval_cut((-1,),(1,1,1))[0][-1]==-1
    w=(1,2,-1,-2)
    assert all(eval_cut(w,t)[0][-1]==0 for t in words(2,1) if t)
    assert eval_cut(w,(1,2))[0][-1]==1
    assert eval_cut(subst((1,-2),((1,),(1,))),(1,))==eye(2)
    # Nonreduced run cancellation is rejected, rather than counted as a detector.
    assert not reduced((1,-1)); assert eval_cut((1,-1),(1,))==eye(2)
    print('two-sided generator inverse identities:',inverses)
    print('individual substring matrix entries:',substring_checks)
    print('nonempty reduced-word run detectors:',detectors)
    print('full matrix substitution binding cases:',refresh)
    print('leading tensor coefficient cases:',leading)
    print('conjugation leading coefficient cases:',conj)
    print('negative controls passed: order, inverse sign, cap, singular refresh, cancellation')
if __name__=='__main__':main()
