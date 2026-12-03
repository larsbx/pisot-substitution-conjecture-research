#!/usr/bin/env python3
"""Deterministic exact bounded controls, not a universal proof or a canonical Mojo kernel."""
from itertools import product
from math import prod
from check_expansion import eye, mm, add, scale, shift, signed_eval, mulall, word_terms, aggregate, eval_terms
from check_cut_matrices import signed_words, words
from check_prefix_shift import act, inv, subst, reduced, lead
from check_galois_refresh import runs
from check_norm_tensor import invariants, incidence, irred

def rect(w):
    a,b,c,d=w
    return a+inv(c)+d+inv(b)

def branched(w):
    a,b,c,d=w
    return bool(a and b and c and d and a[0]!=b[0] and c[0]!=d[0] and a[-1]!=c[-1] and b[-1]!=d[-1])

def main():
    domain=[w for w in words(2,2) if w]
    total=ok=bad=padchecks=0
    H=(shift((1,2),1),shift((1,2),2)); n=3
    assert mm(H[0],H[1])!=mm(H[1],H[0])
    for w in product(domain,repeat=4):
        total+=1; W=rect(w)
        assert branched(w)==(reduced(W) and W[-1]!=-W[0])
        if not branched(w):bad+=1;continue
        ok+=1
        rs=runs(W); target=tuple(a for a,e in rs); k=len(rs)
        F=[add(eye(k+1),scale(e,shift(target,a))) for a,e in rs]
        R=mulall(F,k+1)
        assert R[0][-1]==prod(e for a,e in rs)!=0
        assert R==signed_eval(W,[shift(target,a) for a in (1,2)],k+1)
        # Independent arbitrary side pads: not asserting a morphism realizes them.
        for l0,l1,r0,r1 in product(((),(1,),(2,)),repeat=4):
            a,b,c,d=w
            padded=(l0+a+r0,l0+b+r1,l1+c+r0,l1+d+r1)
            assert signed_eval(rect(padded),H,n)==signed_eval(l0+W+inv(l0),H,n)
            padchecks+=1
    print('binary rectangles',total,'branch-normalized',ok,'noncyclically-reduced refusals',bad,flush=True)
    print('dense matrix padding conjugacy comparisons',padchecks,flush=True)
    ims=(((2,),(1,2,2,3),(1,1,2)),((2,),(2,3,3),(3,1,2)),((2,),(1,2,2,2,3),(1,1,1,2)))
    checks=targets=0
    Wset=list(signed_words(3,3))
    Wset.extend((a,b,-a,-b) for a,b in product((1,2,3),repeat=2) if a!=b)
    nested=(2,)
    for d in range(2,5):
        raw=(1,)+nested+(-1,)+inv(nested)
        stack=[]
        for a in raw:
            if stack and stack[-1]==-a:stack.pop()
            else:stack.append(a)
        nested=tuple(stack)
        assert lead(act(nested,{():1},d))==d
        if d>=3:Wset.append(nested)
    assert all(reduced(W) for W in Wset)
    for im in ims:
        cubic=invariants(incidence(tuple(tuple(a-1 for a in w) for w in im)))
        assert irred(*cubic)
        print('nonunit incidence cubic (trace,e2,det)',cubic,flush=True)
        for power in (1,2):
            s=im if power==1 else tuple(subst(u,im) for u in im)
            for W in Wset:
                C=act(W,{():1},4); d=lead(C); assert d<=4
                C={u:c for u,c in C.items() if len(u)<=d}
                if len(W)<=4:assert aggregate(word_terms(W,d))==C
                different=False
                for v in product((1,2,3),repeat=d):
                    H=[shift(v,a) for a in (1,2,3)]; n=d+1
                    G=[add(signed_eval(u,H,n),scale(-1,eye(n))) for u in s]
                    T=sum(c*prod(s[a-1].count(b) for a,b in zip(u,v)) for u,c in C.items() if len(u)==d)
                    A=eval_terms(list(C.items()),G,n)
                    # Compare against literal substitution using the independent cut evaluator.
                    from check_cut_matrices import eval_cut
                    assert A==eval_cut(subst(W,s),v)
                    assert A[0][-1]==T
                    different |= T!=C.get(v,0);targets+=1
                assert different,(cubic,power,W)
                checks+=1
    print('nonunit word-power obstructions',checks,'full target refresh entries',targets,flush=True)
    w=((1,),(2,),(2,),(1,));assert branched(w)
    W=rect(w);assert reduced(W) and subst(W,((1,),(2,)))==W
    assert subst((1,),((1,),(2,2),(3,3)))==(1,)
    f=((1,2),(1,)); W=(1,2,-1,-2); f2=tuple(subst(u,f) for u in f)
    assert act(subst(W,f2),{():1},2)==act(W,{():1},2)
    print('negative controls PASS (identity padded, reducible nonunit, Fibonacci squared leading fixed)',flush=True)
if __name__=='__main__':main()
