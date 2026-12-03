#!/usr/bin/env python3
"""Seeded bounded calibration of the negative-drain lemma, not a census."""
import random
from itertools import accumulate

def check(w,a,s):
    L=len(w); j=s-1; K=L-j
    S=list(accumulate(w,initial=0)); A=list(accumulate(a,initial=0))
    assert S[-1]==2 and A[-1]==2 and min(w)>=-1 and w.count(-1)<=9
    om=[S[p]+2-S[K+p] for p in range(j+1)]
    e=min(om); assert 4<=e<=5
    assert K*(e-3)>=(e-2)*(s+e-2)
    p=om.index(e); t=s-1+e; excess=A[p]+2-A[K+p]; n=0
    for g in range(2,t+1):
        assert any(S[v+g]-S[v]<0 for v in range(L-g+1)),(s,L,e,g)
    while t>s:
        v=next(v for v in range(L-t+1) if S[v+t]-S[v]<0)
        t1=t-1-excess+S[v+t]-S[v]; excess=A[v+t]-A[v]
        assert 0<=t1<=t-2 and 0<=excess<=2
        t=t1; n+=1
    assert 10*t+4-excess<10*s+9
    assert n<=e//2
    return n

def main():
    rng=random.Random(671); n=0; hist={}
    for s in (12,13,17,24,40):
        for e in (4,5):
            j=s-1
            for L in (4*s+20,10*s+2,20*s+2):
                for _ in range(20):
                    w=[0]*L; a=[0]*L
                    ends=[0]*j
                    for _ in range(e): ends[rng.randrange(j)]+=1
                    w[:j]=ends; w[-j:]=ends
                    d=rng.randrange(2*e-2,10)
                    pos=rng.sample(range(j,L-j),d+(d-2*e+2))
                    for k in pos[:d]: w[k]=-1
                    for k in pos[d:]: w[k]=1
                    for _ in range(2): a[rng.randrange(L)]+=1
                    drains=check(w,a,s); n+=1
                    hist[(e,drains)]=hist.get((e,drains),0)+1
    assert n==600
    assert hist=={(4,1):77,(4,2):223,(5,1):12,(5,2):288}
    print(f'{n} constructed beyond-bound controls; (least net, drains): {sorted(hist.items())}')

if __name__=='__main__': main()
