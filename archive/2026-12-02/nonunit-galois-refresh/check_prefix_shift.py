#!/usr/bin/env python3
"""Independent bounded prefix-shift operator replay; exact Python integers."""
from itertools import product
from collections import defaultdict

def add(*fs):
    out=defaultdict(int)
    for f in fs:
        for w,c in f.items():out[w]+=c
    return {w:c for w,c in out.items() if c}
def neg(f):return {w:-c for w,c in f.items()}
def shift(a,f,k):return {(a,)+w:c for w,c in f.items() if len(w)<k}
def apply_letter(a,f,k):
    if a>0:return add(f,shift(a,f,k))
    out=f; term=f
    for _ in range(k):
        term=neg(shift(-a,term,k));out=add(out,term)
    return out
def act(w,f,k):
    for a in reversed(w):f=apply_letter(a,f,k)
    return f
def inv(w):return tuple(-x for x in reversed(w))
def comm(u,v):return u+v+inv(u)+inv(v)
def reduced(w):return all(a!=-b for a,b in zip(w,w[1:]))
def subst(w,s):return tuple(x for a in w for x in (s[a-1] if a>0 else inv(s[-a-1])))
def top(f,d):return {w:c for w,c in f.items() if len(w)==d}
def lead(f):return min(len(w) for w in f if w)
def basis(k,A=(1,2,3)):return [w for n in range(k+1) for w in product(A,repeat=n)]
def diag_action(f,s,d):
    out=defaultdict(int)
    for w,c in top(f,d).items():
        for u in product(*(s[a-1] for a in w)):out[u]+=c
    return {u:c for u,c in out.items() if c}
def main():
    invchecks=0;wordchecks=0;shiftchecks=0
    for k in range(5):
        for w in basis(k):
            f={w:1}
            for a in (1,2,3):
                assert act((a,-a),f,k)==f and act((-a,a),f,k)==f
                invchecks+=2
                q=f
                for _ in range(k+1):q=shift(a,q,k)
                assert q=={};shiftchecks+=1
    print('two-sided generator inverses',invchecks,'nilpotence on basis',shiftchecks)
    k=3
    for n in range(1,4):
        for w in product((-3,-2,-1,1,2,3),repeat=n):
            if not reduced(w):continue
            f=act(w,{():1},k)
            assert f.get((),0)==1 and f!={():1}
            for b in basis(k):
                expected={u+b:c for u,c in f.items() if len(u)+len(b)<=k}
                assert act(w,{b:1},k)==expected
                wordchecks+=1
    print('all bounded-word operator columns',wordchecks)
    s=((2,),(1,2,2,3),(1,1,2));w=(2,)
    # Nested commutators of weight d. Higher degrees are not exercised by the previous
    # all-short-signed-words census (which only reached leading degrees 1 and 2).
    for d in range(2,7):
        w=comm((1,),w)
        f=act(w,{():1},d)
        assert lead(f)==d and f[(1,)*(d-1)+(2,)]==1
        assert act(w,{():1},d-1)=={():1}
        assert act((3,2)+w+(-2,-3),{():1},d)==f
        refreshed=act(subst(w,s),{():1},d)
        assert not any(0<len(t)<d for t in refreshed)
        assert top(refreshed,d)==diag_action(f,s,d)
        assert top(refreshed,d)!=top(f,d)
        print('nested commutator',d,'signed length',len(w),'nonzero leading terms',len(top(f,d)))
    print('all prefix-shift controls passed')
if __name__=='__main__':main()
