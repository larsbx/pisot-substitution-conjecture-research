#!/usr/bin/env python3
"""Exact oracle for the split-index recurrence in LeadingRefreshDraft.lean."""
from itertools import product
from functools import lru_cache
from check_galois_refresh import run_polynomial, replace_polynomial, linear_action, mul
from check_prefix_shift import act, subst, lead, top, reduced

def main():
    tests=0; shorter=0; equal=0; refresh=0
    images=[((1,2),(2,1)),((1,1),(2,2)),((1,),(1,)),((2,),(1,2))]
    words=[w for n in range(5) for w in product((1,2),repeat=n)]
    for im in images:
        H=[]
        for w in im:
            f=run_polynomial(w,4); del f[()]; H.append(f)
        @lru_cache(None)
        def coeff(u,v):
            if not u:return int(not v)
            return sum(H[u[0]-1].get(v[:i],0)*coeff(u[1:],v[i:]) for i in range(len(v)+1))
        for u in words:
            direct={():1}
            for a in u: direct=mul(direct,H[a-1],4)
            for v in words:
                c=coeff(u,v)
                assert c==direct.get(v,0); tests+=1
                if len(v)<len(u):assert c==0;shorter+=1
                if len(v)==len(u):
                    z=1
                    for a,b in zip(u,v):z*=im[a-1].count(b)
                    assert c==z;equal+=1
        for n in range(1,5):
            for w in product((-2,-1,1,2),repeat=n):
                if not reduced(w):continue
                P=run_polynomial(w,n);d=lead(P); P.pop(())
                Q=replace_polynomial(P,im,d)
                for v in product((1,2),repeat=d):
                    assert sum(c*coeff(u,v) for u,c in P.items())==Q.get(v,0)
                    refresh+=1
    print('split coefficient vs direct expansion',tests)
    print('lower-degree zero checks',shorter,'equal-degree tensor checks',equal)
    print('finite refresh coefficient checks',refresh)
if __name__=='__main__':main()
