#!/usr/bin/env python3
"""Exact Q-polynomial interval controls for actual cubic Pisot seed graphs.

Only finite examples are asserted: Tribonacci and literal k=1,2,3.
The external theorem and native Lean proof must not consume this census as
an unbounded productivity premise. All packet keys use integral vectors.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations

from check_c4_quantitative import (ALPHABET, ZERO, counts, plus, minus, act,
                                   inflate, balanced_blocks, integral_diagonal,
                                   closure, require)

@dataclass(frozen=True)
class Elem:
    F: object
    c: tuple

    def coerced(self, x):
        if isinstance(x, Elem):
            assert self.F is x.F
            return x
        return self.F.e(x)

    def __add__(self, x):
        x=self.coerced(x)
        return self.F.e(*(a+b for a,b in zip(self.c,x.c)))

    __radd__=__add__

    def __neg__(self):
        return self.F.e(*(-v for v in self.c))

    def __sub__(self,x):
        return self+-self.coerced(x)

    def __rsub__(self,x):
        return self.coerced(x)+-self

    def __mul__(self,x):
        x=self.coerced(x)
        vals=[Q(0)]*5
        for i,a in enumerate(self.c):
            for j,b in enumerate(x.c):
                vals[i+j]+=a*b
        for k in (4,3):
            for i,m in enumerate(self.F.mod):
                vals[k-3+i]+=vals[k]*m
        return self.F.e(*vals[:3])

    __rmul__=__mul__

    def sign(self):
        return self.F.sign(self.c)

    def __lt__(self,x):
        return (self-self.coerced(x)).sign()<0

    def __le__(self,x):
        return (self-self.coerced(x)).sign()<=0

class Field:
    def __init__(self,mod,lo,hi):
        self.mod=mod
        self.lo,self.hi=Q(lo),Q(hi)
        self.cache={}
        # Monic cubic, signed remainder coefficients, no rational root.
        assert mod[0] != 0 and all(self.pol(Q(i))!=0 for i in
                 range(-abs(mod[0]),abs(mod[0])+1))
        assert 0<self.lo<self.hi and self.pol(self.lo)<0<self.pol(self.hi)
        # Derivative is nonnegative at lo and increasing from there.
        assert 3*self.lo*self.lo-2*mod[2]*self.lo-mod[1]>=0
        assert 6*self.lo-2*mod[2]>0

    def pol(self,t):
        return t**3-self.mod[2]*t*t-self.mod[1]*t-self.mod[0]

    def e(self,a=0,b=0,c=0):
        return Elem(self,(Q(a),Q(b),Q(c)))

    def sign(self,c):
        if c in self.cache:
            return self.cache[c]
        if all(x==0 for x in c):
            return 0
        for _ in range(512):
            a,b=self.lo,self.hi
            lows=[min(x*a**i,x*b**i) for i,x in enumerate(c)]
            highs=[max(x*a**i,x*b**i) for i,x in enumerate(c)]
            if sum(lows)>0 or sum(highs)<0:
                sign=1 if sum(lows)>0 else -1
                self.cache[c]=sign
                return sign
            m=(a+b)/2
            q=self.pol(m)
            assert q!=0
            if q<0:
                self.lo=m
            else:
                self.hi=m
        raise ValueError("root sign interval cap")


def dot(l,d):
    return sum(x*y for x,y in zip(l,d))


def starts(w,l,x):
    p=[x]
    for a in w:
        p.append(p[-1]+l[a])
    return p


def overlay(u,v,l,x,y):
    a,b=starts(u,l,x),starts(v,l,y)
    i=j=0
    while i<len(u) and j<len(v):
        h=min(a[i+1],b[j+1])-max(a[i],b[j])
        if h.sign()>0:
            yield i,j,h,b[j]-a[i]
        ai,bj=a[i+1],b[j+1]
        i+=ai<=bj
        j+=bj<=ai


def mass(p,l):
    a,b,d=p
    F=l[0].F
    t=-dot(l,d)
    return max(F.e(),min(l[a],t+l[b])-max(F.e(),t))


def occurrences(u,v,l):
    zero=l[0].F.e()
    out=[]
    for i,j,h,t in overlay(u,v,l,zero,zero):
        p=(u[i],v[j],minus(counts(u[:i]),counts(v[:j])))
        assert t==-dot(l,p[2])
        out.append((i,j,p,h))
    return out


def children(s,l,beta,p):
    a,b,d=p
    u,v=s[a],s[b]
    r=[]
    for i,j,h,t in overlay(u,v,l,beta.F.e(),-beta*dot(l,d)):
        q=(u[i],v[j],plus(act(s,d),minus(counts(u[:i]),counts(v[:j]))))
        assert t==-dot(l,q[2]) and mass(q,l)==h
        assert (t.sign()==0 and q[0]==q[1])==integral_diagonal(q)
        r.append((i,j,q,h))
    assert sum(h for _,_,_,h in r)==beta*mass(p,l)
    return r


def transport(s,l,beta,u,v,tab):
    old=occurrences(u,v,l)
    fu,fv=inflate(s,u),inflate(s,v)
    ao=[sum(len(s[a]) for a in u[:i]) for i in range(len(u)+1)]
    bo=[sum(len(s[b]) for b in v[:j]) for j in range(len(v)+1)]
    reconstructed=[]
    for i,j,p,h in old:
        reconstructed.extend((ao[i]+a,bo[j]+b,q,m) for a,b,q,m in tab[p])
    actual=occurrences(fu,fv,l)
    assert sorted(reconstructed,key=lambda t:t[:3])==sorted(actual,key=lambda t:t[:3])
    local=[]
    for lo,hi,a,b in balanced_blocks(fu,fv):
        local.extend((lo+i,lo+j,p,h) for i,j,p,h in occurrences(a,b,l))
    assert local==actual
    return len(actual)


def example(name,s,mod,lo,hi,coeffs):
    F=Field(mod,lo,hi)
    beta=F.e(0,1,0)
    l=tuple(F.e(*c) for c in coeffs)
    assert all(h.sign()>0 for h in l)
    assert all(sum(l[b] for b in s[a])==beta*l[a] for a in ALPHABET)
    a,b,c=[x.c for x in l]
    assert sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in ALPHABET)!=0
    total=ordinals=word_marks=0
    max_depth=0
    for a,b in combinations(ALPHABET,2):
        u,v=(a,b),(b,a)
        seeds={p for _,_,p,_ in occurrences(u,v,l)}
        tab={}
        def row(p):
            if p not in tab:
                tab[p]=children(s,l,beta,p)
            return [q for _,_,q,_ in tab[p]]
        reached=closure(seeds,row,cap=20000)
        bad={p for p in reached if not integral_diagonal(p)}
        strict=set(bad)
        h={p:mass(p,l) for p in strict}
        D=0
        while bad:
            new={p for p in bad if all(q in bad for _,_,q,_ in tab[p])}
            require(new!=bad, "closed strict region in actual fixture")
            bad=new
            D+=1
        # Multiplicity-preserving, unnormalized exact block recurrence.
        f=dict(h)
        power=F.e(1)
        for _ in range(D):
            power=power*beta
            f={p:sum((f[q] for _,_,q,_ in tab[p] if q in strict),F.e()) for p in strict}
        assert all(f[p]<power*h[p] for p in strict)
        q=Q(1,2)
        while not all(f[p]<=q*power*h[p] for p in strict):
            q=(1+q)/2
            require(q.denominator<=2**20,"dyadic q cap")
        assert 0<q<1
        for _ in range(3):
            word_marks+=transport(s,l,beta,u,v,tab)
            u,v=inflate(s,u),inflate(s,v)
        total+=len(strict)
        ordinals+=sum(len(tab[p]) for p in strict)
        max_depth=max(max_depth,D)
        print(name,"seed",str(a)+str(b),"strict",len(strict),"D",D,"q",str(q))
    print(name,"TOTAL",total,"strict;",ordinals,"ordered children;",
          word_marks,"whole-word transported marks; max D",max_depth)


if __name__=="__main__":
    example("Tribonacci",((0,1),(0,2),(0,)),(1,1,1),1,2,
            ((0,1,0),(0,-1,1),(1,0,0)))
    for k in (1,2,3):
        example("literal-k"+str(k),((1,),(0,)+(1,)*k+(2,),(0,0,1)),
                (2,2,k),max(2,k),k+2,((1,0,0),(0,1,0),(-1,-k,1)))
    print("PASS exact native integral packets and cubic block controls (finite fixtures)")
