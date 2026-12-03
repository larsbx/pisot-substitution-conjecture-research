#!/usr/bin/env python3
"""Exact bounded cubic splitting algebra oracle, not a universal proof."""
from itertools import product
import sympy as s
I3=s.eye(3); I6=s.eye(6); O3=s.zeros(3)
def split_matrices(T,U,D):
    C=s.Matrix([[0,0,D],[1,0,-U],[0,1,T]])
    B=C*C-T*C+U*I3
    X=s.diag(C,C); Y=O3.row_join(-B).col_join(I3.row_join(T*I3-C)); Z=T*I6-X-Y
    assert X*Y==Y*X and X*Z==Z*X and Y*Z==Z*Y
    assert X+Y+Z==T*I6 and X*Y+X*Z+Y*Z==U*I6 and X*Y*Z==D*I6
    for A in (X,Y,Z):
        assert A**3-T*A**2+U*A-D*I6==s.zeros(6)
        assert A.det()==D**2
    return X,Y,Z
def invariants(M):
    z=s.Matrix(M).charpoly().all_coeffs();return -int(z[1]),int(z[2]),-int(z[3])
def incidence(words):return tuple(tuple(w.count(a) for w in words) for a in range(3))
def irred(T,U,D):
    if abs(D)<=1:return False
    return all(r**3-T*r*r+U*r-D for r in range(-abs(D),abs(D)+1) if r and D%r==0)
def triples(d):
    for a in range(d+1):
        for b in range(a,d-a+1):
            c=d-a-b
            if b<=c:yield a,b,c
def spectral_controls(T,U,D,cap,powers=(1,)):
    assert irred(T,U,D)
    X,Y,Z=split_matrices(T,U,D)
    N=cap*max(powers)
    def pows(A):
        out=[I6]
        for _ in range(N):out.append(out[-1]*A)
        return out
    xx,yy,zz=map(pows,(X,Y,Z));count=0
    for n in powers:
        for d in range(1,cap+1):
            for a,b,c in triples(d):
                V=xx[n*a]*yy[n*b]*zz[n*c]
                assert (V-I6).det()!=0,(T,U,D,n,a,b,c)
                count+=1
    return count
def main():
    images=[w for n in (1,2) for w in product(range(3),repeat=n)]
    cubics={invariants(M) for M in {incidence(w) for w in product(images,repeat=3)}}
    chosen=sorted(t for t in cubics if irred(*t))
    counts=sum(spectral_controls(*t,cap=12) for t in chosen)
    print('distinct short incidence cubics',len(cubics),'irreducible nonunit cubics',len(chosen),'exact degree<=12 tests',counts,flush=True)
    for label,t in {'other parity':(2,-1,2),'nilpotent parity':(2,-2,2),'odd norm':(3,-2,3)}.items():
        print(label,t,'degree<=18 powers 1..3',spectral_controls(*t,cap=18,powers=(1,2,3)),flush=True)
    X,Y,Z=split_matrices(1,-1,1)
    assert X*Y*Z==I6 and (X*Y*Z-I6).det()==0
    X,Y,Z=split_matrices(6,11,6)
    assert (X-I6).det()==0
    assert (I6-I6).det()==0
    assert s.diag(1,2).det()==2 and (s.diag(1,2)-s.eye(2)).det()==0
    print('negative controls: unit, reducible, degree zero, determinant-only shortcut passed',flush=True)
if __name__=='__main__':main()
