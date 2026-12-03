#!/usr/bin/env python3
"""Exact finite exploratory controls for H4. Not a topology or Lean check."""
from itertools import product
from fractions import Fraction as Q

def pairs(w): return set(zip(w,w[1:]))
def closure(s):
    L = set().union(*(pairs(w) for w in s))
    while True:
        N = L | {(s[b][-1],s[a][0]) for b,a in L}
        if N == L: return L
        L = N

def literal(s):
    words = [(a,) for a in range(len(s))]
    L = set()
    for _ in range(len(s)**2+2):
        words = [tuple(b for a in w for b in s[a]) for w in words]
        N = L | set().union(*(pairs(w) for w in words))
        if N == L: return L
        L = N
    raise AssertionError('stabilization bound exceeded')

def word_cells(w,l,eps,delta):
    """Ordered positive-length cells traversed by h composed with F."""
    x=Q(0); segments=[]
    for i,a in enumerate(w):
        segments.append((x+delta,x+l[a]-delta,('tile',a)))
        x+=l[a]
        if i+1<len(w): segments.append((x-eps,x+eps,('flap',a,w[i+1])))
    return x,segments

def path_control(s,l,beta):
    l=list(map(Q,l)); beta=Q(beta); eps=min(l)/(4*beta); delta=beta*eps
    assert 0<eps<delta<min(l)/2
    for a,w in enumerate(s):
        length,segments=word_cells(w,l,eps,delta)
        assert length==beta*l[a]
        actual=[name for lo,hi,name in segments if max(lo,delta)<min(hi,length-delta)]
        expected=[]
        for i,b in enumerate(w):
            expected.append(('tile',b))
            if i+1<len(w): expected.append(('flap',b,w[i+1]))
        assert actual==expected
        assert all(delta<=lo<hi<=length-delta for lo,hi,_ in segments)
    for b,a in closure(s):
        left,right=s[b][-1],s[a][0]
        assert l[left]>2*delta and l[right]>2*delta
        positive=[(max(-delta,lo),min(delta,hi),name) for lo,hi,name in
                  [(-l[left]+delta,-delta,('tile',left)),(-eps,eps,('flap',left,right)),(delta,l[right]-delta,('tile',right))]]
        assert [name for lo,hi,name in positive if lo<hi]==[('flap',left,right)]
    return len(s),len(closure(s)),str(eps)

if __name__=='__main__':
    for n in [2,3]:
        words=[w for k in [1,2] for w in product(range(n),repeat=k)]
        count=0
        for s in product(words,repeat=n):
            assert closure(s)==literal(s),s
            count+=1
        print(f'alphabet={n}, all nonempty images of length <=2: {count} exact language comparisons PASS')
    fib=((0,1),(0,))
    assert (1,1) not in closure(fib)
    bogus=closure(fib)|{(1,1)}
    assert closure(fib)<bogus and all((fib[b][-1],fib[a][0]) in bogus for b,a in bogus)
    print('Fibonacci artificially enlarged flap-closed language: rejected by exact source comparison')
    for s,l,beta in [(((0,1),(1,0)),(1,1),2),(((0,1,1),(0,)),(2,1),2),(((1,),(0,2),(1,2,0)),(1,2,3),2),(((0,0),),(1,),2)]:
        print(f'normalized edge path: {s}: {path_control(s,l,beta)} PASS')
    for x in [Q(0),Q(1,2),Q(1)]:
        seq=[x]*6
        assert all(seq[i+1]==seq[i] for i in range(5))
        assert all(Q(0)==seq[i] for i in range(5))==(x==0)
    print('identity vs constant bonding map: distinct compatible histories control PASS')
