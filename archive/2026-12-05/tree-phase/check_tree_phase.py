"""Exact exploratory oracle. No production kernel; fail on any mismatch."""
from itertools import product
from collections import deque
from fractions import Fraction

A = range(3)
WORDS = [(a,) for a in A] + list(product(A, repeat=2))

def legal(s):
    e = {p for w in s for p in zip(w,w[1:])}
    while True:
        z = e | {(s[b][-1],s[a][0]) for b,a in e}
        if z == e: return sorted(e)
        e = z

def pairs(w): return list(zip(w,w[1:]))
def power(f, x, n):
    for _ in range(n): x = f(x)
    return x

def pot(vertices, edges, co):
    adj = {v:[] for v in vertices}
    for (s,t),c in zip(edges,co):
        adj[s].append((t,c)); adj[t].append((s,-c))
    p={}; components=0
    for v in vertices:
        if v in p: continue
        components+=1; p[v]=0; q=deque([v])
        while q:
            x=q.popleft()
            for y,c in adj[x]:
                z=p[x]+c
                if y in p:
                    if p[y]!=z: return None,components
                else: p[y]=z; q.append(y)
    return p,components

def run():
    counts=dict(substitutions=0,connected_tree=0,forest_disconnected=0,cyclic=0,basis_normalizations=0,edge_identities=0,cyclic_refusals=0,transient_cases=0,transient_nonzero=0)
    for s in product(WORDS, repeat=3):
        counts['substitutions']+=1
        le=legal(s); f=lambda e:(s[e[0]][-1],s[e[1]][0]); vmap=lambda v:(v[0],s[v[1]][0 if v[0]==0 else -1])
        vertices=list(product(range(2),A)); ends=lambda e:((1,e[0]),(0,e[1]))
        n=6 # every ternary endpoint map is idempotent after six
        re={e:power(f,e,n) for e in le}; rv={v:power(vmap,v,n) for v in vertices}
        assert all(power(f,x,n)==x for x in re.values()) and all(power(vmap,x,n)==x for x in rv.values())
        ee=sorted(set(re.values())); vv=sorted(set(rv.values())); edges=[ends(e) for e in ee]
        _,cc=pot(vv,edges,[0]*len(ee)); beta=len(ee)-len(vv)+cc
        if beta:
            counts['cyclic']+=1
            # The restriction to eventual edges is onto, so some basis is not a gradient.
            assert any(pot(vv,edges,[int(e==x) for e in ee])[0] is None for x in ee)
            counts['cyclic_refusals']+=1
            continue
        counts['connected_tree' if cc==1 else 'forest_disconnected']+=1
        counts['transient_cases']+=len(ee)<len(le)
        # each basis cochain of the FULL graph; compare literal expansion with iterated path pullback
        for idx in range(3+len(le)):
            origT=[int(a==idx) for a in A]; origF={e:int(3+j==idx) for j,e in enumerate(le)}
            t=origT[:]; h=origF.copy()
            for _ in range(n):
                t,h=([sum(t[a] for a in w)+sum(h[e] for e in pairs(w)) for w in s],{e:h[f(e)] for e in le})
            def subst(w):return tuple(a for b in w for a in s[b])
            for a in A:
                w=(a,)
                for _ in range(n): w=subst(w)
                assert t[a]==sum(origT[b] for b in w)+sum(origF[e] for e in pairs(w))
            assert all(h[e]==origF[re[e]] for e in le)
            p,_=pot(vv,edges,[origF[e] for e in ee]); assert p is not None
            q={v:p[rv[v]] for v in vertices}
            w=[t[a]-(q[1,a]-q[0,a]) for a in A]
            assert all(t[a]==w[a]+q[1,a]-q[0,a] for a in A)
            for e in le:
                b,a=e; assert h[e]==q[0,a]-q[1,b]
                if e not in ee and h[e]:counts['transient_nonzero']+=1
            counts['basis_normalizations']+=1
            counts['edge_identities']+=3+len(le)
    assert counts['cyclic_refusals'] and counts['transient_nonzero']
    for k,v in counts.items():print(k,v)
    # A bounded residual of a phase is needed: arbitrary drift cannot be corrected by a bounded potential.
    print('negative_controls cyclic unit cochain and nonzero transient pullback PASS')
    # Circle phase in half-turn units modulo 2. Same-colour segments are constant.
    def phase(a,b,t): return (a + (t if a!=b else 0)) % 2
    words=segments=swap=joins=0
    for n in range(2,7):
        for w in product(range(2),repeat=n):
            if len(set(w))!=2:continue
            words+=1
            for a,b in zip(w,w[1:]):
                segments+=1
                assert phase(a,b,Fraction(0))==a and phase(a,b,Fraction(1))==b
                joins+=2
                for k in range(9):
                    t=Fraction(k,8)
                    assert (phase(1-a,1-b,t)-phase(a,b,t))%2==1
                    swap+=1
    print('phase_colour_words',words)
    print('phase_segments',segments)
    print('phase_endpoint_checks',joins)
    print('phase_swap_checks',swap)
    assert phase(0,0,Fraction(1))==0 # a forced half-turn would give 1, wrong
    print('phase_same_colour_control PASS')
if __name__=='__main__': run()
