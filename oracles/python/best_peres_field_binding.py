"""Independent calibration of the exact cubic field and native lattice bridge.

This oracle uses arbitrary integers and rational interval arithmetic; it does
not purport to identify the Lean Perron root or discharge native premises.
"""
from fractions import Fraction as Q
import sympy as sp

def det(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
            -b[0]*(a[1]*c[2]-a[2]*c[1])
            +c[0]*(a[1]*b[2]-a[2]*b[1]))

def native_delta(lengths, shift):
    a,b,c = lengths
    d = det(a,b,c)
    if not d:
        raise ValueError("singular map")
    z = tuple(-x for x in shift)
    n = (det(z,b,c),det(a,z,c),det(a,b,z))
    if any(x%d for x in n):
        raise ValueError("off lattice")
    return tuple(x//d for x in n)

def mul_beta(c,a):
    return (-c[0]*a[2],a[0]-c[1]*a[2],a[1]-c[2]*a[2])

def lower(a,lo,hi):
    if not 0 <= lo <= hi:
        raise ValueError("invalid interval")
    return a[0]+a[1]*(lo if a[1]>=0 else hi)+a[2]*(lo if a[2]>=0 else hi)**2

def isolate_perron(c, eps=Q(1,2**20)):
    x = sp.Symbol("x")
    p = sp.Poly(x**3+c[2]*x**2+c[1]*x+c[0],x)
    if not p.is_irreducible:
        raise ValueError("reducible cubic")
    intervals = p.intervals(eps=sp.Rational(eps.numerator,eps.denominator))
    above = [(Q(lo),Q(hi)) for (lo,hi),m in intervals if lo>1 and m==1]
    if len(above)!=1 or any(lo<=1<hi for (lo,hi),_ in intervals):
        raise ValueError("ambiguous expanding root")
    return above[0]

def comparison(c,a,cap=128):
    if a==(0,0,0):
        return 0,None
    for n in range(8,cap+1,8):
        lo,hi=isolate_perron(c,Q(1,2**n))
        if lower(a,lo,hi)>0:
            return 1,(lo,hi)
        if lower(tuple(-x for x in a),lo,hi)>0:
            return -1,(lo,hi)
    raise ValueError("comparison cap exhausted")

def add(a,b): return tuple(x+y for x,y in zip(a,b))
def scale(a,n): return tuple(n*x for x in a)
def sub(a,b): return add(a,scale(b,-1))
ZERO=(0,0,0)

def replay_payload(payload):
    """Reconstruct every literal row and verify the cross-multiplied block.
    Payload contains only integer coefficients and canonical indexed data."""
    c=tuple(payload["chi"]); sigma=payload["sigma"]
    lengths=tuple(map(tuple,payload["lengths"]))
    if len(c)!=3 or len(sigma)!=3 or len(lengths)!=3 or any(not w or any(a not in range(3) for a in w) for w in sigma):
        raise ValueError("invalid substitution")
    x=sp.Symbol("x")
    M=sp.Matrix([[w.count(a) for w in sigma] for a in range(3)])
    if tuple(reversed(M.charpoly(x).all_coeffs()[1:]))!=c:
        raise ValueError("wrong characteristic polynomial")
    def sign(a): return comparison(c,a)[0]
    def total(w):
        h=ZERO
        for a in w: h=add(h,lengths[a])
        return h
    for a in range(3):
        if sign(lengths[a])<=0 or total(sigma[a])!=mul_beta(c,lengths[a]):
            raise ValueError("invalid length scale")
    def mass(a,b,z):
        end=add(z,lengths[b])
        if sign(sub(end,lengths[a]))>0: end=lengths[a]
        start=z if sign(z)>0 else ZERO
        h=sub(end,start)
        return h if sign(h)>0 else ZERO
    states=[(a,b,tuple(z)) for a,b,z in payload["states"]]
    ids={p:i for i,p in enumerate(states)}
    if len(ids)!=len(states): raise ValueError("duplicate support")
    h=[]; rows=[]; exits=[]; lifts=[]
    for a,b,z in states:
        if a not in range(3) or b not in range(3) or (a==b and z==ZERO) or mass(a,b,z)==ZERO:
            raise ValueError("invalid strict packet")
        h.append(mass(a,b,z)); lifts.append(native_delta(lengths,z))
    for v,(a,b,z) in enumerate(states):
        row=[]; lost=[]
        for i,u in enumerate(sigma[a]):
            for j,w in enumerate(sigma[b]):
                zz=add(mul_beta(c,z),sub(total(sigma[b][:j]),total(sigma[a][:i])))
                if mass(u,w,zz)==ZERO: continue
                r=tuple(sum(sigma[k].count(t)*lifts[v][k] for k in range(3))
                        +sigma[a][:i].count(t)-sigma[b][:j].count(t) for t in range(3))
                if r!=native_delta(lengths,zz): raise ValueError("integral transport mismatch")
                if u==w and zz==ZERO:
                    if r!=ZERO: raise ValueError("false integral diagonal")
                    lost.append([i,j])
                else:
                    dst=ids.get((u,w,zz))
                    if dst is None: raise ValueError("incomplete support")
                    if r!=lifts[dst]: raise ValueError("wrong retained lift")
                    row.append([dst,i,j])
        rows.append(row);exits.append(lost)
    if payload["rows"]!=rows or payload["exits"]!=exits or payload["lifts"]!=[list(r) for r in lifts]:
        raise ValueError("forged serialized row or lift")
    rank=payload["rank"]; choice=payload["choice"]; D=payload["D"]
    num,den=payload["q"]
    if len(rank)!=len(states) or len(choice)!=len(states) or not 1<=D<=max(1,len(states)) or not 0<num<den:
        raise ValueError("invalid certificate dimensions")
    for i,r in enumerate(rank):
        if not 0<=r<D or (r==0)!=bool(exits[i]):
            raise ValueError("false rank")
        if r==0:
            if choice[i] is not None: raise ValueError("false terminal edge")
        elif choice[i] not in rows[i] or rank[choice[i][0]]!=r-1:
            raise ValueError("false descending address")
        if any(r>rank[j]+1 for j,_,_ in rows[i]): raise ValueError("false distance")
    v=h[:]; scaled=h[:]
    for _ in range(D):
        v=[tuple(sum(v[j][k] for j,_,_ in row) for k in range(3)) for row in rows]
        scaled=[mul_beta(c,a) for a in scaled]
    differences=[sub(scale(a,num),scale(b,den)) for a,b in zip(scaled,v)]
    if payload["differences"]!=[list(a) for a in differences] or any(sign(a)<0 for a in differences):
        raise ValueError("false block")
    return differences
