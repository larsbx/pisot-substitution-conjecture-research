"""Independent checker of the #726 projection; rational interval, no floats."""
import json, copy, sys
from fractions import Fraction as Q
from pathlib import Path

def check(p):
    def require(x):
        if not x: raise ValueError("certificate mismatch")
    s=p["sigma"]; c=p["chi"]; ell=p["lengths"]
    require(len(s)==len(c)==len(ell)==3 and all(w and all(type(a)==int and 0<=a<3 for a in w) for w in s))
    require(all(len(a)==3 for a in ell))
    M=[[w.count(a) for w in s] for a in range(3)]
    def f(x): return x**3+c[2]*x*x+c[1]*x+c[0]
    lo,hi=Q(1),Q(max(map(len,s))+1)
    require(f(lo)<0<f(hi))
    for _ in range(80):
        mid=(lo+hi)/2
        if f(mid)<0: lo=mid
        else: hi=mid
    # IVT ensures at least one root in this bracket; the bounds apply to every such root.
    require(f(lo)<0<=f(hi))
    def sign(a):
        if not any(a): return 0
        b=sum(x*(lo**i if x>=0 else hi**i) for i,x in enumerate(a))
        t=sum(x*(hi**i if x>=0 else lo**i) for i,x in enumerate(a))
        if b>0:return 1
        if t<0:return -1
        raise ValueError("unresolved sign")
    def mulbeta(a): return [-c[0]*a[2],a[0]-c[1]*a[2],a[1]-c[2]*a[2]]
    for b in range(3):
        require(sign(ell[b])==1)
        require([sum(M[a][b]*ell[a][k] for a in range(3)) for k in range(3)]==mulbeta(ell[b]))
    def interior(q):
        a,b,d=q
        z=[sum(d[j]*ell[j][k] for j in range(3)) for k in range(3)]
        return sign([z[k]+ell[a][k] for k in range(3)])>0 and sign([ell[b][k]-z[k] for k in range(3)])>0
    def packet(a,b,d):return a,b,tuple(d)
    states=[packet(*q) for q in p["states"]]; ids={q:i for i,q in enumerate(states)}
    require(len(ids)==len(states)==len(p["rows"])==len(p["ranks"]))
    def prefix(u,v,i,j):return [u[:i].count(a)-v[:j].count(a) for a in range(3)]
    roots=set()
    for a in range(3):
        for b in range(3):
            if a==b:continue
            u,v=[a,b],[b,a]
            for i in range(2):
                for j in range(2):
                    q=packet(u[i],v[j],prefix(u,v,i,j))
                    if interior(q):require(q in ids);roots.add(ids[q])
    require(sorted(roots)==p["seed_ids"])
    for n,q in enumerate(states):
        require(interior(q));a,b,d=q;u,v=s[a],s[b]
        md=[sum(M[k][l]*d[l] for l in range(3)) for k in range(3)]
        row=[]
        for i,x in enumerate(u):
            for j,y in enumerate(v):
                t=packet(x,y,[r+t for r,t in zip(md,prefix(u,v,i,j))])
                if interior(t):
                    require(t in ids);row.append([ids[t],i,j])
        require(row==p["rows"][n])
        require(a==b and not any(d) or any(p["ranks"][t]<p["ranks"][n] for t,_,_ in row))
    K=p["K"];require(type(K)==int and 0<K<=100)
    N=[[int(i==j) for j in range(3)] for i in range(3)]
    for _ in range(K):N=[[sum(N[i][k]*M[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    require(all(x>0 for row in N for x in row))
    D=max(p["ranks"]);m=max(map(len,s))
    require(all(type(r)==int and r>=0 for r in p["ranks"]))
    require((D,m,2*m**(D+K))==(p["D"],p["m"],p["L"]))
    return len(states),D,K,p["L"]

if __name__=="__main__":
    for name in ["nonunit","trib"]:
        p=json.loads((Path(sys.argv[1])/(name+".json")).read_text())
        print(name,check(p))
    p=json.loads((Path(sys.argv[1])/"nonunit.json").read_text())
    mutations={
        "field-sign":lambda q:q["lengths"][0].__setitem__(0,-999),
        "root":lambda q:q["chi"].__setitem__(0,999),
        "edge":lambda q:q["rows"][0].pop(),
        "seed":lambda q:q["seed_ids"].pop(),
        "rank":lambda q:q["ranks"].__setitem__(next(i for i,r in enumerate(q["ranks"]) if r>0),0),
        "budget":lambda q:q.__setitem__("L",q["L"]-1),
        "boundary":lambda q:(q["states"].append([0,0,[1,0,0]]),q["rows"].append([]),q["ranks"].append(0)),
        "empty":lambda q:(q.__setitem__("states",[]),q.__setitem__("rows",[]),q.__setitem__("ranks",[])),
    }
    for k,mutate in mutations.items():
        q=copy.deepcopy(p);mutate(q)
        try:check(q)
        except ValueError:print("REFUSE",k)
        else:raise AssertionError(k)
