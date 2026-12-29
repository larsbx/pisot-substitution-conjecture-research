"""Independent concrete-word oracle plus symbolic interval replay. Python 3.10+."""
from collections import Counter, deque, defaultdict
from itertools import product
import json
from pathlib import Path
from functools import cache

def need(v,why):
    if not v: raise ValueError(why)

def cubic(k,x,d):
    return x**3-k*x*x*d-2*x*d*d-2*d**3

@cache
def bracket(k):
    d=1000000
    l,r=k*d,(k+2)*d
    while r-l>1:
        m=(l+r)//2
        if cubic(k,m,d)>0: r=m
        else: l=m
    need(cubic(k,l,d)<0<cubic(k,r,d),'root')
    return l,r,d

@cache
def sign(k,x,y,z):
    # Interval enclosure of each monomial, without floating point.
    if x==y==z==0: return 0
    l,r,d=bracket(k)
    c=2*z*d*d
    u=(x+z)*d
    s,t=sorted((u*l,u*r))
    v,w=sorted((y*l*l,y*r*r))
    if c+s+v>0: return 1
    if c+t+w<0: return -1
    raise ValueError(('indeterminate',k,x,y,z))

E=[(1,0,0),(0,1,0),(0,0,1)]
def add(x,y): return tuple(a+b for a,b in zip(x,y,strict=True))
def sub(x,y): return tuple(a-b for a,b in zip(x,y,strict=True))
def margins(p):
    a,b,*d=p
    return add(d,E[a]),sub(E[b],d)
def strict(k,p): return all(sign(k,*m)>0 for m in margins(p))

def marks(word):
    for i,a in enumerate(word):
        yield i,a,tuple(word[:i].count(b) for b in range(3))
def pairs(u,v,base=(0,0,0)):
    for (i,a,d),(j,b,e) in product(marks(u),marks(v)):
        yield i,j,(a,b,*add(base,sub(d,e)))

def dist(edges,starts,reverse):
    adj=defaultdict(set)
    for u,targets in edges.items():
        for v in targets:
            if reverse: adj[v].add(u)
            else: adj[u].add(v)
    d=dict.fromkeys(starts,0)
    q=deque(d)
    while q:
        u=q.popleft()
        for v in adj[u]:
            if v not in d:
                d[v]=1+d[u]
                q.append(v)
    need(d.keys()==edges.keys(),'unreachable')
    return d

def concrete(k):
    words=((1,),(0,)+(1,)*k+(2,),(0,0,1))
    M=[[w.count(a) for w in words] for a in range(3)]
    power=[[sum(M[a][i]*M[i][b] for i in range(3)) for b in range(3)] for a in range(3)]
    need(min(map(min,power))>0 and max(map(len,words))==k+2,'K or m')
    starts=[(a,b,i,j,p) for a,b in product(range(3),repeat=2) if a!=b
            for i,j,p in pairs((a,b),(b,a)) if strict(k,p)]
    todo=list(dict.fromkeys(x[-1] for x in starts))
    seen=set(todo)
    edges={}
    total=0
    for p in todo:
        a,b,*d=p
        base=tuple(sum(u*v for u,v in zip(row,d)) for row in M)
        edges[p]=defaultdict(list)
        for i,j,q in pairs(words[a],words[b],base):
            total+=1
            if strict(k,q):
                edges[p][q].append((i,j))
                if q not in seen:
                    seen.add(q)
                    todo.append(q)
                    need(len(todo)<=2000,'state cap exceeded')
    depths=dist(edges,[x[-1] for x in starts],False)
    zero=dist(edges,[p for p in todo if not any(p[2:])],True)
    rank=dist(edges,[p for p in todo if p[0]==p[1] and not any(p[2:])],True)
    print('k',k,'bracket',bracket(k),'packets',len(todo),'seed marks',len(starts),
          'tested',total,'strict',sum(len(v) for t in edges.values() for v in t.values()),
          'projected',sum(map(len,edges.values())),'reach',max(depths.values()),
          'zero',max(zero.values()),'labelled',max(rank.values()),'hist',sorted(Counter(rank.values()).items()),
          'budget',2*(k+2)**(max(rank.values())+2))
    return edges,depths,zero,rank,starts


# Symbolic blocks (label, x, y min, y max, index-y). Affine pairs are
# (slope, intercept) in k, including the two coincident 0 labels in image 2.
O=(0,0)
B=[[(1,0,O,O,0)],
   [(0,0,O,O,0),(1,1,O,(1,-1),1),(2,1,(1,0),(1,0),1)],
   [(0,0,O,O,0),(0,1,O,O,1),(1,2,O,O,2)]]
def ev(f,k): return f[0]*k+f[1]
def cone(m):
    x,y,z=m
    c=(y,8*y+x+z,16*y+4*x+6*z)
    need(min(c)>=0 or max(c)<=0,('mixed',m,c))
    return max(c)>0

def symbolic(data):
    E4,dep,zero,rank,seeds=data[4]
    check=defaultdict(set)
    blocks=[]
    for a,b in product(range(3),repeat=2):
        if a!=b:
            for i,j,p in pairs((a,b),(b,a)):
                need(all([cone(m) for m in margins(p)])==((a,b,i,j,p) in seeds),'seed')
    for p in sorted(E4):
        a,b,x,y,z=p
        need(all([cone(m) for m in margins(p)]),'noninterior')
        for u,v in product(B[a],B[b]):
            A,r,l,h,i=u
            D,s,g,f,j=v
            X=y+2*z+r-s
            Z=y
            need(abs(X)<=3 and abs(Z)<=1,'outer')
            L=add((y,x+z),sub(l,f))
            H=add((y,x+z),sub(h,g))
            ok=[]
            for n in range(-2,3):
                # Solve L(k)<=n<=H(k) on the integers without sampling.
                start,end=4,None
                for slope,c in (sub(L,(0,n)),sub((0,n),H)):
                    if slope<0: start=max(start,-((-c)//(-slope)))
                    elif slope>0: end=min(end if end is not None else (-c)//slope,(-c)//slope)
                    elif c>0: end=3
                if end is not None and end<start: continue
                q=(A,D,X,n,Z)
                if all([cone(m) for m in margins(q)]):
                    need(q in E4 and start in (4,5) and end is None,('unexpected',p,q,start,end))
                    need(rank[p]<=rank[q]+1 and zero[p]<=zero[q]+1,'shortcut')
                    ok.append([n,start,q])
                    check[start].add((p,q))
            blocks.append([p,u,v,X,Z,L,H,ok])
    print('blocks',len(blocks),'strict slices',Counter(t for row in blocks for n,t,q in row[-1]))
    need(len(blocks)==451,'blocks')
    for k in range(4,7):
        edges,d,r0,r,ss=data[k]
        need((r0,r,ss)==(zero,rank,seeds),'changed ranks or seeds')
        decoded=defaultdict(set)
        for p,u,v,X,Z,L,H,items in blocks:
            for n,t,q in items:
                if k<t: continue
                diff=n-ev((p[3],p[2]+p[4]),k)
                for w in range(max(ev(u[2],k),diff+ev(v[2],k)),min(ev(u[3],k),diff+ev(v[3],k))+1):
                    decoded[p,q].add((w+u[4],w-diff+v[4]))
        need(decoded=={(p,q):set(ij) for p,row in edges.items() for q,ij in row.items()},'literal fibers')
    print('extra edges',sorted(check[5]-check[4]))
    return blocks

def leanp(p):
    return '⟨'+','.join(map(str,p))+'⟩'

def export(k,data,blocks):
    edges,d,z,r,seeds=data
    rev=defaultdict(list)
    for p,ts in edges.items():
        for q in ts:
            if d[p]+1==d[q]: rev[q].append(p)
    order=sorted(edges)
    rows=[]
    for p in order:
        par=min(rev[p]) if d[p] else None
        rows.append(dict(packet=p,reach=d[p],zero=z[p],rank=r[p],parent=par,
            edges=[(q,ij) for q,ij in sorted(edges[p].items())]))
    Path(f'k{k}.json').write_text(json.dumps(dict(k=k,rows=rows,seeds=seeds,blocks=blocks),separators=(',',':'))+'\n')
    def tree(rs):
        if not rs:return '.leaf'
        i=len(rs)//2
        a=rs[i]
        pr='some '+leanp(a['parent']) if a['parent'] else 'none'
        row=f"⟨{leanp(a['packet'])},{a['reach']},{a['zero']},{a['rank']},{pr}⟩"
        return '(.node '+tree(rs[:i])+'\n  '+row+' '+tree(rs[i+1:])+')'
    bs=sum(len(B[a])*len(B[b]) for a,b,*_ in order)
    info=(len(rows),max(z.values()),max(r.values()),sum(map(len,edges.values())),2 if k==4 else 0,bs)
    text=f"""import Family
open Family
namespace K{k}
set_option maxRecDepth 32000
set_option maxHeartbeats 0
def table : Tree := {tree(rows)}

theorem accepted : check {k} table = true := by decide +kernel
theorem counts : totals {k} table.rows = {info} := by decide +kernel
#print axioms accepted
#print axioms counts
end K{k}
"""
    Path(f'K{k}.lean').write_text(text)

def main():
    data={k:concrete(k) for k in range(1,7)}
    blocks=symbolic(data)
    for k in range(1,5): export(k,data[k],blocks if k==4 else [])
if __name__=='__main__': main()
