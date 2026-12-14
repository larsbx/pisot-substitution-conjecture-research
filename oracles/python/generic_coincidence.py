"""Independent exact finite literal oracle for the degree-generic contract.
Uses Python Fraction and integer tuples; no floating arithmetic. The canonical
producer uses shared Mojo rational-polynomial arithmetic and precomputed prefixes.
The replay checks every state, every occurrence index, every selected rank and
mass coefficient. Only the fixed calibration inputs are recognized here.
"""
from fractions import Fraction as F
from collections import deque
import json
import sys

class Refusal(ValueError):
    pass

class Oracle:
    def __init__(self, mod, lo, hi, words, lengths):
        self.mod = tuple(map(F, mod)); self.n = len(words); self.d = len(mod)-1
        if self.d < 1 or self.mod[-1] != 1 or not 1 <= lo < hi or not words or any(not w or any(not 0 <= a < self.n for a in w) for w in words):
            raise Refusal('input')
        self.words = words
        self.lengths = tuple(self.reduce(p) for p in lengths)
        self.lo, self.hi = F(lo), F(hi)
        def ev(p, x): return sum(a*x**i for i,a in enumerate(p))
        s = ev(self.mod,self.lo)
        if s*ev(self.mod,self.hi) >= 0: raise Refusal('bracket')
        for _ in range(60):
            m=(self.lo+self.hi)/2; v=ev(self.mod,m)
            if v == 0: self.lo=self.hi=m; break
            if s*v > 0: self.lo=m
            else: self.hi=m
        # Fixed fixtures have a single root in the bracket; the canonical
        # adapter separately checks Sturm isolation, not supplied by this oracle.
        if len(self.lengths) != self.n or any(self.sign(p)<=0 for p in self.lengths): raise Refusal('length')
        for a,w in enumerate(words):
            if self.sum(self.lengths[b] for b in w) != self.scale_beta(self.lengths[a]): raise Refusal('scaling')
    def reduce(self,p):
        a=list(map(F,p)); d=self.d
        while len(a)>d:
            z=a.pop(); k=len(a)-d
            for j in range(d): a[k+j]-=z*self.mod[j]
        return tuple(a+[F(0)]*(d-len(a)))
    def sum(self, ps):
        acc=[F(0)]*self.d
        for p in ps:
            for i,x in enumerate(p): acc[i]+=x
        return tuple(acc)
    def smul(self,p,n): return tuple(n*x for x in p)
    def sub(self,p,q): return self.sum([p,self.smul(q,-1)])
    def scale_beta(self,p): return self.reduce([0,*p])
    def sign(self,p):
        # Term-by-term power bounds, unlike canonical interval Horner.
        l=sum(a*(self.lo if a>=0 else self.hi)**i for i,a in enumerate(p))
        h=sum(a*(self.hi if a>=0 else self.lo)**i for i,a in enumerate(p))
        if l>0:return 1
        if h<0:return -1
        if l==h==0:return 0
        raise Refusal('unresolved')
    def shift(self,v): return self.sum(self.smul(p,k) for p,k in zip(self.lengths,v))
    def diagonal(self,s):return s[0]==s[1] and not any(s[2])
    def mass(self,s):
        a,b,v=s; w=self.shift(v); r=self.sum([w,self.lengths[b]])
        if self.sign(self.sub(r,self.lengths[a]))>0:r=self.lengths[a]
        left=w if self.sign(w)>0 else self.reduce([])
        m=self.sub(r,left)
        return m if self.sign(m)>0 else self.reduce([])
    def swaps(self):
        out=[]
        for a in range(self.n):
            for b in range(self.n):
                if a==b:continue
                for i in range(2):
                    for j in range(2):
                        v=tuple(int(j==1 and k==b)-int(i==1 and k==a) for k in range(self.n))
                        s=((a,b)[i],(b,a)[j],v)
                        if not self.diagonal(s) and any(self.mass(s)) and s not in out:out.append(s)
        return out
    def children(self,s):
        a,b,v=s
        for i,c in enumerate(self.words[a]):
            for j,e in enumerate(self.words[b]):
                # Recount the actual word prefixes for every occurrence.
                d=tuple(sum(v[k]*self.words[k].count(z) for k in range(self.n))+self.words[b][:j].count(z)-self.words[a][:i].count(z) for z in range(self.n))
                yield i,j,(c,e,d)
    def explore(self,seeds,cap=20000,paircap=2000000):
        states=list(dict.fromkeys(seeds)); ids={s:i for i,s in enumerate(states)}; rows=[]; pairs=0
        if len(states)>cap or any(self.diagonal(s) or not any(self.mass(s)) for s in states):raise Refusal('seed or cap')
        for s in states:
            h=self.mass(s); edges=[];loss=None; masses=[]
            for i,j,c in self.children(s):
                pairs+=1
                if pairs>paircap:raise Refusal('paircap')
                m=self.mass(c)
                if not any(m):continue
                masses.append(m)
                if self.diagonal(c):
                    if loss is None:loss=[i,j]
                else:
                    if c not in ids:
                        if len(states)>=cap:raise Refusal('statecap')
                        ids[c]=len(states);states.append(c)
                    edges.append([ids[c],i,j])
            if self.sum(masses)!=self.scale_beta(h):raise Refusal('mass')
            rows.append((s,h,edges,loss))
        return rows
    def certificate(self,seeds,cap=20000):
        rows=self.explore(seeds,cap);n=len(rows);r=[None]*n
        # Independent forward distance relaxation (no producer reverse BFS).
        for i,row in enumerate(rows):
            if row[3] is not None:r[i]=0
        for _ in range(n):
            for i,row in enumerate(rows):
                ms=[r[w]+1 for w,_,_ in row[2] if r[w] is not None]
                if ms:r[i]=min([*ms,*([r[i]] if r[i] is not None else [])])
        if any(x is None for x in r):raise Refusal('nonproductive')
        selected=[next((j for j,(w,_,_) in enumerate(row[2]) if r[w]+1==r[i]),-1) if r[i]>0 else -1 for i,row in enumerate(rows)]
        D=max(r,default=0)+1; retained=[row[1] for row in rows]; scaled=retained[:]
        for _ in range(D):
            retained=[self.sum(retained[w] for w,_,_ in row[2]) for row in rows];scaled=[self.scale_beta(x) for x in scaled]
        den=2
        while den<=1048576:
            if all(self.sign(self.sub(self.smul(x,den-1),self.smul(y,den)))>=0 for x,y in zip(scaled,retained)):break
            den*=2
        else:raise Refusal('coefficient cap')
        records=[]
        for v,((a,b,d),h,e,l) in enumerate(rows):
            mass=list(h)
            while mass and mass[-1]==0:mass.pop()
            records.append([v,a,b,list(d),[str(x) for x in mass],e,l or [-1,-1],r[v],selected[v]])
        return [len(seeds),n,D,den-1,den],records

def fixture(name):
    if name=='nonunit':
        o=Oracle([-2,-2,-2,1],2,3,[[1],[0,1,1,2],[0,0,1]],[[1],[0,1],[-1,-2,1]])
        return o,o.swaps()
    n=int(name); o=Oracle([-1]*n+[1],1,2,[[0,i+1] if i+1<n else [0] for i in range(n)],[[-1]*i+[1] for i in range(n)])
    return o,o.swaps()

def replay(log):
    expected={name:fixture(name) for name in ['2','3','4','5','10','nonunit']}
    actual={name:[] for name in expected}; summaries={}; fields={}
    for line in log.splitlines():
        if line.startswith('ROW|'):
            _,name,body=line.split('|',2)
            if name not in actual:raise Refusal('unknown case')
            actual[name].append(json.loads(body))
        elif line.startswith('FIELD|'):
            _,name,body=line.split('|',2)
            if name not in expected or name in fields:raise Refusal('unknown or duplicate field')
            fields[name]=json.loads(body)
        elif line.startswith('CASE|'):
            _,name,body=line.split('|',2)
            if name not in actual or name in summaries:raise Refusal('duplicate case')
            summaries[name]=json.loads(body)
    for name,(o,seeds) in expected.items():
        if name not in fields:raise Refusal(f'missing field {name}')
        mod,lo,hi,words,lengths,ss=fields[name]
        lo,hi=F(lo),F(hi)
        def ev(x):return sum(a*x**i for i,a in enumerate(o.mod))
        if tuple(map(F,mod))!=o.mod or words!=o.words or tuple(o.reduce(p) for p in lengths)!=o.lengths or not 1<lo<=hi or ev(lo)*ev(hi)>0 or hi<o.lo or o.hi<lo:
            raise Refusal(f'field mismatch {name}')
        if ss!=[[a,b,list(d)] for a,b,d in seeds]:raise Refusal(f'seed mismatch {name}')
        summary,rows=o.certificate(seeds)
        if summaries.get(name)!=summary or actual[name]!=rows:raise Refusal(f'row/summary mismatch {name}')
        print('EXACT REPLAY',name,*summary)

if __name__=='__main__':
    replay(open(sys.argv[1]).read())
