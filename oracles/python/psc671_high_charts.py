#!/usr/bin/env python3
"""Signed, exact high-chart macro descent; bounded calibration only."""
from itertools import accumulate
import random, json
from collections import Counter

class Chart:
    def __init__(self,w,a):
        self.w,self.a=tuple(w),tuple(a); self.L=len(w); self.r=self.L+1
        assert min(w)>=-1 and w.count(-1)<=9 and sum(w)==2 and sum(a)==2
        self.S=list(accumulate(w,initial=0)); self.A=list(accumulate(a,initial=0))
        self.word='B'+''.join('C'+'A'*x+'B'*(1+y) for x,y in zip(a,w))+'C'
        self.P=[tuple(self.word[:i].count(c) for c in 'ABC') for i,c in enumerate(self.word) if c=='C']
        assert self.P==[(self.A[i],1+i+self.S[i],i) for i in range(self.L+1)]
        self.edges=0
    def packet(self,st):
        f,a,t,sg=st; assert 0<=a<=2 and 0<=t<=self.r
        return tuple(sg*x for x in ((2+a,self.r+1+t,-1) if f=='T' else (-2-a,-self.r-1-t,2)))
    def cut(self,st,nxt,i,k):
        if st[3]==-1:i,k=k,i
        assert 0<=i<=self.L and 0<=k<=self.L
        x,y,z=self.packet(st); M=(2*z,x+(self.r+2)*z,y+self.r*z)
        assert self.packet(nxt)==tuple(m+b-a for m,a,b in zip(M,self.P[i],self.P[k])),(st,nxt,i,k)
        self.edges+=1
        return nxt,(i,k)
    def windows(self,g):
        return [(self.S[v+g]-self.S[v],self.A[v+g]-self.A[v],v) for v in range(self.L-g+1)] if 0<=g<=self.L else []
    def omissions(self,j):
        return [(2-w,2-b,v) for w,b,v in self.windows(self.L-j)]
    def qmacro(self,st):
        f,a,s,sg=st; assert f=='Q' and 12<=s<=self.L
        e,b,p=min(self.omissions(s-1)); t=s-1-a+e
        assert t>=0
        nxt=('T',b,t,sg); path=[self.cut(st,nxt,self.L-s+1+p,p)]
        if t<=s:return path,'direct'
        if e==2:
            assert a==0 and t==s+1
            w,c,v=min(self.windows(s)); assert w<=0
            path.append(self.cut(nxt,('Q',c,s-1-b+w,sg),v+s,v));return path,'net2'
        assert e>=3
        while nxt[2]>=12:
            _,b,t,sg=nxt
            w,c,v=min(self.windows(t));assert w<=-1
            out=('T',c,t-1-b+w,-sg);assert 0<=out[2]<=t-2
            path.append(self.cut(nxt,out,v+t,v));nxt=out
        return path,'drain'
    def tmacro(self,st):
        f,a,t,sg=st; assert f=='T' and 12<=t<=self.L
        w,b,v=min(self.windows(t))
        if w<=0:
            return [self.cut(st,('T',b,t-1-a+w,-sg),v+t,v)],'Tdrain'
        q=self.L//(t-1)
        assert q*(a+2)>11
        w,b,v=min(x for x in self.windows(t-1) if x[0]>=-(t-2-a));assert w<=a+1
        return [self.cut(st,('Q',b,t-2-a+w,sg),v+t-1,v)],'Treturn'
    def reduce(self,st):
        hist=Counter(); path=[]
        assert 6*(st[2]-1)<=self.L
        while st[2]>=12:
            macro,kind=(self.qmacro(st) if st[0]=='Q' else self.tmacro(st))
            nxt=macro[-1][0]; assert rank(nxt)<rank(st) and nxt[2]<=st[2]
            hist[kind]+=1;path.extend(macro);st=nxt
        return st,path,hist

def rank(st):
    f,a,t,_=st;return 10*t+5*(f=='Q')+4-a

def main():
    rng=random.Random(672); n=0; hist=Counter(); maxedges=0; count=0
    for s in (12,13,17,24,40):
        for L in (6*(s-1),10*s+2,20*s+2):
            for e in (None,0,1,2,3,4,5):
                for repeat in range(6):
                    w=[0]*L; a=[0]*L
                    if e is None:
                        d=rng.randrange(10)
                        for i in rng.sample(range(L),d):w[i]=-1
                        for _ in range(d+2):w[rng.choice([i for i in range(L) if w[i]>=0])]+=1
                    else:
                        j=s-1;ends=[0]*j
                        for _ in range(e):ends[rng.randrange(j)]+=1
                        w[:j]=ends;w[-j:]=ends
                        d=rng.randrange(max(0,2*e-2),10);pos=rng.sample(range(j,L-j),2*d-2*e+2)
                        for i in pos[:d]:w[i]=-1
                        for i in pos[d:]:w[i]=1
                    for _ in range(2):a[rng.randrange(L)]+=1
                    C=Chart(w,a)
                    for f in ('Q','T'):
                        for b in range(3):
                            for sg in (-1,1):
                                root=(f,b,s,sg);end,path,h=C.reduce(root);n+=1;hist.update(h);maxedges=max(maxedges,len(path));assert end[2]<=11
                    count+=C.edges
    w=[0]*25;w[12]=2;a=[0]*25;a[-1]=2;C=Chart(w,a);root=('T',0,20,1)
    targets=[]
    for f,g in [('T',20),('Q',19)]:
        for w,b,v in C.windows(g):
            nxt=(f,b,20-(1 if f=='T' else 2)+w,-1 if f=='T' else 1)
            C.cut(root,nxt,v+g,v);targets.append(nxt)
    assert all(rank(t)>=rank(root) for t in targets)
    mid=C.cut(root,('Q',0,20,1),19,0)[0]
    path,kind=C.qmacro(mid);assert rank(path[-1][0])<rank(root)
    w=[0]*33;w[10]=w[22]=1;a=[0]*33;a[0]=2;B=Chart(w,a)
    forced=[]
    for sg in (-1,1):
        control_root=('T',2,12,sg);control_path,kind=B.tmacro(control_root);assert kind=='Treturn' and rank(control_path[-1][0])<rank(control_root);forced.append(control_path[-1])
    # At t=12, a=2, a gap of net -9 would give an inadmissible counter -1.
    # A sliding gap changes by at most 12, so a valid gap in [-8,3] exists.
    w=[-1]*9+[0,0,11]+[0]*21;a=[2]+[0]*32;D=Chart(w,a)
    g=D.windows(11)
    assert min(x[0] for x in g)==-9
    safe=min(x for x in g if x[0]>=-8)
    assert -8<=safe[0]<=3
    for sg in (-1,1):
        w,b,v=safe;D.cut(('T',2,12,sg),('Q',b,8+w,sg),v+11,v)
    assert (n,count,maxedges)==(7560,34830,30)
    assert len(targets)==13 and min(map(rank,targets))==207
    print(json.dumps(dict(forced_Treturn=forced,fixtures=n//12,roots=n,physical_edges=count,macro_histogram=hist,max_path_edges=maxedges,one_step_T_negative_control=dict(L=25,t=20,targets=len(targets),minimum_rank=min(map(rank,targets)),root_rank=rank(root),two_edge_target=path[-1][0]),safe_boundary_net=safe[0]),indent=2))

if __name__=='__main__':main()
