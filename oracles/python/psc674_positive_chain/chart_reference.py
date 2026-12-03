"""Exact replay for medium-centre T macro; bounded short-centre exploration.
Seeds fixed, finite counts; no claim of exhaustive coverage over rank lists.
"""
from itertools import accumulate
from collections import Counter, deque
import random, json


def rank(st):
    f,a,t,sg=st
    return 10*t+5*(f=='Q')+4-a

class Chart:
    def __init__(self,w,a):
        self.w,self.a=tuple(w),tuple(a); self.L=len(w); self.r=self.L+1
        assert self.L>=12 and len(a)==self.L and min(w)>=-1 and w.count(-1)<=9
        assert sum(w)==2 and min(a)>=0 and sum(a)==2
        self.S=list(accumulate(w,initial=0)); self.A=list(accumulate(a,initial=0))
        self.P=list(zip(self.A,[1+i+s for i,s in enumerate(self.S)],range(self.L+1)))
        self.word='B'+''.join('C'+'A'*x+'B'*(1+y) for x,y in zip(a,w))+'C'
        assert self.P==[tuple(self.word[:i].count(c) for c in 'ABC') for i,c in enumerate(self.word) if c=='C']
        self.checked=0
    def packet(self,st):
        f,a,t,sg=st; assert f in ('T','Q') and sg in (-1,1) and 0<=a<=2 and 0<=t<=self.r
        return tuple(sg*x for x in ((2+a,self.r+1+t,-1) if f=='T' else (-2-a,-self.r-1-t,2)))
    def decode(self,u):
        for sg in (1,-1):
            x,y,z=(sg*v for v in u)
            if z==-1: f,a,t='T',x-2,y-self.r-1
            elif z==2: f,a,t='Q',-x-2,-y-self.r-1
            else: continue
            if 0<=a<=2 and 0<=t<=self.r:return f,a,t,sg
        return None
    def raw(self,st,i,k):
        x,y,z=self.packet(st); M=(2*z,x+(self.r+2)*z,y+self.r*z)
        return tuple(m+b-a for m,a,b in zip(M,self.P[i],self.P[k]))
    def cut(self,st,nxt,v,g):
        i,k=(v+g,v) if st[3]==1 else (v,v+g)
        assert 0<=i<=self.L and 0<=k<=self.L
        assert self.raw(st,i,k)==self.packet(nxt),(st,nxt,i,k)
        self.checked+=1
        return nxt,i,k
    def windows(self,g):
        assert 0<=g<=self.L
        return [(self.S[v+g]-self.S[v],self.A[v+g]-self.A[v],v) for v in range(self.L-g+1)]
    def all_edges(self,st):
        f,a,t,sg=st
        for out in ('T','Q'):
            g=(self.r-t+(out=='Q')) if f=='Q' else t-(out=='Q')
            if not 0<=g<=self.L:continue
            for w,b,v in self.windows(g):
                u=t-(1 if out=='T' else 2)-a+(2-w if f=='Q' else w)
                if 0<=u<=self.r:
                    sign=-sg if out==f else sg
                    yield (out,2-b if f=='Q' else b,u,sign),v,g
    def signed_bfs(self,root):
        seen={root}; q=deque([(root,())]); rr=rank(root)
        while q:
            st,p=q.popleft()
            for nxt,v,g in self.all_edges(st):
                edge=self.cut(st,nxt,v,g)
                if rank(nxt)<rr:return p+(edge,),len(seen)
                if nxt not in seen:seen.add(nxt);q.append((nxt,p+(edge,)))
        return None,len(seen)
    def macro(self,root):
        f,a,t,sg=root; assert f=='T' and 12<=t<=self.L
        w,b,v=min(self.windows(t))
        if w<=a:
            return (self.cut(root,('T',b,t-1-a+w,-sg),v,t),),'drain'
        j=t-1
        m,b,v=min(self.windows(j),key=lambda x:(x[0],-x[1],x[2]))
        # All j-windows extend by one rank; each rank weight <=11.
        assert m>=a-10
        q=t-2-a+m
        assert q>=0
        if m<=a+1:
            return (self.cut(root,('Q',b,q,sg),v,j),),'return'
        d=m-a-2; K=self.L-j-d
        if self.L>=2*j:
            assert self.L-2*j>=2*m-2
            assert K>=j
        if K<=0 or K*m<=(d+1-b)*j:
            return None,'residual'
        assert q==t+d and t<=q<=self.L
        # Rotation conclusion: some width-(q-1) omission e<=b-d.
        w,c,p=max(self.windows(K),key=lambda x:(x[0],-x[1],-x[2]))
        e=2-w
        assert e<=b-d,(self.w,self.a,root,m,b,d,K,e)
        mid=('Q',b,q,sg); end=('T',2-c,q-1-b+e,sg)
        assert 0<=end[2]<t
        return (self.cut(root,mid,v,j),self.cut(mid,end,p,K)),'rotation'
    def boundary(self,root):
        f,a,t,sg=root; assert t in (self.L,self.r)
        if f=='Q':
            assert t==self.r
            w,b,v=max(self.windows(1));assert w>=1
            return (self.cut(root,('Q',2-b,t-a-w,-sg),v,1),)
        if t==self.r:
            mid=('Q',2,t-a,sg); p=(self.cut(root,mid,0,self.L),)
            if a>0:return p
            return p+(self.cut(mid,('T',2,self.L,sg),0,0),)
        mid=('T',2,t+1-a,-sg);p=(self.cut(root,mid,0,self.L),)
        if a>0:return p
        return p+self.boundary(mid)

def fixture(rng,L,mode,t):
    d=rng.randrange(10);w=[0]*L;a=[0]*L
    if mode=='cluster':
        j=t-1;inside=list(range(L-j,j));outside=[i for i in range(L) if i not in inside]
        if not inside or len(outside)<d:return None
        for i in rng.sample(outside,d):w[i]=-1
        for _ in range(d+2):w[rng.choice(inside)]+=1
    else:
        for i in rng.sample(range(L),d):w[i]=-1
        for _ in range(d+2):w[rng.choice([i for i in range(L) if w[i]>=0])]+=1
    for _ in range(2):a[rng.randrange(L)]+=1
    return w,a

def run():
    rng=random.Random(674);hist=Counter();short=Counter();edges=0;roots=0;fixtures=0;boundary=0;max_short=0
    for mode,n in [('general',2000),('medium',2000),('cluster',5000)]:
        for _ in range(n):
            L=rng.randrange(22 if mode=='medium' else 12,101)
            if mode=='medium':t=rng.randrange(12,L//2+2)
            elif mode=='cluster':t=rng.randrange(max(12,L//2+2),L+1)
            else:t=rng.randrange(12,L+1)
            data=fixture(rng,L,mode,t)
            if data is None:continue
            C=Chart(*data);fixtures+=1
            for a in range(3):
                for sg in (-1,1):
                    root=('T',a,t,sg);path,kind=C.macro(root);roots+=1
                    hist[(mode,kind)]+=1
                    if path is None:
                        assert L<2*(t-1)
                        path,seen=C.signed_bfs(root)
                        assert path is not None,(data,root,seen)
                        short[len(path)]+=1;max_short=max(max_short,len(path))
                    assert rank(path[-1][0])<rank(root)
                    for br in [('T',a,L,sg),('T',a,L+1,sg),('Q',a,L+1,sg)]:
                        bp=C.boundary(br);assert rank(bp[-1][0])<rank(br);boundary+=1
            edges+=C.checked
    # Forced medium rotation: two +4 spikes exactly 20 ranks apart;
    # three separated deficit pairs. Every length-20 gap has net >=2.
    forced=[]
    for ma,mb in [(0,47),(12,32),(23,24),(0,0)]:
        w=[0]*48;w[12]=w[32]=4
        for i in (0,1,23,24,46,47):w[i]=-1
        a=[0]*48;a[ma]+=1;a[mb]+=1;C=Chart(w,a)
        assert min(x[0] for x in C.windows(20))==2
        for sg in (-1,1):
            root=('T',0,21,sg);p,kind=C.macro(root)
            assert kind=='rotation' and len(p)==2 and rank(p[-1][0])<rank(root)
            forced.append(p)
    # Depth-three witness: use full ordered pairs as independent enumeration.
    w=[-1,-1,-1,-1,0,1,1,1,0,0,1,0,1,0,0,0,0,1,1,1,0,0,0,0,0,1,1,0,-1,-1,-1,-1]
    a=[0]*32;a[15]=a[22]=1;C=Chart(w,a)
    root=('T',0,29,1);rr=rank(root);layer={root};seen={root};depth=[]
    for step in range(1,4):
        nxt=set();exits=set();n=0
        for st in sorted(layer):
            E={(C.decode(C.raw(st,i,k)),i,k) for i in range(C.L+1) for k in range(C.L+1)}
            E={x for x in E if x[0] is not None}
            F={(x,i,k) for x,v,g in C.all_edges(st) for _,i,k in (C.cut(st,x,v,g),)}
            assert E==F
            n+=len(E)
            for x,_,_ in E:
                if rank(x)<rr:exits.add(x)
                if x not in seen:nxt.add(x)
        depth.append(dict(depth=step,edges=n,new=len(nxt),exits=len(exits)))
        layer=nxt;seen.update(nxt)
    assert depth[0]['exits']==depth[1]['exits']==0 and depth[2]['exits']>0
    path,_=C.signed_bfs(root)
    assert len(path)==3
    # A particular path from the targeted search; orientation tracked explicitly.
    path0=[C.cut(root,('T',2,33,-1),0,29)]
    path0.append(C.cut(path0[-1][0],('Q',2,31,-1),0,32))
    path0.append(C.cut(path0[-1][0],('T',2,29,-1),11,2))
    assert rank(path0[-1][0])<rr
    print(json.dumps(dict(fixtures=fixtures,roots=roots,boundary=boundary,checked_edges=edges,
      selection={f'{m}:{k}':v for (m,k),v in sorted(hist.items())},short_residual_depths=dict(sorted(short.items())),max_residual_depth=max_short,forced_medium_rotations=forced,depth3_witness=dict(weights=w,marks=a,root=root,rank=rr,levels=depth,path=path0)),indent=2))
if __name__=='__main__':run()
