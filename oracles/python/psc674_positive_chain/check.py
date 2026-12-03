"""Deterministic finite calibration, no universal inference from samples."""
from chart_reference import Chart,rank,fixture
from collections import Counter
import random,json
class NewChart(Chart):
    def positive(self,g):
        w,b,v=max(self.windows(g));assert w>=1,(self.w,g)
        return w,b,v
    def high_t(self,root):
        f,a,t,sg=root;assert f=='T' and 12<=t<=self.L
        w,b,v=min(self.windows(t))
        if w<=a:return (self.cut(root,('T',b,t-1-a+w,-sg),v,t),),'drain'
        j=t-1;m,b,v=min(self.windows(j));h=self.L-j
        assert m>=a-10
        q=t-2-a+m;mid=('Q',b,q,sg);assert 0<=q<=self.r
        path=[self.cut(root,mid,v,j)]
        if m<=a+1:return tuple(path),'return'
        d=m-a-2;assert 0<=d<=4 and t<=q<=self.r
        while mid[2]>=t:
            _,b,q,sg=mid;K=self.r-q
            if q==t and b==2:
                w,p,v=self.positive(K);out=('T',2-p,q+1-b-w,sg);assert 0<=out[2]<t
                path.append(self.cut(mid,out,v,K));mid=out;break
            w,p,v=self.positive(K+1);out=('Q',2-p,q-b-w,-sg);assert 0<=out[2]<q
            path.append(self.cut(mid,out,v,K+1));mid=out
        assert len(path)<=d+2<=6 and rank(mid)<rank(root)
        return tuple(path),'positive_Q_chain'
    def high_q(self,root):
        f,a,t,sg=root;assert f=='Q' and 12<=t<=self.L
        K=self.L-t+1;w,b,v=max(self.windows(K));e=2-w;u=t-1-a+e;mid=('T',2-b,u,sg)
        path=[self.cut(root,mid,v,K)]
        if u<=t:return tuple(path),'Q_direct'
        if e==2:
            assert a==0;w,b,v=min(self.windows(t));assert w<=0
            out=('Q',b,t-1-mid[1]+w,sg);path.append(self.cut(mid,out,v,t));return tuple(path),'Q_net2'
        assert e>=3
        while mid[2]>=12:
            _,b,u,sg=mid;w,p,v=min(self.windows(u));assert w<=-1
            out=('T',p,u-1-b+w,-sg);path.append(self.cut(mid,out,v,u));mid=out
        return tuple(path),'Q_drain'
    def macro_new(self,root):
        f,a,t,sg=root;assert t>=12
        if t==self.r:return self.boundary(root),'boundary'
        return self.high_t(root) if f=='T' else self.high_q(root)
    def reduce(self,root):
        cur=root;hist=Counter();n=0
        while cur[2]>=12:
            path,kind=self.macro_new(cur);nxt=path[-1][0]
            assert rank(nxt)<rank(cur),(self.w,self.a,cur,path)
            assert nxt[2]<=cur[2];hist[kind]+=1;n+=len(path);cur=nxt
        return cur,n,hist

def main():
    rng=random.Random(674);hist=Counter();chain=Counter();fixtures=roots=edges=forced=positive_widths=0
    for mode,n in [('general',2000),('medium',2000),('cluster',5000)]:
        for _ in range(n):
            L=rng.randrange(22 if mode=='medium' else 12,101)
            if mode=='medium':t=rng.randrange(12,L//2+2)
            elif mode=='cluster':t=rng.randrange(max(12,L//2+2),L+1)
            else:t=rng.randrange(12,L+1)
            data=fixture(rng,L,mode,t)
            if data is None:continue
            C=NewChart(*data);fixtures+=1
            if min(C.windows(t-1))[0]>0:
                for g in range(1,L-t+3):C.positive(g);positive_widths+=1
            for a in range(3):
                for sg in (-1,1):
                    root=('T',a,t,sg);p,k=C.high_t(root);hist[k]+=1;roots+=1
                    assert rank(p[-1][0])<rank(root)
                    if k=='positive_Q_chain':chain[len(p)]+=1;forced+=int(p[-1][0][0]=='T')
            edges+=C.checked
    rng=random.Random(675);full=full_edges=full_max=full_fixtures=0;full_hist=Counter()
    for mode in ('general','cluster'):
        for _ in range(150):
            L=rng.randrange(12,61);t=rng.randrange(max(12,L//2+2),L+1) if mode=='cluster' else rng.randrange(12,L+1)
            data=fixture(rng,L,mode,t)
            if data is None:continue
            C=NewChart(*data);full_fixtures+=1
            for t in range(12,L+2):
                for f in ('T','Q'):
                    for a in range(3):
                        for sg in (-1,1):
                            end,n,h=C.reduce((f,a,t,sg));assert end[2]<=11
                            full+=1;full_max=max(full_max,n);full_hist.update(h)
            full_edges+=C.checked
    w=[-1,-1,-1,-1,0,1,1,1,0,0,1,0,1,0,0,0,0,1,1,1,0,0,0,0,0,1,1,0,-1,-1,-1,-1]
    a=[0]*32;a[15]=a[22]=1;C=NewChart(w,a);paths=[]
    for sg in (-1,1):
        p,k=C.high_t(('T',0,29,sg));assert k=='positive_Q_chain';paths.append(p)
    # Underflow calibration: q=t=12, b=2, positive one-gap w=11.
    w=[-1]*4+[0,11,0]+[-1]*5;a=[0]*12;a[5]=2;C=NewChart(w,a);underflow=[]
    for sg in (-1,1):
        root=('T',1,12,sg);p,k=C.high_t(root)
        assert k=='positive_Q_chain' and p[0][0]==('Q',2,12,sg)
        assert p[-1][0]==('T',0,0,sg) and 12-2-11==-1
        underflow.append(p)
    print(json.dumps(dict(underflow_guard=underflow,fixtures=fixtures,high_T_roots=roots,macro_edges=edges,macro_kinds=hist,positive_widths=positive_widths,positive_chain_lengths=chain,chain_final_T=forced,full_fixtures=full_fixtures,full_roots=full,full_edges=full_edges,full_max_path=full_max,full_macro_kinds=full_hist,witness_paths=paths),indent=2))
if __name__=='__main__':main()
