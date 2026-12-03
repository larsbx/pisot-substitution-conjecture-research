#!/usr/bin/env python3
"""Independent reconstruction of PSC #671; Python 3 standard library only.
Exhaustive within signed C,C Q1/T1 charts (not arbitrary overlaps).
All indices in the sparse fixture are one-based ranks; cut marks are zero-based.
"""
from itertools import accumulate
import json

S=12; L=202; r=L+1
surplus=(8,9,10,11,57,117,177,199,200,201,202)
deficit=(12,27,42,72,87,102,132,147,162)
marks=(57,117)
R=tuple((int(i in marks),1+int(i in surplus)-int(i in deficit)) for i in range(1,L+1))

def prefixes(R):
    return tuple(zip(accumulate((0,*(a for a,b in R))),accumulate((1,*(b for a,b in R))),range(len(R)+1)))

def literal_prefixes(R):
    W='B'+''.join('C'+'A'*a+'B'*b for a,b in R)+'C'
    return tuple(tuple(W[:i].count(c) for c in 'ABC') for i,c in enumerate(W) if c=='C')

def packet(st):
    f,a,t,sign=st
    v=(2+a,r+1+t,-1) if f=='T' else (-2-a,-r-1-t,2)
    return tuple(sign*x for x in v)

def decode(u):
    for sign in (1,-1):
        x,y,z=(sign*v for v in u)
        if z==-1: f,a,t='T',x-2,y-r-1
        elif z==2: f,a,t='Q',-x-2,-y-r-1
        else: continue
        if 0<=a<=2 and 0<=t<=r: return (f,a,t,sign)
    return None

def rank(st):
    f,a,t,_=st; return 10*t+5*(f=='Q')+4-a

def cut(u,i,k,P):
    x,y,z=u; m=(2*z,x+(r+2)*z,y+r*z)
    return tuple(v+b-a for v,a,b in zip(m,P[i],P[k]))

def edges(st,P):
    u=packet(st)
    for i in range(L+1):
        for k in range(L+1):
            v=cut(u,i,k,P); d=decode(v)
            if d is not None: yield d,i,k

def gap_edges(st,P):
    f,a,t,sign=st
    for target in ('T','Q'):
        if f=='Q':
            g=r-t+(target=='Q')
        else:
            g=t-(target=='Q')
        if not 0<=g<=L: continue
        for v in range(L-g+1):
            w=P[v+g][1]-P[v][1]-g
            p=P[v+g][0]-P[v][0]
            if f=='Q':
                e=2-w; b=2-p
                h=t-1-a+e if target=='T' else t-2-a+e
                outsign=sign if target=='T' else -sign
            else:
                b=p; h=t-1-a+w if target=='T' else t-2-a+w
                outsign=-sign if target=='T' else sign
            if 0<=b<=2 and 0<=h<=r:
                i,k=(v+g,v) if sign==1 else (v,v+g)
                yield (target,b,h,outsign),i,k

def bfs(R,maxdepth=3):
    P=literal_prefixes(R)
    assert P==prefixes(R)
    start=('Q',0,S,1); reached={start}; layer={start:()}; counts=[]; first={}
    for depth in range(1,maxdepth+1):
        next_layer={}; exits={}; n=0
        for st,path in sorted(layer.items()):
            ee=list(edges(st,P)); n+=len(ee)
            assert st[2]>0
            assert set(ee)==set(gap_edges(st,P)),st
            for nxt,i,k in ee:
                record=path+((nxt,i,k),)
                if rank(nxt)<rank(start): exits.setdefault(nxt,record)
                if nxt not in reached: next_layer.setdefault(nxt,record)
        counts.append(dict(depth=depth,expanded=len(layer),literal_edges=n,new_states=len(next_layer),exit_states=len(exits)))
        if exits and not first: first=exits
        reached.update(next_layer);layer=next_layer
    return counts,first

def explicit_path(R):
    P=prefixes(R); st=('Q',0,S,1); out=[]
    for i,k,expected in [(191,0,('T',0,15,1)),(25,10,('T',0,14,-1)),(11,24,('Q',0,11,-1))]:
        raw=cut(packet(st),i,k,P); nxt=decode(raw)
        assert nxt==expected
        out.append(dict(top=i,bottom=k,packet=raw,state=nxt,rank=rank(nxt)))
        st=nxt
    assert rank(st)<rank(('Q',0,S,1))
    return out

def main():
    assert len(R)==L and sum(a for a,b in R)==2 and sum(b-1 for a,b in R)==2
    assert sum(b==0 for a,b in R)==9 and min(b for a,b in R)>=0
    P=prefixes(R); net=[b-1-i for i,(_,b,_) in enumerate(P)]
    om=[net[p]+2-net[L-(S-1)+p] for p in range(S)]
    assert om==[4]*S
    assert min(net[v+14]-net[v] for v in range(L-14+1))==-1
    counts,exits=bfs(R)
    assert [(x['literal_edges'],x['new_states'],x['exit_states']) for x in counts]==[(23,3,0),(429,14,0),(3174,39,5)]
    assert any(x[:3]==('Q',0,11) for x in exits)
    path=explicit_path(R)
    moved=tuple((int(i==11)+int(i==117),b) for i,(_,b) in enumerate(R,1))
    moved_counts,_=bfs(moved,2)
    assert moved_counts[1]['exit_states']==3
    # Strictness follows from the companion chart bound in merged #671.
    print(json.dumps(dict(omissions=om,min_gap14=-1,counts=counts,reported_path=path,
                          relocated_A_control=moved_counts),indent=2))

if __name__=='__main__': main()
