"""Exact bounded independent calibration; not a canonical executable kernel."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter

A=range(3)

def pairs(w): return list(zip(w,w[1:]))
def place(w,L):
    x=Q(0); out=[]
    for a in w:
        out.append((a,x,x+L[a]));x+=L[a]
    return out

def legal(s):
    e=set(p for w in s for p in pairs(w))
    while True:
        f=e|{(s[b][-1],s[a][0]) for b,a in e}
        if f==e:return sorted(e)
        e=f

def clip(t):return min(Q(1),max(Q(0),t))
def ramp(lo,hi,x):
    assert hi>lo
    return clip((x-lo)/(hi-lo))

def collar(w,L,r,x):
    return tuple((a,b-x) for a,b,c in place(w,L) if b<x+r and c>x-r)

def graph_point(w,L,r,x):
    # Separate coordinate classifier, using the tile containing x.
    ps=place(w,L)
    i=next(i for i,(_,b,c) in enumerate(ps) if b<=x<c)
    a,b,c=ps[i]
    if x-b>=r and c-x>=r:return ('t',a,x-b)
    if x-b<r:
        assert i>0
        return ('f',ps[i-1][0],a,x-b)
    assert i+1<len(ps)
    return ('f',a,ps[i+1][0],x-c)

def patch_from_point(g,L):
    if g[0]=='t': _,a,x=g;return ((a,-x),)
    _,b,a,u=g;return ((b,-u-L[b]),(a,-u))

def active(w,L,r,d):
    ps=place(w,L);out=[]
    for i,(a,b,c) in enumerate(ps):
        out.append((('t',a),b+d,c-d))
        if i+1<len(ps):out.append((('f',a,ps[i+1][0]),c-r,c+r))
    return out

def interval_integral(segs,x,y):
    # Independent geometric interval-overlap computation, with signed direction.
    if y<x:return {e:-v for e,v in interval_integral(segs,y,x).items()}
    ans=Counter()
    for e,lo,hi in segs:
        ans[e]+=max(Q(0),min(hi,y)-max(lo,x))/(hi-lo)
    return +ans

def ramp_integral(segs,x,y):
    c=Counter()
    for e,lo,hi in segs:c[e]+=ramp(lo,hi,y)-ramp(lo,hi,x)
    return {e:v for e,v in c.items() if v}

def readout_from_collar(w,L,r,d,x):
    # Read h(F(point)) from the actual open collar, then integrate the already
    # traversed literal cells. This evaluator does not use active intervals.
    ps=place(w,L)
    matches=[i for i,(a,b,c) in enumerate(ps) if b<x+r and c>x-r]
    assert len(matches) in (1,2)
    i=matches[0];a,b,c=ps[i]
    count=Counter(('t',w[j]) for j in range(i))
    count.update(('f',w[j],w[j+1]) for j in range(i))
    if len(matches)==1:
        q=clip((x-b-d)/(L[a]-2*d))
        count[('t',a)]+=q
    else:
        assert matches[1]==i+1
        count[('t',a)]+=1
        count[('f',a,w[i+1])]+=(x-c+r)/(2*r)
    return +count

def direct_compare(w,L,r,d,lo,hi):
    segs=active(w,L,r,d)
    pts=sorted({lo,hi}|{v for _,a,b in segs for v in (a,b) if lo<=v<=hi}|
               {v for _,a,b in place(w,L) for v in (a-r,a,a+r,b-r,b,b+r) if lo<=v<=hi})
    pts=sorted(set(pts)|{(a+b)/2 for a,b in zip(pts,pts[1:])})
    baseline=readout_from_collar(w,L,r,d,lo)
    for x in pts:
        got=readout_from_collar(w,L,r,d,x)
        got.subtract(baseline)
        assert {e:v for e,v in got.items() if v}==ramp_integral(segs,lo,x)
    return len(pts)

def main():
    counts=Counter()
    # All ternary length-2 constant length substitutions; all weighted images
    # through length 3 with beta=2 and L=(1,1,2). Not restricted to PIP.
    families=[]
    for s in product(tuple(product(A,repeat=2)),repeat=3):families.append((s,(Q(1),)*3,Q(2)))
    L=(Q(1),Q(1),Q(2)); words=[w for k in range(1,4) for w in product(A,repeat=k)]
    choices=[[w for w in words if sum(L[b] for b in w)==2*L[a]] for a in A]
    for s in product(*choices):families.append((s,L,Q(2)))
    for s,L,beta in families:
        counts['substitutions']+=1
        r=min(L)/(4*beta);d=beta*r
        assert 0<r<d and all(2*d<l for l in L)
        E=legal(s)
        for a,w in enumerate(s):
            assert sum(L[b] for b in w)==beta*L[a]
            end=beta*L[a]-d
            segs=active(w,L,r,d)
            expected=Counter(('t',b) for b in w)+Counter(('f',b,c) for b,c in pairs(w))
            got=interval_integral(segs,d,end)
            assert got==expected==ramp_integral(segs,d,end)
            counts['tile_path_identities']+=1
            counts['actual_tile_chart_readouts']+=direct_compare(w,L,r,d,d,end)
            counts['internal_flap_occurrences']+=len(w)-1
            if len(w)==1:counts['one_letter_images']+=1
            if len(set(w))<len(w):counts['repeated_letter_images']+=1
            # partition at every actual cut of the active path, including pauses
            xs=sorted({d,end}|{x for _,lo,hi in segs for x in (lo,hi) if d<=x<=end})
            accum=Counter()
            for x,y in zip(xs,xs[1:]):
                v=interval_integral(segs,x,y);assert v==ramp_integral(segs,x,y)
                accum.update(v);counts['subinterval_checks']+=1
            assert accum==expected
        for b,a in E:
            w=(s[b][-1],s[a][0]); cut=L[w[0]]
            segs=active(w,L,r,d); x,y=cut-d,cut+d
            expected={('f',*w):Q(1)}
            assert interval_integral(segs,x,y)==expected==ramp_integral(segs,x,y)
            counts['flap_path_identities']+=1
            counts['actual_flap_chart_readouts']+=direct_compare(w,L,r,d,x,y)
            f=lambda e:(s[e[0]][-1],s[e[1]][0])
            image=(b,a)
            for _ in range(6):image=f(image)
            if image!=(b,a):counts['transient_input_flap_paths']+=1
            # classify exact collar on a local four-tile patch for every legal seam,
            # including at +/-r and at the cut. The outer context is synthetic.
            ctx=(0,b,a,0); cut=L[0]+L[b]
            for k in range(-4,5):
                x=cut+r*Q(k,4); g=graph_point(ctx,L,r,x)
                assert collar(ctx,L,r,x)==patch_from_point(g,L)
                if abs(k)==4: assert g[0]=='t';counts['boundary_singletons']+=1
                else: assert g[0]=='f'
                counts['collar_classifications']+=1
            if b==a:counts['same_label_flaps']+=1
    for k,v in counts.items(): print(k,v)
    # Negative controls: boundary-touch-only tiles are wrongly admitted with <=;
    # equal labels at different starts are distinct; enlarged language can be illegal.
    L=(Q(1),)*3;r=Q(1,8);w=(0,0,0);x=Q(1)+r
    assert len(collar(w,L,r,x))==1
    closed=tuple((a,b-x) for a,b,c in place(w,L) if b<=x+r and c>=x-r)
    assert len(closed)==2
    assert len(collar(w,L,r,Q(1)))==2
    assert (1,1) not in legal(((0,1),(0,),(0,)))
    # Wrong delta smaller than r permits leakage from neighboring tile cores.
    segs=active((0,1),L,Q(1,4),Q(1,8)); cut=Q(1)
    assert interval_integral(segs,cut-Q(1,8),cut+Q(1,8))!={('f',0,1):Q(1)}
    print('negative_controls PASS boundary-touch repeated-label enlarged-language wrong-delta')
if __name__=='__main__':main()
