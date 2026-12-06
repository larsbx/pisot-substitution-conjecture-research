"""Independent exact calibration of the archived alignment argument.
Not a canonical kernel or a proof of unbounded geometry.
Uses the pre-existing literal collar classifier; no floating point.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "collar-path"))
from check_collar_path import active, clip, graph_point, legal, pairs, place


def node(edge, k):
    if k == 1 or k == 2:
        return ("internal", edge, k)
    if edge[0] == "t":
        return ("start" if k == 0 else "end", edge[1])
    return ("end", edge[1]) if k == 0 else ("start", edge[2])


def stars(w, L, r, d, x):
    # Read the actual compressed point from the original open collar chart.
    g = graph_point(w, L, r, x)
    if g[0] == "t":
        _, a, z = g
        edge, p = ("t", a), clip((z-d)/(L[a]-2*d))
    else:
        _, b, a, z = g
        edge, p = ("f", b, a), (z+r)/(2*r)
    assert 0 <= p <= 1
    return {node(edge, k) for k in range(4) if abs(3*p-k) < 1}


def transitions(labels):
    return [(a, b) for a, b in zip(labels, labels[1:]) if a != b]


def signed_counts(steps):
    # Oriented basis for all target nerve edges. Opposite directions cancel.
    out = Counter()
    for a, b in steps:
        if a < b:
            out[a, b] += 1
        elif b < a:
            out[b, a] -= 1
    return {k: v for k, v in out.items() if v}


def literal_steps(edges):
    return [(node(e, k), node(e, k+1)) for e in edges for k in range(3)]


def samples(points, lo, hi, closed=False):
    cuts = sorted({lo, hi} | {p for p in points if lo < p < hi})
    out = {(a+b)/2 for a, b in zip(cuts, cuts[1:])}
    out.update(p for p in cuts if closed or lo < p < hi)
    return out


@lru_cache(maxsize=None)
def profile(w, L, r, d, lo, hi, expected_edges):
    segments = active(w, L, r, d)
    critical = sorted({lo, hi} | {
        a + (b-a)*Q(k,3)
        for _, a, b in segments for k in range(4)
        if lo <= a + (b-a)*Q(k,3) <= hi
    })
    # Read labels from geometric classifier at the actual breakpoints.
    aligned = [stars(w,L,r,d,x) for x in critical]
    assert all(len(s)==1 for s in aligned)
    aligned = [next(iter(s)) for s in aligned]
    expected = literal_steps(expected_edges)
    assert transitions(aligned) == expected
    for a,b,i,j in zip(critical,critical[1:],aligned,aligned[1:]):
        assert {i,j} <= stars(w,L,r,d,(a+b)/2)

    # Exact uniform source-star assignment. Probe all critical target-node
    # preimages in each star and the open intervals they delimit.
    mesh = 3
    while True:
        times = [lo+(hi-lo)*Q(k,mesh) for k in range(mesh+1)]
        choices=[]
        for k,x in enumerate(times):
            left=times[max(k-1,0)]; right=times[min(k+1,mesh)]
            probes=samples(critical,left,right)
            if k==0:probes.add(lo)
            if k==mesh:probes.add(hi)
            allowed=set.intersection(*(stars(w,L,r,d,y) for y in probes))
            choices.append(sorted(allowed))
        if all(choices):break
        mesh*=2
        assert mesh<=768, "bounded calibration mesh limit"
    assert choices[0]==[aligned[0]] and choices[-1]==[aligned[-1]]
    # Exercise two extremal assignments and alternating choices. Check
    # each overlap-prefix identity in every oriented nerve-edge basis.
    assignments = [[c[0] for c in choices], [c[-1] for c in choices],
                   [c[k%len(c)] for k,c in enumerate(choices)]]
    expected_count=signed_counts(expected)
    comparisons=0
    for a in assignments:
        assert signed_counts(transitions(a))==expected_count
        # Direct independent scan through the exact common partition.
        i=j=0
        while i<mesh and j<len(critical)-1:
            left=max(times[i],critical[j]);right=min(times[i+1],critical[j+1])
            if left<right:
                assert {a[i],a[i+1],aligned[j],aligned[j+1]} <= stars(w,L,r,d,(left+right)/2)
                left_sum=signed_counts(transitions(a[:i+1]))
                right_sum=signed_counts(transitions(aligned[:j+1]))
                difference=Counter(left_sum)
                difference.subtract(right_sum)
                assert {k:v for k,v in difference.items() if v} == signed_counts([(aligned[j],a[i])])
                comparisons+=1
            if times[i+1]<critical[j+1]:i+=1
            elif times[i+1]>critical[j+1]:j+=1
            else:i+=1;j+=1
        assert i==mesh and j==len(critical)-1
    return mesh, comparisons, len(expected)


def main():
    counts=Counter()
    A=range(3); L=(Q(1),Q(1),Q(2))
    words=[w for k in range(1,4) for w in product(A,repeat=k)]
    choices=[[w for w in words if sum(L[b] for b in w)==2*L[a]] for a in A]
    families=[(s,(Q(1),)*3) for s in product(tuple(product(A,repeat=2)),repeat=3)]
    families += [(s,L) for s in product(*choices)]
    for s,L in families:
        counts["substitutions"]+=1
        r=min(L)/8; d=2*r
        for w in s:
            expected=[]
            for i,a in enumerate(w):
                expected.append(("t",a))
                if i+1<len(w):expected.append(("f",a,w[i+1]))
            mesh,n,edges=profile(w,L,r,d,d,sum(L[a] for a in w)-d,tuple(expected))
            counts["tile_paths"]+=1; counts["oriented_target_subedges"]+=edges
            counts["overlapping_interval_prefix_checks"]+=n
            counts["uniform_assignment_checks"]+=3
            counts["max_uniform_segments"]=max(counts["max_uniform_segments"],mesh)
        for b,a in legal(s):
            w=(s[b][-1],s[a][0]);cut=L[w[0]]
            mesh,n,edges=profile(w,L,r,d,cut-d,cut+d,(("f",*w),))
            counts["flap_paths"]+=1;counts["oriented_target_subedges"]+=edges
            counts["overlapping_interval_prefix_checks"]+=n
            counts["uniform_assignment_checks"]+=3
            counts["max_uniform_segments"]=max(counts["max_uniform_segments"],mesh)
    counts["distinct_geometric_profiles"]=profile.cache_info().misses
    for k,v in counts.items():print(k,v)
    # Repeated occurrences, order (even when sums agree), opposite orientation,
    # and omitted interior flap are distinguished by the exact list contract.
    w=(0,1,0);e=(("t",0),("f",0,1),("t",1),("f",1,0),("t",0))
    expected=literal_steps(e)
    assert expected != literal_steps(tuple(reversed(e)))
    assert signed_counts(expected)==signed_counts(list(reversed(expected)))
    assert expected!=expected[3:] and signed_counts(expected)!=signed_counts(expected[3:])
    assert signed_counts(expected)!=signed_counts([(b,a) for a,b in expected])
    assert expected!=literal_steps(tuple(x for x in e if x!=("f",0,1)))
    L=(Q(1),)*3;r=Q(1,8);d=2*r;x=d+(L[0]-2*d)/3
    # At an exact target subdivision vertex the adjacent stars are absent.
    assert stars((0,1),L,r,d,x)=={node(("t",0),1)}
    print("negative_controls PASS repeated-occurrence reorder reverse omitted-flap strict-star-boundary")


if __name__=="__main__":
    main()
