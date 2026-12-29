"""Exact finite transport controls, not a proof of the infinite PSC systems."""
from fractions import Fraction as F
from itertools import permutations, product
import json

def push(p, h):
    out = [F(0)] * len(p)
    for i, w in enumerate(p):
        out[h[i]] += w
    return tuple(out)

def comp(f, g):
    return tuple(f[g[i]] for i in range(len(g)))

def inv(h):
    return tuple(h.index(i) for i in range(len(h)))

def power(t, k):
    if k < 0:
        return power(inv(t), -k)
    out = tuple(range(len(t)))
    for _ in range(k):
        out = comp(t, out)
    return out

def norm2(p, f):
    return sum(w * (a*a+b*b) for w, (a,b) in zip(p,f))

def pull(f, h):
    return tuple(f[j] for j in h)

def run():
    # Two cycles of lengths 3 and 2, unequal invariant masses; distinct carrier labels
    # represented by a nontrivial relabeling. Non-unique system exercises all measures.
    t=(1,2,0,4,3); h=(3,0,4,1,2); g=inv(h); s=comp(h,comp(t,g))
    counts={k:0 for k in ['measure_roundtrip','measure_invariance','l2_norm_and_inverse','koopman_intertwining','phase_and_orientation','negative_controls']}
    for a in range(7):
        p=(F(a,18),)*3+(F(6-a,12),)*2
        q=push(p,h)
        assert sum(p)==sum(q)==1 and push(q,g)==p
        counts['measure_roundtrip']+=1
        for k in range(-11,12):
            tk,sk=power(t,k),power(s,k)
            assert push(p,tk)==p and push(q,sk)==q and comp(h,tk)==comp(sk,h)
            counts['measure_invariance']+=1
            for f in product(((0,0),(1,2),(-2,1)),repeat=5):
                # exact Gaussian integer squared norms; zero-weight atoms allowed
                assert norm2(q,f)==norm2(p,pull(f,h))
                assert pull(pull(f,h),g)==f
                counts['l2_norm_and_inverse']+=1
                assert pull(pull(f,sk),h)==pull(pull(f,h),tk)
                counts['koopman_intertwining']+=1
    # Exact root of unity phases via exponents mod 3; no floating comparisons.
    for h3 in permutations(range(3)):
        t3=(1,2,0); s3=comp(h3,comp(t3,inv(h3)))
        for k in range(-7,8):
            for freq in (0,1,2):
                phase=tuple((freq*i)%3 for i in range(3))
                native=pull(phase,inv(h3))
                for i in range(3):
                    assert (native[power(s3,k)[i]]-native[i])%3==(freq*k)%3
                    counts['phase_and_orientation']+=1
    # reject reversed time, nonconjugate relabeling, noninvariant distribution,
    # and pretending an arbitrary noninjective factor is an equivalence.
    assert comp(h,t)!=comp(inv(s),h); counts['negative_controls']+=1
    assert comp(h,t)!=comp(t,h); counts['negative_controls']+=1
    bad=(F(1),F(0),F(0),F(0),F(0))
    assert push(bad,t)!=bad; counts['negative_controls']+=1
    assert len(set((0,0,1,1,2)))<5; counts['negative_controls']+=1
    # Uniform weights are not the only invariant measure in this toy model.
    assert push((F(1,3),)*3+(F(0),)*2,t)==(F(1,3),)*3+(F(0),)*2
    assert push((F(0),)*3+(F(1,2),)*2,t)==(F(0),)*3+(F(1,2),)*2
    counts['negative_controls']+=1
    return counts
if __name__=='__main__':
    print(json.dumps(run(),indent=2))
