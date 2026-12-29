"""Independent exact enumeration; not a theorem producer."""
from collections import Counter
from itertools import product, permutations
import json

A = range(3)


def occurrence_counts(w, n):
    d = [Counter({(): 1})] + [Counter() for _ in range(n)]
    for a in w:
        for k in range(n, 0, -1):
            for p, v in d[k-1].items():
                d[k][p + (a,)] += v
    return d


def fall(z, pat):
    p = list(z)
    out = 1
    for a in pat:
        out *= p[a]
        p[a] -= 1
    return out


def moment(w, pat, last):
    p = [0]*3
    out = 0
    for a in w:
        if a == last:
            out += fall(p, pat)
        p[a] += 1
    return out


def red(u, v):
    assert Counter(u) == Counter(v)
    cuts = [0] + [i for i in range(1, len(u)+1) if Counter(u[:i]) == Counter(v[:i])]
    return [(u[i:j], v[i:j]) for i, j in zip(cuts, cuts[1:])]


def sub(s, w):
    return tuple(x for a in w for x in s[a])


def main():
    checked = {str(k+1): 0 for k in (2,3,4)}
    for n in range(6):
        for w in product(A, repeat=n):
            d = occurrence_counts(w,5)
            z = [w.count(i) for i in A]
            for k in (2,3,4):
                for pat in product(A, repeat=k):
                    ps = tuple(permutations(pat))
                    assert sum(d[k][q] for q in ps) == fall(z,pat)
                    for e in A:
                        assert moment(w,pat,e) == sum(d[k+1][q+(e,)] for q in ps)
                        checked[str(k+1)] += 1
    # Repeated labels need the falling correction, not ordinary powers.
    assert moment((0,1),(0,0),1) == 0
    assert 1**2 == 1
    assert moment((0,0,0,1),(0,0,0),1) == 6
    assert moment((0,0,0,0,1),(0,0,0,0),1) == 24
    # Thue–Morse calibrated projections and lower-degree agreement.
    u, v = (0,), (1,)
    literal = {}
    for k in (2,3,4,5):
        u,v = u+v,v+u
        if k == 2:
            continue
        a,b=occurrence_counts(u,k),occurrence_counts(v,k)
        assert all(a[i]==b[i] for i in range(1,k))
        proj=moment(u,(0,)*(k-1),1)-moment(v,(0,)*(k-1),1)
        assert proj=={3:-2,4:12,5:-192}[k]
        literal[str(k)]=proj
    # An abstract alternating prefix tensor is not injected by symmetrization.
    def A3(a,b,e):
        return int((a,b,e)==(0,1,2))-int((a,b,e)==(1,0,2))
    assert A3(0,1,2)==1
    assert all(A3(a,b,c)+A3(b,a,c)==0 for a,b,c in product(A,repeat=3))
    # Literal strictness does not hold merely for an arbitrary single element
    # and does not contradict cyclicity without Pisot hypotheses. The 2-letter
    # Thue–Morse block system, embedded in three letters, is reducible with
    # eigenvalues 2, 0, 1 and is outside irreducible Pisot scope.
    s=((0,1),(1,0),(2,))
    C={((0,1),(1,0)),((1,0),(0,1))}
    for a,b in C:
        assert a!=b and Counter(a)==Counter(b) and len(red(a,b))==1
        assert all(child in C for child in red(sub(s,a),sub(s,b)))
    one={((0,1),(1,0))}
    assert any(child not in one for child in red(sub(s,(0,1)),sub(s,(1,0))))
    print(json.dumps({"moment_checks_by_degree":checked,"literal_projection":literal,
          "repeated_label_multiplicities":True,"abstract_projection_kernel":True,
          "nonPisot_strict_and_incomplete_carrier_controls":True},sort_keys=True))


if __name__ == "__main__":
    main()
