"""Independent exact finite calibration of the crosswalk, not a proof or producer."""
from collections import Counter
from itertools import product
import json

LETTERS = range(3)


def chain(word, start=(0, 0, 0)):
    p = list(start)
    result = Counter()
    for a in word:
        result[tuple(p), a] += 1
        p[a] += 1
    return result


def minus(a, b):
    out = a.copy()
    out.subtract(b)
    return {k: v for k, v in out.items() if v}


def degree2(word, a, b):
    return sum(i < j and x == a and y == b
               for i, x in enumerate(word) for j, y in enumerate(word))


def score(C, a, b):
    return sum(m * p[a] for (p, c), m in C.items() if c == b)


def bound(C):
    d = Counter()
    for (x, a), m in C.items():
        y = list(x)
        y[a] += 1
        d[tuple(y)] += m
        d[x] -= m
    return {k: v for k, v in d.items() if v}


def red(u, v):
    assert Counter(u) == Counter(v)
    cuts = [0] + [i for i in range(1, len(u)+1) if Counter(u[:i]) == Counter(v[:i])]
    return [(u[a:b], v[a:b]) for a, b in zip(cuts, cuts[1:])]


def subst(s, w):
    return tuple(b for a in w for b in s[a])


def main():
    words = [w for n in range(6) for w in product(LETTERS, repeat=n)]
    scores, pairs, reductions = 0, 0, 0
    s = ((1,), (0, 1, 2), (0, 0, 1))
    for u in words:
        for a, b in product(LETTERS, repeat=2):
            for z in ((0, 0, 0), (-2, 3, 1)):
                assert score(chain(u, z), a, b) == degree2(u, a, b) + z[a]*u.count(b)
                scores += 1
        for v in words:
            if len(u) != len(v):
                continue
            C = minus(chain(u), chain(v))
            assert (not bound(C)) == (Counter(u) == Counter(v))
            pairs += 1
            if Counter(u) != Counter(v):
                continue
            for a, b in product(LETTERS, repeat=2):
                assert score(C, a, b) == degree2(u, a, b)-degree2(v, a, b)
            U, V = subst(s, u), subst(s, v)
            total, p = Counter(), (0, 0, 0)
            for x, y in red(U, V):
                total.update(minus(chain(x, p), chain(y, p)))
                p = tuple(p[i] + x.count(i) for i in LETTERS)
            assert {k: m for k, m in total.items() if m} == minus(chain(U), chain(V))
            reductions += 1
    a, b = (0,1,1,0), (1,0,0,1)
    C = minus(chain(a), chain(b))
    assert C and not bound(C)
    assert all(score(C, i, j) == 0 for i,j in product(LETTERS, repeat=2))
    assert minus(chain(b), chain(a)) == {k: -v for k,v in C.items()}
    assert bound(minus(chain((0,)), chain((1,))))
    assert chain((0,0))[((0,0,0),0)] == chain((0,0))[((1,0,0),0)] == 1
    print(json.dumps({"word_positioned_moment_checks": scores, "boundary_pair_checks": pairs,
                      "ordered_child_chain_checks": reductions, "zero_moment_nonzero_chain": True,
                      "wrong_sign_and_unbalanced_controls": True}, sort_keys=True))


if __name__ == "__main__":
    main()
