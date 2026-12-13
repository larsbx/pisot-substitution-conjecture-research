#!/usr/bin/env python3
"""Independent finite exact controls, not a production algorithm or proof."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from prepare_source import slice_between

def tags(w, lengths):
    x = Q(0)
    out = []
    for a in w:
        out.append((a, x))
        x += lengths[a]
    return out

def lcs(u, v):
    row = [0] * (len(v) + 1)
    for a in u:
        new = [0]
        for j, b in enumerate(v):
            new.append(row[j] + 1 if a == b else max(row[j+1], new[-1]))
        row = new
    return row[-1]

def edit(u, v):
    return Q(len(u) + len(v), 2) - lcs(u, v)

def independent_count(u, v):
    return sum(tag not in v for tag in u)

def subst(s, w):
    return tuple(b for a in w for b in s[a])

def check():
    lengths = [(Q(1), Q(2), Q(3)), (Q(2,3), Q(5,7), Q(11,13)),
               (Q(1), Q(1), Q(1)), (Q(1), Q(2), Q(1))]
    balanced = 0
    for n in range(6):
        groups = {}
        for w in product(range(3), repeat=n):
            key = tuple(w.count(i) for i in range(3))
            groups.setdefault(key, []).append(w)
        for h in lengths:
            for g in groups.values():
                for u in g:
                    x = tags(u, h)
                    for v in g:
                        y = tags(v, h)
                        assert len(set(x)) == len(x) and len(set(y)) == len(y)
                        assert edit(x, y) == independent_count(x, y)
                        assert edit(x, y) == independent_count(y, x)
                        balanced += 1
    swaps = 0
    for s in [((0,1), (0,2), (0,)), ((0,1,1),(2,),(0,2)),
              ((2,1,0),(0,1,2,0),(0,))]:
        row = [[s[i].count(j) for j in range(3)] for i in range(3)]
        col = [[s[j].count(i) for j in range(3)] for i in range(3)]
        assert row == [list(c) for c in zip(*col)] and row != col
        for a,b in product(range(3), repeat=2):
            for h in lengths:
                u,v = (a,b),(b,a)
                for k in range(4):
                    assert Counter(u) == Counter(v)
                    assert edit(tags(u,h),tags(v,h)) == independent_count(tags(u,h),tags(v,h))
                    swaps += 1
                    u,v = subst(s,u), subst(s,v)
    # Unequal sizes: edit is a half integer and must not be equated to a
    # directed nonmatch count. Equal labels without aligned starts don't match.
    assert edit(tags((0,), lengths[0]), tags((0,0), lengths[0])) == Q(1,2)
    assert edit(tags((0,0,1), lengths[0]), tags((1,0,0), lengths[0])) > 0
    # Nonpositive roof breaks strict ordering and set-count equivalence.
    x,y = tags((0,0), (Q(0),Q(1),Q(2))), tags((0,1), (Q(0),Q(1),Q(2)))
    assert edit(x,y) == 1 and independent_count(x,y) == 0
    for data in (b"start start stop", b"stop start", b"start no-end"):
        try:
            slice_between(data,b"start",b"stop")
        except ValueError:
            pass
        else:
            raise AssertionError("accepted corrupted source boundary")
    print(f"{balanced} exact balanced tag/LCS comparisons")
    print(f"{swaps} literal inflated swap comparisons; 3 asymmetric incidence transpose controls")
    print("PASS: half-integer, label-only, nonpositive roof, corrupt source boundaries")

if __name__ == "__main__":
    check()
