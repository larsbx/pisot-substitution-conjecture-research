#!/usr/bin/env python3
"""Independent exact controls for the raw degree-three determinant sector.

Bounded evidence only: exact integer/rational arithmetic on explicit fixtures,
written independently of the Lean development. It checks

1. dim_Q (Lie_3 ∩ ker(M^{⊗3} - det M)) = 2 for the unit PIP fixtures
   (01,12,021) [det +1, S3], (1,02,022) [det -1, cyclic] and the census
   substitution (011,2,120) [det +1];
2. literal L0 at degree three on actual ordered red children:
   Σ_children K3(child) = M^{⊗3} K3(parent) for every ∼2 test pair whose
   children are all ∼2 (the `Lower 3` premise of `concat_defect`);
3. the census state (011212001, 120011120) is *not* det-harmonic, so the
   Lean conclusion `harmonic` is a genuine constraint and not automatic;
4. a Parikh-balanced pair that is not ∼2 breaks the degree-three L0 identity
   (lower-degree omission control).
"""
from fractions import Fraction
from itertools import product

LETTERS = range(3)


def scattered(w, x):
    """Number of increasing position embeddings of x in w."""
    dp = [1] + [0] * len(x)
    for a in w:
        for k in range(len(x), 0, -1):
            if x[k - 1] == a:
                dp[k] += dp[k - 1]
    return dp[len(x)]


def k3(u, v):
    return {t: scattered(u, t) - scattered(v, t) for t in product(LETTERS, repeat=3)}


def equiv2(u, v):
    return all(scattered(u, t) == scattered(v, t)
               for n in (1, 2) for t in product(LETTERS, repeat=n))


def subst(s, w):
    return [b for a in w for b in s[a]]


def incidence(s):
    return [[s[b].count(a) for b in LETTERS] for a in LETTERS]


def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


def cube(m, f):
    return {(a, b, c): sum(m[a][x] * m[b][y] * m[c][z] * f[(x, y, z)]
                           for x in LETTERS for y in LETTERS for z in LETTERS)
            for (a, b, c) in product(LETTERS, repeat=3)}


def red(u, v):
    """Ordered decomposition into irreducible Parikh-balanced blocks."""
    assert len(u) == len(v)
    out, start, cu, cv = [], 0, [0] * 3, [0] * 3
    for i in range(len(u)):
        cu[u[i]] += 1
        cv[v[i]] += 1
        if cu == cv:
            out.append((u[start:i + 1], v[start:i + 1]))
            start = i + 1
    assert start == len(u)
    return out


def rank(rows):
    rows = [[Fraction(x) for x in r] for r in rows]
    r, ncol = 0, len(rows[0]) if rows else 0
    for c in range(ncol):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c] / rows[r][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


IDX = list(product(LETTERS, repeat=3))


def shuffle_rows():
    """Linear forms whose common kernel is Lie_3: f annihilates every
    shuffle a ш bc (and ab ш c, which follows) in the degree-three dual."""
    rows = []
    for a, b, c in IDX:
        # a ш bc = abc + bac + bca
        row = [0] * 27
        for t in ((a, b, c), (b, a, c), (b, c, a)):
            row[IDX.index(t)] += 1
        rows.append(row)
    return rows


def det_sector_dim(s):
    m, d = incidence(s), det3(incidence(s))
    rows = shuffle_rows()
    for t in IDX:
        e = {u: int(u == t) for u in IDX}
        col = cube(m, e)
        # row of (Φ3 - d) acting: we need kernel, so build matrix rows per output coord
    # (Φ3 - d) as a 27x27 matrix, output coordinate rows
    mat = [[0] * 27 for _ in range(27)]
    for j, t in enumerate(IDX):
        e = {u: int(u == t) for u in IDX}
        col = cube(m, e)
        for i, o in enumerate(IDX):
            mat[i][j] = col[o] - (d if i == j else 0)
    return 27 - rank(rows + mat), d


def main():
    fixtures = {"(01,12,021)": [[0, 1], [1, 2], [0, 2, 1]],
                "(1,02,022)": [[1], [0, 2], [0, 2, 2]],
                "(011,2,120)": [[0, 1, 1], [2], [1, 2, 0]]}
    for name, s in fixtures.items():
        dim, d = det_sector_dim(s)
        assert dim == 2, (name, dim)
        print(f"DET_SECTOR {name} det={d} dim(Lie3∩ker(Φ3-det))={dim}")
    s = fixtures["(011,2,120)"]
    m, d = incidence(s), det3(incidence(s))
    census = ([0, 1, 1, 2, 1, 2, 0, 0, 1], [1, 2, 0, 0, 1, 1, 1, 2, 0])
    assert equiv2(*census)
    kids = red(subst(s, census[0]), subst(s, census[1]))
    assert all(equiv2(a, b) for a, b in kids)
    lhs = {t: sum(k3(a, b)[t] for a, b in kids) for t in IDX}
    assert lhs == cube(m, k3(*census)), "literal L0 at degree three"
    assert lhs != {t: d * x for t, x in k3(*census).items()}, "census must not be harmonic"
    print(f"L0_LITERAL census children={len(kids)} harmonic=False (expected)")
    checked = 0
    for name, s in fixtures.items():
        m = incidence(s)
        for n in range(2, 8):
            for u in product(LETTERS, repeat=n):
                for v in product(LETTERS, repeat=n):
                    if u < v and equiv2(u, v):
                        kids = red(subst(s, u), subst(s, v))
                        if not all(equiv2(a, b) for a, b in kids):
                            continue  # concat_defect requires Lower 3 on every child
                        lhs = {t: sum(k3(a, b)[t] for a, b in kids) for t in IDX}
                        assert lhs == cube(m, k3(u, v)), (name, u, v)
                        checked += 1
    print(f"L0_LITERAL_PAIRS {checked}")
    s = fixtures["(01,12,021)"]
    u, v = [0, 1], [1, 0]  # Parikh balanced, K2 != 0
    assert not equiv2(u, v)
    lhs = k3(subst(s, u), subst(s, v))
    assert lhs != cube(incidence(s), k3(u, v)), "lower-degree omission must break degree-three L0"
    print("LOWER_DEGREE_OMISSION refused")
    u, v = [0, 1, 1, 0], [1, 0, 0, 1]  # ∼2, but some red child is not ∼2
    assert equiv2(u, v)
    kids = red(subst(s, u), subst(s, v))
    assert not all(equiv2(a, b) for a, b in kids)
    lhs = {t: sum(k3(a, b)[t] for a, b in kids) for t in IDX}
    assert lhs != cube(incidence(s), k3(u, v)), "children below degree three must break literal L0"
    print("NON_EQUIV2_CHILDREN refused")
    print("INDEPENDENT_CONTROLS_OK")


if __name__ == "__main__":
    main()
