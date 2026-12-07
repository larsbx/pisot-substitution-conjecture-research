#!/usr/bin/env python3
"""Exact bounded replay of the geometric half of literal padding (RectangleOriginDraft.lean).

Independent of the Lean source. For every substitution on {0,1,2} with images of length 1..3 whose
incidence has irreducible characteristic polynomial and |det| > 1, take N to be the least common
period of the first- and last-letter maps on their periodic letters. A seam rectangle is a choice of
last-periodic letters b0 != b1 and first-periodic letters a0 != a1 with every seam b_i a_j a factor of
some sigma^k(c). Its tilings are T_ij = L_{b_i} . R_{a_j}: the sigma^N-fixed left ray ending in b_i
followed, at the origin, by the sigma^N-fixed right ray starting with a_j. Rows share left rays and
columns share right rays.

For vertices k_i letters left and m_j letters right of the origin, the cell word is
u_ij = L_{b_i}[-k_i:] + R_{a_j}[:m_j]. The replay checks:
  * sigma^N(u_ij) = l_i + u_ij + r_j with the left pad depending only on the row and the right pad
    only on the column (cell, left_pads, right_pads);
  * every literal factorization u_ij = p_i + q_j cuts at the origin, |p_i| = k_i. A cut s_i != k_i
    has a nonzero Parikh offset of one sign, so a nonzero length: this is cut_at_origin's z = 0.
Negative controls: with equal rows (b0 = b1) the column tilings coincide and cuts left of the origin
occur; a letter strictly inside its own image gives a fixed tiling with the origin inside a tile, so
four copies of it meet every hypothesis except distinctness and have no vertex at the origin.
"""
from itertools import product
from math import lcm

from check_padded_rectangle import incidence, irreducible_nonunit, power, subst, words

LETTERS = (0, 1, 2)
LEFT = (1, 2, 3)    # k_i: vertices strictly left of the origin
RIGHT = (0, 1, 2)   # m_j: vertices at or right of the origin
SEAM_DEPTH = 6      # seams are length-2 factors of sigma^k(c), k <= SEAM_DEPTH


def period(f, a):
    """Cycle length of a under f, or None if a is not periodic."""
    x = a
    for n in range(1, 4):
        x = f[x]
        if x == a:
            return n
    return None


def seams(s):
    found = set()
    for c in LETTERS:
        w = (c,)
        for _ in range(SEAM_DEPTH):
            w = subst(s, w)
            found |= set(zip(w, w[1:]))
    return found


def ray(sN, a, n, right):
    """The first n letters of the sigma^N-fixed ray from a (right) or to a (left), outward."""
    cut = (lambda w: w[:n]) if right else (lambda w: w[max(len(w) - n, 0):])
    w = (a,)
    while len(w) < n:   # the outer n letters of sigma^N(w) depend only on those of w
        w = cut(subst(sN, cut(w)))
    return cut(w)


def cuts(u):
    """All (s0, s1) with u_i0[:s_i] = u_i1[:s_i] and u_0j[s0:] = u_1j[s1:]."""
    return [(s0, s1) for s0 in range(len(u[0][0]) + 1) for s1 in range(len(u[1][0]) + 1)
            if all(u[i][0][:s] == u[i][1][:s] for i, s in ((0, s0), (1, s1)))
            and all(u[0][j][s0:] == u[1][j][s1:] for j in (0, 1))]


def rays(sN, letters, depth, right):
    """Each letter's fixed ray, long enough to hold sigma^N of its outer `depth` letters."""
    out = {}
    for c in letters:
        n = len(subst(sN, ray(sN, c, depth, right)))
        out[c] = ray(sN, c, n, right)
    return out


def rectangle(sN, left, right, b, a, k, m):
    """Cell words, and the pads checked to be row- and column-determined."""
    K = [len(subst(sN, left[b[i]][len(left[b[i]]) - k[i]:])) for i in (0, 1)]
    M = [len(subst(sN, right[a[j]][:m[j]])) for j in (0, 1)]
    Lw = [left[b[i]][len(left[b[i]]) - K[i]:] for i in (0, 1)]
    Rw = [right[a[j]][:M[j]] for j in (0, 1)]
    u = tuple(tuple(Lw[i][K[i] - k[i]:] + Rw[j][:m[j]] for j in (0, 1)) for i in (0, 1))
    l = [Lw[i][:K[i] - k[i]] for i in (0, 1)]
    r = [Rw[j][m[j]:] for j in (0, 1)]
    for i, j in product((0, 1), repeat=2):
        assert subst(sN, u[i][j]) == l[i] + u[i][j] + r[j], (sN, b, a, k, m)
    return u


def main():
    counts = dict.fromkeys(["substitutions", "seam_rectangles", "padded_rectangles",
                            "factorizations", "neg_equal_rows", "neg_equal_rows_offcut",
                            "neg_interior_letter"], 0)
    example = None
    for s in product(words(3, lo=1), repeat=3):
        if not irreducible_nonunit(incidence(s)):
            continue
        counts["substitutions"] += 1
        if any(len(s[c]) == 3 and s[c][1] == c for c in LETTERS) and example is None:
            example = s
        counts["neg_interior_letter"] += any(c in s[c][1:-1] for c in LETTERS)
        first = {c: s[c][0] for c in LETTERS}
        last = {c: s[c][-1] for c in LETTERS}
        A = [c for c in LETTERS if period(first, c)]
        B = [c for c in LETTERS if period(last, c)]
        N = lcm(*(period(first, c) for c in A), *(period(last, c) for c in B))
        sN = power(s, N)
        legal = seams(s)
        left, right = rays(sN, B, max(LEFT), False), rays(sN, A, max(RIGHT), True)
        for b in product(B, repeat=2):
            for a in product(A, repeat=2):
                if a[0] == a[1] or not all((bi, aj) in legal for bi in b for aj in a):
                    continue
                for k, m in product(product(LEFT, repeat=2), product(RIGHT, repeat=2)):
                    u = rectangle(sN, left, right, b, a, k, m)
                    found = cuts(u)
                    if b[0] == b[1]:
                        counts["neg_equal_rows"] += 1
                        counts["neg_equal_rows_offcut"] += any(c != k for c in found)
                        continue
                    counts["padded_rectangles"] += 1
                    assert found == [k], (s, b, a, k, m, found)
                    counts["factorizations"] += 1
                if b[0] != b[1]:
                    counts["seam_rectangles"] += 1
    assert counts["neg_equal_rows_offcut"] > 0 and counts["neg_interior_letter"] > 0
    for key, n in counts.items():
        print(f"{key}: {n}")
    print("neg_interior_example:", "/".join("".join(map(str, w)) for w in example))
    print("RECTANGLE_ORIGIN_BOUNDED_REPLAY_PASS")


if __name__ == "__main__":
    main()
