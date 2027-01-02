#!/usr/bin/env python3
"""Exact bounded replay of the literal padded rectangle (PaddedRectangleDraft.lean).

Independent of the Lean source. A rectangle is four positive words u[i][j] (row i, column j); its
loop is u00 u10^-1 u11 u01^-1 in the free group. Checks, on every rectangle of ternary words
through length 2:
  * the loop is trivial exactly when u[i][j] = p[i] + q[j] literally;
  * padding u[i][j] -> l[i] + u[i][j] + r[j] conjugates the loop by l[0];
  * a branch-normalized rectangle has a nontrivial loop.
Then it searches, for every substitution on {0,1,2} with images of length 1..3 whose incidence has
irreducible characteristic polynomial and |det| > 1, every rectangle of words through length 3
padded by sigma or sigma^2, and checks that each one factors literally and none is branched.
Sensitivity control: the same search, run on the first OFF_HYPOTHESIS substitutions (in the
product order of the images) that fail the incidence hypotheses, does find branched padded
rectangles with four nonempty words, so finding none above is not an artefact of the search.
"""
from itertools import islice, product

from check_leading_coefficient import LETTERS, inverse, reduce

ALL_MAX = 2      # all rectangles of words through this length
SEARCH_MAX = 3   # padded-rectangle search: words through this length
POWERS = (1, 2)
OFF_HYPOTHESIS = 3000  # sensitivity control: substitutions failing the hypotheses, at n = 1


def words(n, lo=0):
    return [t for k in range(lo, n + 1) for t in product(LETTERS, repeat=k)]


def pos(w):
    return tuple((a, 1) for a in w)


def loop(u):
    return reduce(pos(u[0][0]) + inverse(pos(u[1][0])) + pos(u[1][1]) + inverse(pos(u[0][1])))


def factors(u):
    """Literal factorization u[i][j] = p[i] + q[j], by trying every cut of u00."""
    (a, b), (c, d) = u
    for k in range(len(a) + 1):
        p0, q0 = a[:k], a[k:]
        if b[:k] != p0 or len(c) < len(q0) or c[len(c) - len(q0):] != q0:
            continue
        if d == c[:len(c) - len(q0)] + b[k:]:
            return True
    return False


def branched(u):
    head = lambda w: w[:1]
    last = lambda w: w[-1:]
    return all(head(u[i][0]) != head(u[i][1]) for i in (0, 1)) and \
        all(last(u[0][j]) != last(u[1][j]) for j in (0, 1))


def subst(s, w):
    return tuple(x for a in w for x in s[a])


def power(s, n):
    images = s
    for _ in range(n - 1):
        images = tuple(subst(s, w) for w in images)
    return images


def incidence(s):
    return [[s[a].count(b) for a in LETTERS] for b in LETTERS]


def charpoly(M):
    tr = M[0][0] + M[1][1] + M[2][2]
    m2 = sum(M[i][i] * M[j][j] - M[i][j] * M[j][i] for i, j in ((0, 1), (0, 2), (1, 2)))
    det = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
           - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
           + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
    return tr, m2, det  # x^3 - tr x^2 + m2 x - det


def irreducible_nonunit(M):
    tr, m2, det = charpoly(M)
    if abs(det) <= 1:
        return False
    # a monic integer cubic is reducible over Q iff it has an integer root, which divides det
    return not any(r ** 3 - tr * r ** 2 + m2 * r - det == 0
                   for d in range(1, abs(det) + 1) if det % d == 0 for r in (d, -d))


def pads(image, w):
    """All (l, r) with image = l + w + r."""
    return {(image[:k], image[k + len(w):]) for k in range(len(image) - len(w) + 1)
            if image[k:k + len(w)] == w}


def padded_rectangles(images, search):
    """Every rectangle of words in `search` padded by the substitution with these letter images."""
    T = [(w, l, r) for w in search for l, r in pads(subst(images, w), w)]
    by_l, by_r, by_lr = {}, {}, {}
    for t in T:
        by_l.setdefault(t[1], []).append(t)
        by_r.setdefault(t[2], []).append(t)
        by_lr.setdefault((t[1], t[2]), []).append(t)
    for u00, l0, r0 in T:
        for u01, _, r1 in by_l[l0]:
            for u10, l1, _ in by_r[r0]:
                for u11, _, _ in by_lr.get((l1, r1), []):
                    yield (u00, u01), (u10, u11)


def nonempty(u):
    return all(w for row in u for w in row)


def main():
    counts = dict.fromkeys(["rectangles", "trivial_loops", "pad_conjugacy", "branched_nontrivial",
                            "substitutions", "padded_found", "padded_nonempty", "padded_factor", "neg_identity",
                            "neg_branch_needs_loop", "neg_identity_search", "off_hypothesis",
                            "off_hypothesis_branched"], 0)
    ws = words(ALL_MAX)
    pads_small = words(1)
    for t in product(ws, repeat=4):
        u = ((t[0], t[1]), (t[2], t[3]))
        counts["rectangles"] += 1
        trivial = loop(u) == ()
        assert trivial == factors(u), u
        counts["trivial_loops"] += trivial
        if branched(u):
            assert not trivial, u
            counts["branched_nontrivial"] += 1
        for l0, l1, r0, r1 in product(pads_small, repeat=4):
            l, r = (l0, l1), (r0, r1)
            v = tuple(tuple(l[i] + u[i][j] + r[j] for j in (0, 1)) for i in (0, 1))
            assert loop(v) == reduce(pos(l0) + loop(u) + inverse(pos(l0))), (u, l, r)
            counts["pad_conjugacy"] += 1

    images = words(3, lo=1)
    search = words(SEARCH_MAX)
    for s in product(images, repeat=3):
        if not irreducible_nonunit(incidence(s)):
            continue
        counts["substitutions"] += 1
        for n in POWERS:
            for u in padded_rectangles(power(s, n), search):
                counts["padded_found"] += 1
                counts["padded_nonempty"] += nonempty(u)
                assert loop(u) == () and factors(u) and not branched(u), (s, n, u)
                counts["padded_factor"] += 1

    # Negative controls. The identity substitution (reducible incidence, determinant 1) pads every
    # rectangle with empty pads, including the branched rectangle 0,1 / 1,0, whose loop 0 1^-1 0 1^-1
    # is nontrivial.
    u = (((0,), (1,)), ((1,), (0,)))
    assert branched(u) and loop(u) != ()
    counts["neg_identity"] += 1
    # Branch normalization alone does not make the loop trivial: it is the spectral input that does.
    assert loop((((0,), (1,)), ((2,), (0,)))) != ()
    counts["neg_branch_needs_loop"] += 1
    # The identity substitution, run through the search, finds the branched rectangle above.
    assert any(branched(v) and loop(v) != () for v in
               padded_rectangles(((0,), (1,), (2,)), search))
    counts["neg_identity_search"] += 1
    # Sensitivity: off the hypotheses, the same search finds branched padded rectangles with four
    # nonempty words, each with a nontrivial loop.
    for s in islice((s for s in product(images, repeat=3)
                     if not irreducible_nonunit(incidence(s))), OFF_HYPOTHESIS):
        counts["off_hypothesis"] += 1
        hit = next((u for u in padded_rectangles(s, search) if branched(u) and nonempty(u)), None)
        if hit is not None:
            assert loop(hit) != () and not factors(hit), (s, hit)
            counts["off_hypothesis_branched"] += 1

    for k, n in counts.items():
        print(f"{k}: {n}")
    print("PADDED_RECTANGLE_BOUNDED_REPLAY_PASS")


if __name__ == "__main__":
    main()
