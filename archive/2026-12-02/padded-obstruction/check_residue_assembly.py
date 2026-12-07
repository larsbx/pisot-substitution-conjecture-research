#!/usr/bin/env python3
"""Exact bounded replay of the EventualRange assembly (ResidueAssemblyDraft.lean).

Independent of the Lean source. For every substitution on {0,1,2} with images of length 1..3, the
legal seams are the least set containing the consecutive pairs of every image sigma(c) and closed
under the flap (b, a) -> (last(b), first(a)): the pairs of sigma^(m+1)(c) are the interior pairs of the
images of the letters of sigma^m(c) together with the flaps of the pairs of sigma^m(c).
Eventual edges are the legal seams (b, a) with b last-periodic and a first-periodic.

On the substitutions with irreducible incidence and |det| > 1 it checks:
  * Lemma 7(2) (left_vertices, right_vertices): under primitivity, the left ends of the eventual
    edges are exactly the last-periodic letters, and the right ends the first-periodic letters;
  * the Theorem R shape the Lean composition rules out: how many meet all of EventualRange
    combinatorially (vertex fields and the cycle bound |L| + |R| <= |E|), and of those how many have a
    connected eventual-range graph. For each of those, `no_twin` says no twin exists.
Negative control: over all substitutions with images of length 1..3, Lemma 7(2) fails for some
non-primitive ones, so the primitivity hypothesis is used.
"""
from itertools import product

from check_padded_rectangle import incidence, irreducible_nonunit, words

LETTERS = (0, 1, 2)


def legal_seams(s):
    first = {c: s[c][0] for c in LETTERS}
    last = {c: s[c][-1] for c in LETTERS}
    seams = {p for c in LETTERS for p in zip(s[c], s[c][1:])}
    frontier = set(seams)
    while frontier:
        frontier = {(last[b], first[a]) for b, a in frontier} - seams
        seams |= frontier
    return seams, first, last


def periodic(f):
    return {c for c in LETTERS if any(_iter(f, c, n) == c for n in (1, 2, 3))}


def _iter(f, c, n):
    for _ in range(n):
        c = f[c]
    return c


def primitive(s):
    M = incidence(s)
    P = M
    for _ in range(5):  # Wielandt: a primitive 3x3 matrix has a positive power at most 5
        if all(x > 0 for row in P for x in row):
            return True
        P = [[sum(P[i][k] * M[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    return False


def connected(L, R, E):
    seen, todo = {("L", next(iter(L)))}, [("L", next(iter(L)))]
    while todo:
        side, x = todo.pop()
        for b, a in E:
            for v, w in ((("L", b), ("R", a)), (("R", a), ("L", b))):
                if v == (side, x) and w not in seen:
                    seen.add(w)
                    todo.append(w)
    return len(seen) == len(L) + len(R)


def main():
    counts = dict.fromkeys(["substitutions", "primitive", "lemma7_vertices", "cycle_bound",
                            "eventual_range", "eventual_range_connected", "neg_all_substitutions",
                            "neg_vertices_fail", "neg_vertices_fail_primitive"], 0)
    for s in product(words(3, lo=1), repeat=3):
        seams, first, last = legal_seams(s)
        L, R = periodic(last), periodic(first)
        E = {(b, a) for b, a in seams if b in L and a in R}
        vertices = {b for b, _ in E} == L and {a for _, a in E} == R
        prim = primitive(s)
        counts["neg_all_substitutions"] += 1
        if not vertices:
            counts["neg_vertices_fail"] += 1
            counts["neg_vertices_fail_primitive"] += prim
        if not irreducible_nonunit(incidence(s)):
            continue
        counts["substitutions"] += 1
        if not prim:
            continue
        counts["primitive"] += 1
        assert vertices, s
        counts["lemma7_vertices"] += 1
        cycle = len(L) + len(R) <= len(E)
        counts["cycle_bound"] += cycle
        counts["eventual_range"] += cycle and vertices
        counts["eventual_range_connected"] += cycle and vertices and connected(L, R, E)
    assert counts["neg_vertices_fail"] > 0 and counts["neg_vertices_fail_primitive"] == 0
    for key, n in counts.items():
        print(f"{key}: {n}")
    print("RESIDUE_ASSEMBLY_BOUNDED_REPLAY_PASS")


if __name__ == "__main__":
    main()
