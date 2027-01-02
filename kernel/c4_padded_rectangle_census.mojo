"""Exact bounded padded-rectangle census; prints the receipt of check_padded_rectangle.py.

Canonical Mojo implementation of archive/2026-12-02/padded-obstruction/check_padded_rectangle.py,
which stays as an independently written oracle: both must print padded-rectangle.expected.txt.
"""

from finite_exact.checked_int import checked_add
from psc.c4_padded_rectangle import (
    words, loop, conjugated_loop, factors, branched, power, irreducible_nonunit, search_padded,
)

comptime ALL_MAX = 2         # all rectangles of words through this length
comptime SEARCH_MAX = 3      # padded-rectangle search: words through this length
comptime OFF_HYPOTHESIS = 3000


def main() raises:
    var ws = words(ALL_MAX)
    var small = words(1)
    var rectangles = 0
    var trivial_loops = 0
    var pad_conjugacy = 0
    var branched_nontrivial = 0
    for a in ws:
        for b in ws:
            for c in ws:
                for d in ws:
                    var u: List[List[Int]] = [a.copy(), b.copy(), c.copy(), d.copy()]
                    rectangles += 1
                    var trivial = len(loop(u)) == 0
                    if trivial != factors(u):
                        raise Error("loop triviality differs from literal factorization")
                    if trivial:
                        trivial_loops += 1
                    if branched(u):
                        if trivial:
                            raise Error("branched rectangle with a trivial loop")
                        branched_nontrivial += 1
                    for l0 in small:
                        for l1 in small:
                            for r0 in small:
                                for r1 in small:
                                    var v = List[List[Int]]()
                                    var ls: List[List[Int]] = [l0.copy(), l1.copy()]
                                    var rs: List[List[Int]] = [r0.copy(), r1.copy()]
                                    for i in range(2):
                                        for j in range(2):
                                            var w = ls[i].copy()
                                            w.extend(u[2 * i + j].copy())
                                            w.extend(rs[j].copy())
                                            v.append(w^)
                                    if loop(v) != conjugated_loop(l0, u):
                                        raise Error("padding is not conjugation of the loop")
                                    pad_conjugacy = checked_add(pad_conjugacy, 1)

    var images = words(3, 1)
    var search = words(SEARCH_MAX)
    var substitutions = 0
    var found = 0
    var found_nonempty = 0
    var off = 0
    var off_branched = 0
    for a in images:
        for b in images:
            for c in images:
                var s: List[List[Int]] = [a.copy(), b.copy(), c.copy()]
                if irreducible_nonunit(s):
                    substitutions += 1
                    for n in [1, 2]:
                        var t = search_padded(power(s, n), search, False)
                        found = checked_add(found, t.found)
                        found_nonempty = checked_add(found_nonempty, t.nonempty)
                elif off < OFF_HYPOTHESIS:
                    off += 1
                    off_branched += search_padded(s, search, True).branched_nonempty

    # Negative controls: the identity pads the branched rectangle 0,1 / 1,0 with a nontrivial loop.
    var identity: List[List[Int]] = [[0], [1], [2]]
    var x: List[List[Int]] = [[0], [1], [1], [0]]
    if not branched(x) or len(loop(x)) == 0:
        raise Error("identity control")
    var y: List[List[Int]] = [[0], [1], [2], [0]]
    if len(loop(y)) == 0:
        raise Error("branch-needs-loop control")
    var identity_search = search_padded(identity, search, True).branched_nonempty

    print("rectangles:", rectangles)
    print("trivial_loops:", trivial_loops)
    print("pad_conjugacy:", pad_conjugacy)
    print("branched_nontrivial:", branched_nontrivial)
    print("substitutions:", substitutions)
    print("padded_found:", found)
    print("padded_nonempty:", found_nonempty)
    print("padded_factor:", found)
    print("neg_identity:", 1)
    print("neg_branch_needs_loop:", 1)
    print("neg_identity_search:", identity_search)
    print("off_hypothesis:", off)
    print("off_hypothesis_branched:", off_branched)
    print("PADDED_RECTANGLE_BOUNDED_REPLAY_PASS")
