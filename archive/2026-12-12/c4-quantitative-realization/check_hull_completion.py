#!/usr/bin/env python3
"""Independent exact finite controls for the balanced packet/hull interface.

These are literal rational placements, not a legal-hull census or a proof
that rational tile lengths satisfy irreducible Pisot hypotheses.
"""
from collections import Counter
from fractions import Fraction
from itertools import product

LENGTHS = (Fraction(1), Fraction(3, 2), Fraction(7, 5))


def placed(w):
    x = Fraction(0)
    out = []
    for a in w:
        out.append((a, x))
        x += LENGTHS[a]
    return out


def signed_count(word):
    c = Counter(word)
    return tuple(c[i] for i in range(3))


def completion(a, b, d):
    u = [i for i, x in enumerate(d) for _ in range(max(x, 0))]
    v = [i for i, x in enumerate(d) for _ in range(max(-x, 0))]
    return u + [a] + v + [b], v + [b] + u + [a], len(u), len(v)


def strict_bounds(a, b, d):
    shift = sum((x * y for x, y in zip(LENGTHS, d)), Fraction(0))
    return -LENGTHS[a] < shift < LENGTHS[b], shift


def validate(a, b, d, top, bot, i, j):
    if Counter(top) != Counter(bot):
        raise ValueError("unbalanced literal suffix")
    if top[i] != a or bot[j] != b:
        raise ValueError("forged selected ordinal/label")
    actual = tuple(x - y for x, y in zip(signed_count(top[:i]), signed_count(bot[:j])))
    if actual != d:
        raise ValueError("wrong ordered integral prefix residual")


def must_refuse(fn, msg):
    try:
        fn()
    except ValueError:
        print("REJECT", msg)
    else:
        raise AssertionError("falsified control accepted: " + msg)


def main():
    packets = overlaps = touches = disjoint = 0
    centered = 0
    for a, b in product(range(3), repeat=2):
        for d in product(range(-4, 5), repeat=3):
            packets += 1
            top, bot, i, j = completion(a, b, d)
            validate(a, b, d, top, bot, i, j)
            x = placed(top)[i][1]
            y = placed(bot)[j][1]
            interior, shift = strict_bounds(a, b, d)
            assert x - y == shift
            lo = max(x, y)
            hi = min(x + LENGTHS[a], y + LENGTHS[b])
            assert interior == (lo < hi)
            if interior:
                overlaps += 1
                z = (lo + hi) / 2
                # Common translation retains the exact offset and two
                # actual selected parent starts in both strict interiors.
                assert x-z < 0 < x-z+LENGTHS[a]
                assert y-z < 0 < y-z+LENGTHS[b]
                assert (x-z)-(y-z) == shift
                centered += 1
            elif lo == hi:
                touches += 1
            else:
                disjoint += 1
    print("PACKET_COMPLETIONS", packets)
    print("STRICT_POSITIVE_INTERIOR", overlaps)
    print("EXACT_COMMON_CENTERED_PLACEMENTS", centered)
    print("BOUNDARY_ONLY_NOT_STRICT", touches)
    print("DISJOINT", disjoint)
    d = (2, -1, 1)
    top, bot, i, j = completion(1, 2, d)
    assert top[:i] == [0, 0, 2] and bot[:j] == [1]
    must_refuse(lambda: validate(1, 2, tuple(-x for x in d), top, bot, i, j), "swapped offset sign")
    must_refuse(lambda: validate(1, 2, d, top + [0], bot, i, j), "unbalanced suffix")
    must_refuse(lambda: validate(1, 2, d, top, bot, 0, j), "forged marked ordinal")
    # The nonunit doubling inverse limit has distinct compatible histories
    # with the same zeroth coordinate. This exact finite check is backed by
    # the formula z_n=0, w_n=2^-n mod one for all n>0.
    z = [Fraction(0)] * 9
    w = [Fraction(0)] + [Fraction(1, 2**n) for n in range(1,9)]
    assert z[0] == w[0] and z[1] != w[1]
    assert all((2*z[n+1]) % 1 == z[n] for n in range(8))
    assert all((2*w[n+1]) % 1 == w[n] for n in range(8))
    print("CONTROL distinct nonunit histories share zeroth coordinate")
    print("PASS exact independent rational packet completion controls")


if __name__ == "__main__":
    main()
