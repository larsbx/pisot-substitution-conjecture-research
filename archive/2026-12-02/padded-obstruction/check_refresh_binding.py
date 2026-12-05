#!/usr/bin/env python3
"""Exact bounded replay of the refresh binding (RefreshBindingDraft.lean, PeriodicConjugacyDraft.lean).

Independent of the Lean source. Reuses the truncated Magnus series of check_leading_coefficient.py.
For an endomorphism phi given by its letter images, and g of leading degree d, checks that phi(g)
has no coefficient of positive degree below d and that, at degree d,

    coeff(phi g, w) = sum_{|u| = d} coeff(g, u) * prod_i inc(w_i, u_i),

with inc(b, a) the signed number of b in phi(a). Exact rationals, no sampling.
"""
from itertools import product

from check_leading_coefficient import LETTERS, inverse, leading, magnus, reduce, reduced_words

WORD_MAX = 3      # g ranges over the nontrivial reduced signed words through this length
POS_IMAGE_MAX = 2  # positive images of each letter through this length
ITERATES = 3      # p-fold refresh against phi^p, on the positive maps


def apply(phi, w):
    out = ()
    for a, s in w:
        out += phi[a] if s == 1 else inverse(phi[a])
    return reduce(out)


def incidence(phi):
    return [[sum(s for x, s in phi[a] if x == b) for a in LETTERS] for b in LETTERS]


def refresh(M, lead, d):
    out = {}
    for w in product(LETTERS, repeat=d):
        c = 0
        for u, x in lead.items():
            t = x
            for b, a in zip(w, u):
                t *= M[b][a]
            c += t
        if c:
            out[w] = c
    return out


def check(phi, g, counts, key):
    d, lead = leading(g, WORD_MAX)
    image = magnus(apply(phi, g), d)
    assert all(not x for u, x in image.items() if 0 < len(u) < d), (phi, g)
    got = {u: x for u, x in image.items() if len(u) == d and x}
    assert got == refresh(incidence(phi), lead, d), (phi, g)
    counts[key] += 1


def main():
    words = [w for w in reduced_words(WORD_MAX) if w]
    pos = [tuple((a, 1) for a in t) for k in range(1, POS_IMAGE_MAX + 1)
           for t in product(LETTERS, repeat=k)]
    signed = [((a, s),) for a in LETTERS for s in (1, -1)]
    counts = dict.fromkeys(["positive", "signed", "iterate", "neg_above", "neg_rotation"], 0)

    # 1. Positive images through length 2: all 1728 endomorphisms.
    for phi in product(pos, repeat=3):
        for g in words:
            check(phi, g, counts, "positive")
    # 2. Signed one-letter images: all 216 endomorphisms, inverses included.
    for phi in product(signed, repeat=3):
        for g in words:
            check(phi, g, counts, "signed")
    # 3. Iterates: phi^p against the p-fold refresh, positive images through length 2.
    for phi in product(pos, repeat=3):
        M = incidence(phi)
        for g in (w for w in words if len(w) <= 2):
            d, lead = leading(g, WORD_MAX)
            h = g
            for _ in range(ITERATES):
                h, lead = apply(phi, h), refresh(M, lead, d)
                image = magnus(h, d)
                assert {u: x for u, x in image.items() if len(u) == d and x} == lead, (phi, g)
                counts["iterate"] += 1

    # Negative controls. Above the leading degree the tensor image is not the coefficient:
    # phi(a) = ab, g = a has leading degree 1 and coeff(phi g, ab) = 1, while the degree-2
    # refresh of g's degree-2 coefficients (all zero) is 0.
    phi = (((0, 1), (1, 1)), ((1, 1),), ((2, 1),))
    assert magnus(apply(phi, ((0, 1),)), 2).get((0, 1)) == 1
    assert refresh(incidence(phi), {}, 2) == {}
    counts["neg_above"] += 1
    # The hypotheses on the incidence are needed: the rotation a -> b -> c -> a has reducible
    # characteristic polynomial x^3 - 1 and determinant 1, and fixes every g under phi^3.
    rot = (((1, 1),), ((2, 1),), ((0, 1),))
    for g in words:
        assert apply(rot, apply(rot, apply(rot, g))) == g
    counts["neg_rotation"] += 1

    print(f"words: {len(words)}; positive maps: {len(pos) ** 3}; signed maps: {len(signed) ** 3}")
    for k, n in counts.items():
        print(f"{k}: {n}")
    print("REFRESH_BINDING_BOUNDED_REPLAY_PASS")


if __name__ == "__main__":
    main()
