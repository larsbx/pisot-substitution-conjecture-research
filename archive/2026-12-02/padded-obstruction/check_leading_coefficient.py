#!/usr/bin/env python3
"""Exact bounded replay of the leading-coefficient candidate (LeadingCoefficientDraft.lean).

Independent of the Lean source: the Magnus coefficients are computed by truncated
noncommutative series, the readout by dense cut matrices. Exact rationals, no sampling.
"""
from fractions import Fraction
from itertools import product

LETTERS = (0, 1, 2)
WORD_MAX = 4      # reduced signed words through this length
TARGET_MAX = 3    # target words (repeats allowed) through this length
CONJ_MAX = 2      # conjugators: reduced signed words through this length


def reduced_words(n):
    out = [()]
    for k in range(n):
        out += [w + ((a, s),) for w in out if len(w) == k for a in LETTERS for s in (1, -1)
                if not (w and w[-1] == (a, -s))]
    return out


def inverse(w):
    return tuple((a, -s) for a, s in reversed(w))


def reduce(w):
    out = []
    for x in w:
        if out and out[-1] == (x[0], -x[1]):
            out.pop()
        else:
            out.append(x)
    return tuple(out)


# Truncated Magnus series: dict word -> Fraction, degree <= D.
def series_letter(a, s, D):
    if s == 1:
        return {(): Fraction(1), (a,): Fraction(1)}
    return {(a,) * k: Fraction((-1) ** k) for k in range(D + 1)}


def series_mul(p, q, D):
    r = {}
    for u, x in p.items():
        for v, y in q.items():
            if len(u) + len(v) <= D:
                r[u + v] = r.get(u + v, 0) + x * y
    return {u: x for u, x in r.items() if x}


def magnus(w, D):
    p = {(): Fraction(1)}
    for a, s in w:
        p = series_mul(p, series_letter(a, s, D), D)
    return p


# Cut matrices on a target v: X_a has 1 at (i, i+1) when v[i] = a.
def eye(n):
    return [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]


def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][t] * B[t][j] for t in range(n)) for j in range(n)] for i in range(n)]


def shift(v, a):
    n = len(v) + 1
    return [[Fraction(int(j == i + 1 and v[i] == a)) for j in range(n)] for i in range(n)]


def letter_matrix(v, a, s):
    n = len(v) + 1
    X = shift(v, a)
    if s == 1:
        return [[eye(n)[i][j] + X[i][j] for j in range(n)] for i in range(n)]
    # inverse of 1 + X: sum_{k <= |v|} (-X)^k, exact since X^(|v|+1) = 0
    acc, P = eye(n), eye(n)
    for _ in range(len(v)):
        P = mat_mul(P, [[-x for x in row] for row in X])
        acc = [[acc[i][j] + P[i][j] for j in range(n)] for i in range(n)]
    return acc


def evaluate(w, v):
    M = eye(len(v) + 1)
    for a, s in w:
        M = mat_mul(M, letter_matrix(v, a, s))
    return M


def readout(w, v):
    return evaluate(w, v)[0][len(v)]


def runs(w):
    out = []
    for x in w:
        if out and out[-1][0] == x:
            out[-1][1] += 1
        else:
            out.append([x, 1])
    return out


def targets(n):
    return [t for k in range(1, n + 1) for t in product(LETTERS, repeat=k)]


def leading(w, D):
    p = magnus(w, D)
    degs = [len(u) for u, x in p.items() if u and x]
    if not degs:
        return None, {}
    d = min(degs)
    return d, {u: x for u, x in p.items() if len(u) == d}


def main():
    words = [w for w in reduced_words(WORD_MAX) if w]
    conj = reduced_words(CONJ_MAX)
    tgts = targets(TARGET_MAX)
    counts = dict.fromkeys(["readout", "cut_word", "leading_form", "conjugation", "additivity",
                            "inverse", "neg_conj_above", "neg_repeat_target"], 0)

    # 1. The readout is the aggregated Magnus coefficient, on every target, repeats included.
    for w in words:
        p = magnus(w, TARGET_MAX)
        for v in tgts:
            assert readout(w, v) == p.get(v, 0), (w, v)
            counts["readout"] += 1

    # 2. Band cap: the leading degree is at most the number of runs, and at the cut word the
    #    coefficient is the product of signed run exponents.
    for w in words:
        rs = runs(w)
        cut = tuple(x[0][0] for x in rs)
        prod = Fraction(1)
        for (a, s), e in rs:
            prod *= s * e
        assert readout(w, cut) == prod != 0, w
        d, lead = leading(w, len(cut))
        assert d is not None and 1 <= d <= len(cut), w
        counts["cut_word"] += 1

    # 3-5. At the leading degree: leading form, conjugation invariance, additivity, inverse.
    for w in words:
        d, lead = leading(w, TARGET_MAX)
        if d is None:
            continue
        for v in (t for t in tgts if len(t) == d):
            c = lead.get(v, 0)
            M = evaluate(w, v)
            n = len(v)
            assert all(M[i][j] == (1 if i == j else c if (i, j) == (0, n) else 0)
                       for i in range(n + 1) for j in range(n + 1)), (w, v)
            counts["leading_form"] += 1
            assert readout(reduce(inverse(w)), v) == -c
            counts["inverse"] += 1
            for h in conj:
                assert readout(reduce(h + w + inverse(h)), v) == c, (h, w, v)
                counts["conjugation"] += 1
    by_degree = {}
    for w in words:
        d, _ = leading(w, TARGET_MAX)
        if d is not None:
            by_degree.setdefault(d, []).append(w)
    for d, ws in sorted(by_degree.items()):
        sample = ws[:12]
        for w1, w2 in product(sample, repeat=2):
            for v in (t for t in tgts if len(t) == d):
                assert readout(w1 + w2, v) == readout(w1, v) + readout(w2, v), (w1, w2, v)
                counts["additivity"] += 1

    # Negative controls. Above the leading degree conjugation moves coefficients:
    # g = a, h = b, coefficient of ab is 0 in g and -1 in b a b^-1.
    a, b = (0, 1), (1, 1)
    assert readout((a,), (0, 1)) == 0 and readout((b, a, (1, -1)), (0, 1)) == -1
    counts["neg_conj_above"] += 1
    # A repeated target is not square-zero: a^2 has coefficient 1 at aa, while the
    # run-label detector would need distinct neighbouring labels.
    assert readout((a, a), (0, 0)) == 1 and mat_mul(shift((0, 0), 0), shift((0, 0), 0)) != \
        [[0] * 3 for _ in range(3)]
    counts["neg_repeat_target"] += 1

    print(f"reduced words: {len(words)}; targets: {len(tgts)}; conjugators: {len(conj)}")
    for k, n in counts.items():
        print(f"{k}: {n}")
    print("LEADING_COEFFICIENT_BOUNDED_REPLAY_PASS")


if __name__ == "__main__":
    main()
