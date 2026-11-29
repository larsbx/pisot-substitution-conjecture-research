"""Independent oracle for value equality of ultimately periodic metallic streams.

Canonical implementation: kernel/psc/metallic_carry.mojo, pinned by
kernel/tests/test_metallic_carry.mojo, which decides equality with the integer
seven-state carry automaton (Lean: PscVerif.BetaMetallicCarry.value_eq_iff_seven).

This stdlib script shares no code with it and uses a different method: it
computes each value exactly as an element x + y sqrt(D) of Q(sqrt(D)),
D = m^2 + 4, with Fraction coordinates, and compares the coordinates. With
r = 1/beta = beta - m = (-m + sqrt D)/2,

    value(p q^omega) = sum_i p_i r^(i+1) + r^|p| (sum_j q_j r^(j+1)) / (1 - r^|q|).

Nothing here is capped or floating point. Usage:

    python3 oracles/python/metallic_carry.py

prints the number of ordered lasso pairs with equal value, for m = 1, 2, 3,
over prefixes of length at most two and periods of length one or two.
"""
from fractions import Fraction
from itertools import product


class QD:
    """x + y sqrt(D) with rational coordinates."""

    def __init__(self, D, x, y=0):
        self.D, self.x, self.y = D, Fraction(x), Fraction(y)

    def __add__(self, o):
        return QD(self.D, self.x + o.x, self.y + o.y)

    def __sub__(self, o):
        return QD(self.D, self.x - o.x, self.y - o.y)

    def __mul__(self, o):
        return QD(self.D, self.x * o.x + self.D * self.y * o.y, self.x * o.y + self.y * o.x)

    def inv(self):
        n = self.x * self.x - self.D * self.y * self.y
        if n == 0:
            raise ZeroDivisionError("zero in Q(sqrt D)")
        return QD(self.D, self.x / n, -self.y / n)

    def key(self):
        return (self.x, self.y)


def lasso_value(m, prefix, period):
    D = m * m + 4
    if not period:
        raise ValueError("empty period")
    if any(d < 0 or d > m for d in list(prefix) + list(period)):
        raise ValueError("digit outside {0..m}")
    one = QD(D, 1)
    r = QD(D, Fraction(-m, 2), Fraction(1, 2))
    rp, total = one, QD(D, 0)
    for d in prefix:
        rp = rp * r
        total = total + QD(D, d) * rp
    rq, ptotal = one, QD(D, 0)
    for d in period:
        rq = rq * r
        ptotal = ptotal + QD(D, d) * rq
    return total + rp * ptotal * (one - rq).inv()


def lassos(m):
    prefixes = [w for n in range(3) for w in product(range(m + 1), repeat=n)]
    periods = [w for n in range(1, 3) for w in product(range(m + 1), repeat=n)]
    return [(p, q) for p in prefixes for q in periods]


def equal_pair_count(m):
    counts = {}
    for p, q in lassos(m):
        k = lasso_value(m, p, q).key()
        counts[k] = counts.get(k, 0) + 1
    return sum(c * c for c in counts.values())


def self_check():
    # Golden collisions and their near misses, by value.
    v = lambda m, p, q: lasso_value(m, p, q).key()
    assert v(1, (1, 0, 0), (0,)) == v(1, (0, 1, 1), (0,))
    assert v(1, (1,), (0,)) == v(1, (), (0, 1))
    assert v(1, (1,), (0,)) != v(1, (), (0,))
    for m in range(2, 7):
        assert v(m, (1, 0, 0), (0,)) == v(m, (0, m, 1), (0,))
        assert v(m, (1,), (0,)) == v(m, (), (0, m))


if __name__ == "__main__":
    self_check()
    for m in (1, 2, 3):
        print(m, equal_pair_count(m))
