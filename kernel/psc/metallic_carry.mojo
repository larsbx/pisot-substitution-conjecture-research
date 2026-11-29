"""The seven-state carry automaton deciding equal values in metallic bases.

Let `beta^2 = m beta + 1`, `m >= 1`, and read two digit streams `d, e` over
`{0, ..., m}` most significant first. With `delta_n = d_n - e_n` the integer
carry

    (a_0, b_0) = (0, 0),    (a_(n+1), b_(n+1)) = (b_n + delta_n, a_n + m b_n)

has value `z_n = a_n + b_n beta`, and `z_(n+1) = beta z_n + delta_n`. The Lean
module `PscVerif.BetaMetallicCarry` proves, for every `m >= 1`:

* `value_eq_iff_seven`: `value d = value e` iff every carry lies in

      SEVEN = {(0,0), (1,0), (-1,0), (-m,1), (1-m,1), (m,-1), (m-1,-1)},

  the values `0, +-1, +-r, +-(1+r)` with `r = 1/beta`;
* `seven_reachable`: each of the seven occurs for a pair with equal values.

This module is the canonical executable form of that criterion. It needs no
real arithmetic at all: membership in `SEVEN` is an integer test. For
ultimately periodic streams `d = p (q)^omega` it decides equality exactly. The
combined difference stream is itself ultimately periodic. After the prefix,
the carry at each period boundary is a function of the previous boundary
carry, so once a boundary carry repeats every later carry repeats. While the
carries stay in `SEVEN` a boundary carry must repeat within eight periods.
Leaving `SEVEN` at any step decides inequality.

Malformed input (a digit outside `{0, ..., m}`, an empty period, `m < 1`)
raises: it is an impossible state, not an inconclusive search.
"""


@fieldwise_init
struct Carry(ImplicitlyCopyable, Equatable):
    var a: Int
    var b: Int

    def __eq__(self, rhs: Carry) -> Bool:
        return self.a == rhs.a and self.b == rhs.b


def carry_step(m: Int, c: Carry, delta: Int) -> Carry:
    """One digit-difference step, `z -> beta z + delta`, in coordinates."""
    return Carry(c.b + delta, c.a + m * c.b)


def seven_states(m: Int) -> List[Carry]:
    """The seven carries, in the order of the Lean set `Base.seven m`."""
    var out = List[Carry]()
    out.append(Carry(0, 0))
    out.append(Carry(1, 0))
    out.append(Carry(-1, 0))
    out.append(Carry(-m, 1))
    out.append(Carry(1 - m, 1))
    out.append(Carry(m, -1))
    out.append(Carry(m - 1, -1))
    return out^


def in_seven(m: Int, c: Carry) -> Bool:
    if c.b == 0:
        return c.a >= -1 and c.a <= 1
    if c.b == 1:
        return c.a == -m or c.a == 1 - m
    if c.b == -1:
        return c.a == m or c.a == m - 1
    return False


def _check_base(m: Int) raises:
    if m < 1:
        raise Error("metallic_carry: the base parameter m must be at least 1")


def _check_digits(m: Int, w: List[Int]) raises:
    for i in range(len(w)):
        if w[i] < 0 or w[i] > m:
            raise Error("metallic_carry: digit outside {0, ..., m}")


def _lasso_digit(prefix: List[Int], period: List[Int], i: Int) -> Int:
    if i < len(prefix):
        return prefix[i]
    return period[(i - len(prefix)) % len(period)]


def _gcd(x: Int, y: Int) -> Int:
    var a = x
    var b = y
    while b != 0:
        var t = a % b
        a = b
        b = t
    return a


def lasso_equal(
    m: Int, dp: List[Int], dq: List[Int], ep: List[Int], eq: List[Int]
) raises -> Bool:
    """Exact decision of `value(dp dq^omega) = value(ep eq^omega)`."""
    _check_base(m)
    if len(dq) == 0 or len(eq) == 0:
        raise Error("metallic_carry: a period must be non-empty")
    _check_digits(m, dp)
    _check_digits(m, dq)
    _check_digits(m, ep)
    _check_digits(m, eq)
    var head = len(dp) if len(dp) > len(ep) else len(ep)
    var per = len(dq) // _gcd(len(dq), len(eq)) * len(eq)
    var c = Carry(0, 0)
    for i in range(head):
        c = carry_step(m, c, _lasso_digit(dp, dq, i) - _lasso_digit(ep, eq, i))
        if not in_seven(m, c):
            return False
    var seen = List[Carry]()
    seen.append(c)
    # At most seven distinct boundary carries, so eight periods suffice.
    for k in range(8):
        for j in range(per):
            var i = head + k * per + j
            c = carry_step(m, c, _lasso_digit(dp, dq, i) - _lasso_digit(ep, eq, i))
            if not in_seven(m, c):
                return False
        for s in range(len(seen)):
            if seen[s] == c:
                return True
        seen.append(c)
    raise Error("metallic_carry: no repeated boundary carry within eight periods")


def reachable_states(m: Int) raises -> List[Carry]:
    """Carries reachable from `(0, 0)` by bounded differences inside `SEVEN`."""
    _check_base(m)
    var found = List[Carry]()
    found.append(Carry(0, 0))
    var frontier = 0
    while frontier < len(found):
        var c = found[frontier]
        frontier += 1
        for delta in range(-m, m + 1):
            var n = carry_step(m, c, delta)
            if not in_seven(m, n):
                continue
            var known = False
            for s in range(len(found)):
                if found[s] == n:
                    known = True
                    break
            if not known:
                found.append(n)
    return found^
