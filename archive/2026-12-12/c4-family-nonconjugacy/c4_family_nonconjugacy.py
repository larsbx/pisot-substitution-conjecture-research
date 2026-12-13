"""Independent exact Barge–Diamond eventual-range replay for sigma_k.

This oracle checks finite graph inputs, not a theorem about Čech cohomology.
The proof of uniformity uses two parameter cells: at k=1 versus k>=2, all
run-presence and adjacency tests in the literal/canonical images are fixed.
Exact greedy digits are independently recovered by interval isolation in
Q[x]/(x^3-k*x^2-2*x-2), never by floating-point evaluation.
"""

from dataclasses import dataclass
from fractions import Fraction
from itertools import permutations, product


def require(condition, message):
    if not condition:
        raise ValueError(message)


# A word is represented as nonempty canonical runs (letter, multiplicity).
# This is exact at arbitrary positive k, without expanding a length-k word.
def literal(k):
    require(k >= 1, "positive parameter required")
    return (
        ((1, 1),),
        ((0, 1), (1, k), (2, 1)),
        ((0, 2), (1, 1)),
    )


def from_parry_digits(digits):
    """Canonical simple-Parry substitution on 0,...,p-1."""
    require(len(digits) >= 2 and digits[0] > 0 and digits[-1] > 0,
            "finite nontrivial greedy expansion required")
    return tuple(
        (((0, d),) if d else ()) + (((i + 1, 1),) if i + 1 < len(digits) else ())
        for i, d in enumerate(digits)
    )


def poly(k, x):
    return ((x - k) * x - 2) * x - 2


def mul_x(k, a):
    return (2 * a[2], a[0] + 2 * a[2], a[1] + k * a[2])


def interval_mul(x, y):
    values = tuple(a * b for a, b in product(x, y))
    return min(values), max(values)


def interval_eval(a, bounds):
    result = (Fraction(a[-1]),) * 2
    for c in reversed(a[:-1]):
        lo, hi = interval_mul(result, bounds)
        result = lo + c, hi + c
    return result


def floor_fraction(x):
    return x.numerator // x.denominator


def isolate_floor(k, a, bounds):
    """Determine the floor of a(beta) by certified rational enclosures.

    No numerical estimate is accepted as a comparison. The only exact
    integer boundary is a constant expression, since p is irreducible.
    The finite iteration guard is a replay resource bound, not a proof.
    """
    if a[1:] == (0, 0):
        return a[0], bounds
    lo, hi = bounds
    for _ in range(256):
        lower, upper = interval_eval(a, (lo, hi))
        if floor_fraction(lower) == floor_fraction(upper):
            return floor_fraction(lower), (lo, hi)
        m = (lo + hi) / 2
        sign = poly(k, m)
        require(sign != 0, "unexpected rational root")
        if sign < 0:
            lo = m
        else:
            hi = m
    raise ValueError("floor-isolation resource bound exceeded")


def greedy_digits(k):
    require(k >= 1, "positive parameter required")
    # Rational-root test: no rational root of the monic cubic.
    require(all(poly(k, r) != 0 for r in (-2, -1, 1, 2)),
            "cubic not irreducible")
    bounds = (Fraction(max(k, 2)), Fraction(max(k + 1, 3)))
    lo, hi = bounds
    require(poly(k, lo) < 0 < poly(k, hi), "root not bracketed")
    # p'(lo)>0; p'' positive throughout bracket => p strictly increasing.
    require(3 * lo * lo - 2 * k * lo - 2 > 0 and 6 * lo - 2 * k > 0,
            "root monotonicity not verified")
    state = (1, 0, 0)
    digits = []
    for _ in range(32):
        t = mul_x(k, state)
        d, bounds = isolate_floor(k, t, bounds)
        require(d >= 0, "negative greedy digit")
        state = (t[0] - d, t[1], t[2])
        digits.append(d)
        if state == (0, 0, 0):
            return tuple(digits)
    raise ValueError("simple-Parry digit replay resource bound exceeded")


def check_canonical(k, words):
    require(words == from_parry_digits(greedy_digits(k)),
            "substitution is not the canonical greedy beta-substitution")


def validate_words(words):
    n = len(words)
    require(n > 0, "empty alphabet")
    for w in words:
        require(bool(w), "empty image")
        require(all(0 <= s < n and m > 0 for s, m in w), "invalid run")
        require(all(s != t for (s, _), (t, _) in zip(w, w[1:])), "unmerged runs")


def incidence(words):
    return tuple(tuple(sum(m for s, m in w if s == a) for w in words)
                 for a in range(len(words)))


def rank_q(matrix):
    rows = [list(map(Fraction, row)) for row in matrix]
    r = 0
    for j in range(len(rows[0])):
        idx = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if idx is None:
            continue
        rows[r], rows[idx] = rows[idx], rows[r]
        value = rows[r][j]
        rows[r] = [v / value for v in rows[r]]
        for i in range(r + 1, len(rows)):
            q = rows[i][j]
            rows[i] = [x - q * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def primitive_control(matrix):
    n = len(matrix)
    require(any(matrix[i][i] > 0 for i in range(n)), "no self-loop")
    for src in range(n):
        seen = {src}
        while True:
            new = seen | {i for j in seen for i in range(n) if matrix[i][j] > 0}
            if new == seen:
                break
            seen = new
        require(len(seen) == n, "non-strongly-connected incidence")


def internal_bigrams(words):
    out = set()
    for w in words:
        out.update((s, s) for s, m in w if m >= 2)
        out.update((s, t) for (s, _), (t, _) in zip(w, w[1:]))
    return frozenset(out)


def endpoint_image(words, edges):
    # Edge ab connects the right endpoint of a to the left endpoint of b.
    return frozenset((words[a][-1][0], words[b][0][0]) for a, b in edges)


def legal_bigrams(words):
    # Each iteration adds exactly the internal edges and the seam edges;
    # the least fixed point is precisely all bigrams in substitution iterates.
    internal = internal_bigrams(words)
    edges = internal
    while True:
        new = edges | endpoint_image(words, edges)
        if new == edges:
            return edges
        edges = new


def eventual_range(words, legal):
    require(legal == legal_bigrams(words), "incomplete or forged legal bigrams")
    edges = legal
    while True:
        new = endpoint_image(words, edges)
        require(new <= edges, "eventual-range iteration not decreasing")
        if new == edges:
            return edges
        edges = new


def graph_invariants(edges, vertices=None):
    # Terminal and initial endpoint copies stay distinct.
    actual = frozenset({("R", a) for a, _ in edges} |
                       {("L", b) for _, b in edges})
    if vertices is not None:
        require(vertices == actual, "vertex set not equal to incident vertices")
    remaining = set(actual)
    components = 0
    while remaining:
        seen = {min(remaining)}
        while True:
            new = seen | {("L", b) for a, b in edges if ("R", a) in seen} | {
                          ("R", a) for a, b in edges if ("L", b) in seen}
            if new == seen:
                break
            seen = new
        remaining -= seen
        components += 1
    return len(actual), components, len(edges) - len(actual) + components


@dataclass(frozen=True)
class Receipt:
    legal: frozenset
    eventual: frozenset
    vertices: int
    components: int
    cycles: int
    incidence_rank: int

    @property
    def conditional_cohomology_rank(self):
        # Barge–Diamond Theorem 4 (written proof, not certified by oracle).
        # Full incidence rank = dimension of rational direct limit.
        return self.incidence_rank + self.cycles - self.components + 1


def check_graph(words, claimed_legal, claimed_eventual, vertices=None):
    validate_words(words)
    matrix = incidence(words)
    primitive_control(matrix)
    rank = rank_q(matrix)
    require(rank == len(words), "nonsingular incidence required")
    eventual = eventual_range(words, claimed_legal)
    require(eventual == claimed_eventual, "incomplete or forged eventual graph")
    v, c, cycles = graph_invariants(eventual, vertices)
    require(c == 1, "disconnected or empty eventual range")
    return Receipt(claimed_legal, eventual, v, c, cycles, rank)


def edges(*strings):
    return frozenset((int(x[0]), int(x[1])) for x in strings)


def uniform_boundary_case(k):
    """Both branches use exact run tests, with no finite language cap."""
    words = literal(k)
    expected = edges("00", "01", "11", "12", "10", "20", "21")
    result = check_graph(words, expected, edges("10", "11", "20", "21"))
    digits = greedy_digits(k)
    require(digits == ((2, 0, 1, 0, 2) if k == 1 else (k, 2, 2)),
            "canonical greedy digits do not match analytic case")
    beta_words = from_parry_digits(digits)
    check_canonical(k, beta_words)
    # The beta legal closure is recovered independently from the image words.
    beta_legal = legal_bigrams(beta_words)
    beta_eventual = frozenset((i, 0) for i in range(len(beta_words)))
    beta_result = check_graph(beta_words, beta_legal, beta_eventual)
    require(result.conditional_cohomology_rank == 4, "literal rank mismatch")
    require(beta_result.conditional_cohomology_rank == (5 if k == 1 else 3),
            "canonical beta rank mismatch")
    return result, beta_result


def poly_add(a, b):
    out = [0] * max(len(a), len(b))
    for i, c in enumerate(a):
        out[i] += c
    for i, c in enumerate(b):
        out[i] += c
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return tuple(out)


def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return tuple(out)


def determinant_polynomial(matrix):
    n = len(matrix)
    out = (0,)
    for p in permutations(range(n)):
        inv = sum(p[i] > p[j] for i in range(n) for j in range(i + 1, n))
        term = (-1 if inv % 2 else 1,)
        for i in range(n):
            term = poly_mul(term, matrix[i][p[i]])
        out = poly_add(out, term)
    return out


def parametric_words(beta):
    """Words for k=2+n with each run multiplicity represented as b+a*n."""
    if beta:
        return (((0, (2, 1)), (1, (1, 0))),
                ((0, (2, 0)), (2, (1, 0))),
                ((0, (2, 0)),))
    return (((1, (1, 0)),),
            ((0, (1, 0)), (1, (2, 1)), (2, (1, 0))),
            ((0, (2, 0)), (1, (1, 0))))


def parametric_graph_certificate(beta):
    """Symbolic finite support for every n>=0; no sampling of n.

    Replacing each affine run by its constant term preserves both first/last
    letters and whether each run supplies a repeated bigram: every growing
    run has base >=2, and constant runs are exact. Symbolic determinant
    expansion verifies all positive parameters in this cell at once.
    """
    pwords = parametric_words(beta)
    for w in pwords:
        for _, (b, a) in w:
            require(b >= 1 and a >= 0 and (b >= 2 or a == 0),
                    "run support not invariant over n>=0")
    base_words = tuple(tuple((s, b) for s, (b, _) in w) for w in pwords)
    legal = legal_bigrams(base_words)
    er = eventual_range(base_words, legal)
    expected_legal = (edges("00", "01", "02", "10", "20") if beta else
                      edges("00", "01", "10", "11", "12", "20", "21"))
    expected_er = (edges("00", "10", "20") if beta else
                   edges("10", "11", "20", "21"))
    require(legal == expected_legal and er == expected_er, "parametric graph mismatch")
    v, c, cycles = graph_invariants(er)
    require((v, c, cycles) == ((4, 1, 0) if beta else (4, 1, 1)),
            "parametric graph invariants mismatch")
    primitive_control(incidence(base_words))  # all positive supports are invariant
    matrix = tuple(tuple(
        (sum(b for s, (b, _) in w if s == i), sum(a for s, (_, a) in w if s == i))
        for w in pwords) for i in range(len(pwords)))
    det = determinant_polynomial(matrix)
    require(len(det) == 1 and abs(det[0]) == 2, "unexpected symbolic determinant")
    print("SYMBOLIC k=2+n, n>=0", "canonical beta" if beta else "literal",
          "legal=" + format_edges(legal), "ER=" + format_edges(er), "det=" + str(det[0]))


def rejected(label, thunk):
    try:
        thunk()
    except ValueError:
        print("REJECT", label)
        return
    raise ValueError(f"negative control incorrectly accepted: {label}")


def controls():
    words = literal(1)
    legal = legal_bigrams(words)
    eventual = eventual_range(words, legal)
    rejected("illegal edge", lambda: check_graph(words, legal | edges("22"), eventual))
    rejected("missing legal transition", lambda: check_graph(words, legal - edges("00"), eventual))
    rejected("missing eventual transition", lambda: check_graph(words, legal, eventual - edges("11")))
    rejected("extra transient transition", lambda: check_graph(words, legal, eventual | edges("00")))
    rejected("empty carrier", lambda: check_graph(words, legal, frozenset()))
    vertices = frozenset({("R", a) for a, _ in eventual} | {("L", b) for _, b in eventual})
    rejected("spurious isolated endpoint", lambda: check_graph(words, legal, eventual, vertices | {("R", 0)}))
    rejected("omitted incident endpoint", lambda: check_graph(words, legal, eventual, vertices - {("R", 1)}))
    companion = from_parry_digits((1, 2, 2))
    companion_result = check_graph(companion, legal_bigrams(companion), edges("00", "10", "20"))
    require(companion_result.conditional_cohomology_rank == 3,
            "formal same-polynomial companion graph should be rank three")
    rejected("non-greedy three-letter k=1 companion", lambda: check_canonical(1, companion))
    canonical = from_parry_digits(greedy_digits(1))
    rejected("forged k=1 canonical rank-three graph",
             lambda: check_graph(canonical, legal_bigrams(canonical), edges("00", "10", "20")))
    # Independent incidence-rank control distinguishes rank from dimension.
    require(rank_q(((1, 1), (1, 1))) == 1, "singular rank calculation failed")
    # Independent disconnected graph of two edges; no hidden isolated vertices.
    require(graph_invariants(edges("00", "11")) == (4, 2, 0),
            "component calculation failed")
    rejected("nonpositive parameter", lambda: uniform_boundary_case(0))


def format_edges(edgeset):
    return "{" + ",".join(str(a) + str(b) for a, b in sorted(edgeset)) + "}"


def replay():
    parametric_graph_certificate(False)
    parametric_graph_certificate(True)
    # Finite diagnostics are not the proof of the infinite parameter family.
    # At k=1 and k>=2 the possible run lengths 1 / >=2, endpoint maps, and
    # canonical greedy digit patterns are the two proof cases. Large k is
    # included to check that the oracle never expands long literal words.
    for k in (1, 2, 3, 4, 16, 1000000):
        literal_result, beta_result = uniform_boundary_case(k)
        print(f"k={k} greedy={greedy_digits(k)}")
        for label, r in (("literal", literal_result), ("canonical beta", beta_result)):
            print(f"  {label}: legal={format_edges(r.legal)} ER={format_edges(r.eventual)}"
                  f" V={r.vertices} c={r.components} cycles={r.cycles}"
                  f" rank(M)={r.incidence_rank} conditional_H1={r.conditional_cohomology_rank}")
    controls()
    print("PASS finite exact graph inputs; written Barge-Diamond implication remains separate")


if __name__ == "__main__":
    replay()
