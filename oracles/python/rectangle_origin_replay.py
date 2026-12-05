"""Independent integer-cell oracle for the Mojo rectangle-origin calibration.

Unlike the native prefix scanner, enumerate every common boundary for the
factorization. Cells are represented as a map from each integer tick to a
whole labelled tile. This is bounded geometry evidence, not a hull search.
"""
from dataclasses import dataclass
from itertools import permutations, product
from math import lcm


@dataclass
class Patch:
    tiles: tuple
    end: int

    @classmethod
    def placed(cls, word, start, lengths):
        tiles = []
        for a in word:
            if a not in (1, 2, 3) or not 1 <= lengths[a - 1] <= 3:
                raise ValueError("invalid label/length")
            stop = start + lengths[a - 1]
            tiles.append((start, stop, a))
            start = stop
        return cls(tuple(tiles), start)

    @property
    def start(self):
        return self.tiles[0][0]

    def cells(self):
        cells = {}
        for a, b, c in self.tiles:
            for x in range(a, b):
                assert x not in cells
                cells[x] = (a, b, c)
        return cells

    def vertices(self):
        return {a for a, _, _ in self.tiles} | {self.end}

    def between(self, a, b):
        if a > b or not {a, b} <= self.vertices():
            raise ValueError("nonvertex or reversed extraction")
        return tuple(c for lo, hi, c in self.tiles if a <= lo and hi <= b)


def seam(a, b, lengths):
    return Patch.placed((a,) * 40 + (b,) * 40, -40 * lengths[a - 1], lengths)


def defect(a):
    return Patch.placed((3,) * 40 + (a,) + (3,) * 40, -81, (2, 2, 2))


def image(w, sigma, n):
    for _ in range(n):
        w = tuple(c for a in w for c in sigma[a - 1])
    return w


def span(w, lens):
    return sum(lens[a - 1] for a in w)


def window(p, q, a, b):
    if not max(p.start, q.start) <= a <= b <= min(p.end, q.end):
        raise ValueError("out of common window")
    x, y = p.cells(), q.cells()
    return all(x[t] == y[t] for t in range(a, b))


def left(p, q, z):
    return window(p, q, max(p.start, q.start), z)


def right(p, q, z):
    return window(p, q, z, min(p.end, q.end))


def rays(t, z):
    return (all(left(t[2*i], t[2*i+1], z) for i in range(2))
            and all(right(t[j], t[2+j], z) for j in range(2)))


def fixed_window(p, sigma, lengths, beta, n):
    d = beta**n
    out = []
    for a, b, c in p.tiles:
        child = Patch.placed(image((c,), sigma, n), d*a, lengths)
        assert child.end == d*b
        out.extend(child.tiles)
    enlarged = Patch(tuple(out), d*p.end)
    assert window(p, enlarged, p.start, p.end)


def boundaries(t, left_thresholds, right_thresholds):
    a, b = [], []
    for i, y in enumerate(left_thresholds):
        p, q = t[2*i:2*i+2]
        assert left(p, q, y)
        # Independently read the tile's start from the coordinate dictionary.
        x = p.cells()[min(y, 0)-1][0]
        assert x < 0 and x in q.vertices() and left(p, q, x)
        a.append(x)
    for j, y in enumerate(right_thresholds):
        p, q = t[j], t[j+2]
        assert right(p, q, y)
        x = p.cells()[max(y, 0)+1][1]
        assert x > 0 and x in q.vertices() and right(p, q, x)
        b.append(x)
    return a, b


def extract(t, a, b, sigma, lens, beta, n):
    d = beta**n
    cells = {}
    for i, j in product(range(2), repeat=2):
        p = t[2*i+j]
        assert a[i] < 0 < b[j]
        w = p.between(a[i], b[j])
        l = p.between(d*a[i], a[i])
        r = p.between(b[j], d*b[j])
        assert d*a[i] + span(l, lens) == a[i]
        assert a[i] + span(w, lens) == b[j]
        assert b[j] + span(r, lens) == d*b[j]
        assert image(w, sigma, n) == l+w+r == p.between(d*a[i], d*b[j])
        cells[i, j] = l, w, r
    assert all(cells[i, 0][0] == cells[i, 1][0] for i in range(2))
    assert all(cells[0, j][2] == cells[1, j][2] for j in range(2))
    return cells


def factor_cuts(t, a, b):
    """Enumerate all feasible geometric boundaries, not just a chosen prefix."""
    cuts = set.intersection(*(p.vertices() for p in t))
    return [
        z for z in sorted(cuts)
        if max(a) <= z <= min(b)
        and all(t[2*i].between(a[i], z) == t[2*i+1].between(a[i], z) for i in range(2))
        and all(t[j].between(z, b[j]) == t[2+j].between(z, b[j]) for j in range(2))
    ]


def positive_common_period(periods):
    if len(periods) != 4 or any(not 1 <= s <= 4 for s in periods):
        raise ValueError("period domain")
    return lcm(*periods)


def replay():
    periods = 0
    for p in product(range(1, 5), repeat=4):
        n = positive_common_period(p)
        assert n > 0 and all(n % s == 0 for s in p)
        periods += 1
    try:
        positive_common_period((0, 1, 2, 3))
    except ValueError:
        pass
    else:
        raise AssertionError("zero period accepted")

    lens = (1, 2, 3)
    sigma = ((1, 1), (2, 2), (3, 3))
    fixed = 0
    for a, b, n in product(range(1, 4), repeat=3):
        fixed_window(seam(a, b, lens), sigma, lens, 2, n)
        fixed += 1

    rects = probes = 0
    for rows, cols in product(permutations(range(1, 4), 2), repeat=2):
        t = [seam(a, b, lens) for a, b in product(rows, cols)]
        for l0, l1, r0, r1 in product((0, 2), repeat=4):
            a, b = boundaries(t, (-l0, -l1), (r0, r1))
            for n in (1, 2, 3):
                packet = extract(t, a, b, sigma, lens, 2, n)
                assert factor_cuts(t, a, b) == [0]
                for z in range(-3, 4):
                    assert rays(t, z) == (z == 0)
                    probes += 1
                assert t[0].between(a[0], a[0]) == ()
                _, w, r = packet[0, 0]
                assert image(w, sigma, n) != packet[1, 0][0] + w + r
                rects += 1

    same_cols = [seam(a, b, lens) for a, b in ((1, 2), (1, 2), (3, 2), (3, 2))]
    ac, bc = boundaries(same_cols, (0, 0), (0, 0))
    extract(same_cols, ac, bc, sigma, lens, 2, 1)
    assert bc[0] == bc[1] and {0, bc[0]} <= set(factor_cuts(same_cols, ac, bc))
    assert rays(same_cols, bc[0]) and rays(same_cols, 0)

    t = [defect(a) for a in (1, 2, 2, 1)]
    lens2 = (2, 2, 2)
    sigma2 = ((3, 1, 3), (3, 2, 3), (3, 3, 3))
    for p in t[:2]:
        fixed_window(p, sigma2, lens2, 3, 1)
    a, b = boundaries(t, (-1, -1), (1, 1))
    extract(t, a, b, sigma2, lens2, 3, 1)
    assert factor_cuts(t, a, b) == []
    core = extract(t, (-1, -1), (1, 1), sigma2, lens2, 3, 1)
    assert all(core[i, 0][1][0] != core[i, 1][1][0] for i in range(2))
    assert all(core[0, j][1][-1] != core[1, j][1][-1] for j in range(2))
    assert factor_cuts(t, (-1, -1), (1, 1)) == []
    assert 0 not in t[0].vertices() and not rays(t, 0)
    try:
        t[0].between(0, 1)
    except ValueError:
        pass
    else:
        raise AssertionError("interior endpoint accepted")

    same_rows = [t[0], t[1], t[0], t[1]]
    extract(same_rows, (-1, -1), (1, 1), sigma2, lens2, 3, 1)
    assert factor_cuts(same_rows, (-1, -1), (1, 1)) == [-1]
    assert rays(same_rows, -1) and rays(same_rows, -3)

    print("COMMON_POSITIVE_PERIODS", periods)
    print("FIXED_WINDOW_CONTROLS", fixed)
    print("FACTORED_RECTANGLES", rects)
    print("PADDED_CELLS", rects * 4)
    print("SEPARATOR_PROBES", probes)
    print("EMPTY_SPANS", rects)
    print("SWAPPED_PAD_REFUSALS", rects)
    print("REDUCIBLE_NONUNIT_BRANCH_CONTROL", 1)
    print("ZERO_PERIOD_AND_INTERIOR_VERTEX_REFUSALS", 2)
    print("EMPTY_FACTOR_AND_DISTINCTNESS_CONTROLS", 2)


if __name__ == "__main__":
    replay()
