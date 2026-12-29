"""Independent exact controls for the degree-three sign rigidity.

Integer arithmetic only; no randomness; a stated, exhausted budget.  This checks the
abstract mechanism of `le_of_pos` / `eq_zero_of_nonneg` on child multigraphs, not
any strict system (there is none over a primitive irreducible Pisot substitution in
the imported stationary theory, and none is constructed here).

1. Exhaustive: every strongly connected child multigraph on n <= 3 states with entries
   0..2 and constant row sum r (so the length L = 1 is r-harmonic) has no nonzero
   nonnegative integral vector f <= 3 with A f = d f for an integer |d| < r.
2. Sharpness: L = 1 is a positive r-harmonic vector, so d < r cannot be weakened.
3. Connectivity is needed: a reducible graph carries a one-signed nonzero solution
   with d < r.
4. Swap antisymmetry is needed: a graph connected up to swap carries a one-signed
   nonzero solution with d < r that is not antisymmetric.
"""
from itertools import product


def strongly_connected(a):
    n = len(a)
    for s in range(n):
        seen, stack = set(), [s]
        while stack:
            i = stack.pop()
            for j in range(n):
                if a[i][j] and j not in seen:
                    seen.add(j)
                    stack.append(j)
        if len(seen) != n:
            return False
    return True


def apply(a, f):
    return [sum(a[i][j] * f[j] for j in range(len(f))) for i in range(len(a))]


def exhaustive(max_states=3, max_entry=2, max_value=3):
    graphs = solutions = 0
    for n in range(1, max_states + 1):
        for flat in product(range(max_entry + 1), repeat=n * n):
            a = [list(flat[i * n:(i + 1) * n]) for i in range(n)]
            sums = {sum(row) for row in a}
            if len(sums) != 1 or not strongly_connected(a):
                continue
            r = sums.pop()
            graphs += 1
            for f in product(range(max_value + 1), repeat=n):
                if not any(f):
                    continue
                af = apply(a, list(f))
                for d in range(-r + 1, r):
                    if af == [d * x for x in f]:
                        solutions += 1
    return graphs, solutions


def main():
    graphs, solutions = exhaustive()
    assert graphs > 0
    assert solutions == 0, solutions
    print(f"EXHAUSTIVE_GRAPHS {graphs} ONE_SIGNED_SOLUTIONS_BELOW_PERRON {solutions}")
    print("BUDGET states<=3 entries<=2 values<=3 EXHAUSTED")

    a = [[1, 1], [1, 1]]
    assert apply(a, [1, 1]) == [2, 2]
    print("SHARP_AT_PERRON_OK")

    reducible = [[1, 1], [0, 2]]
    assert not strongly_connected(reducible)
    assert apply(reducible, [1, 0]) == [1, 0]
    print("CONNECTIVITY_NEEDED_OK")

    # States T, T' = T.swap, U; child lists T:[T,U], T':[T',U], U:[U,T'].  Every state
    # reaches every other or its swap, the row sums are 2, and f = (1, 0, 0) is a
    # one-signed solution at d = 1 < 2.  It violates f(T') = -f(T): without swap
    # antisymmetry, connectivity up to swap does not force vanishing.
    up_to_swap = [[1, 0, 1], [0, 1, 1], [0, 1, 1]]
    f = [1, 0, 0]
    assert {sum(row) for row in up_to_swap} == {2}
    assert apply(up_to_swap, f) == [1 * x for x in f]
    assert f[1] != -f[0]
    print("SWAP_ANTISYMMETRY_NEEDED_OK")
    print("INDEPENDENT_CONTROLS_OK")


if __name__ == "__main__":
    main()
