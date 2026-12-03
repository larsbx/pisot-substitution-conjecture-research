"""Independent bounded calibration of literal compression (not a production kernel).
Enumerate ALL signed ternary words through length 5, including unreduced ones.
Independently enumerate every contiguous partition to check run uniqueness.
Compare actual matrix inverses and literal products with the run factors.
"""
from itertools import product
from math import prod
from check_signed_runs import eye, add, mul, shift, geometric_inverse, evaluate, need

ALPHABET = (-3, -2, -1, 1, 2, 3)


def compressed(w):
    """Right-to-left recursion mirroring the proposed Lean definition."""
    out = []
    for a in reversed(w):
        if out and out[0][0] == a:
            out[0] = (a, out[0][1] + 1)
        else:
            out.insert(0, (a, 1))
    return tuple(out)


def admissible(rs):
    return all(abs(a) != abs(b) for (a, _), (b, _) in zip(rs, rs[1:]))


def partitions(w):
    """Every contiguous nonempty-block partition, with an explicit empty case."""
    if not w:
        yield ()
        return
    for mask in range(1 << (len(w) - 1)):
        start = 0
        blocks = []
        for i in range(1, len(w)):
            if mask & (1 << (i - 1)):
                blocks.append(w[start:i])
                start = i
        blocks.append(w[start:])
        yield tuple(blocks)


def main():
    total = accepted = rejected = partition_checks = unit_checks = bindings = 0
    signed_runs = nonzero = negative_runs = 0
    for length in range(6):
        for w in product(ALPHABET, repeat=length):
            total += 1
            rs = compressed(w)
            need(tuple(a for a, k in rs for _ in range(k)) == w, 'reconstruction')
            reduced = all(a != -b for a,b in zip(w,w[1:]))
            need(admissible(rs) == reduced, 'reducedness equivalence')
            witnesses = []
            for blocks in partitions(w):
                partition_checks += 1
                if all(all(a == block[0] for a in block) for block in blocks):
                    candidate = tuple((b[0],len(b)) for b in blocks)
                    if admissible(candidate):
                        witnesses.append(candidate)
            if not reduced:
                rejected += 1
                need(not witnesses, 'unreduced word has no admissible run partition')
                continue
            accepted += 1
            need(witnesses == [rs], 'unique admissible partition')
            if not w:
                need(rs == (), 'empty runs')
                continue
            target = [abs(a) for a,k in rs]
            n = len(target)+1
            for a in (1,2,3):
                x = shift(target,a)
                pos = add(eye(n),x)
                neg = geometric_inverse(x)
                need(neg == add(eye(n),x,-1), 'linear inverse')
                need(mul(pos,neg) == eye(n) and mul(neg,pos) == eye(n), 'two sided units')
                unit_checks += 1
            out = eye(n)
            weights = []
            for a,k in rs:
                e = k if a>0 else -k
                weights.append(e)
                signed_runs += 1
                negative_runs += a<0
                out = mul(out,add(eye(n),shift(target,abs(a)),e))
            literal = evaluate(w,target)
            need(literal == out, 'literal ordered evaluation')
            bindings += 1
            need(literal[0][-1] == prod(weights) != 0, 'separating corner')
            nonzero += 1
    # Explicit refusals for non-reduced inputs, empty word, noncommutativity.
    need(not admissible(compressed((1,-1))), 'inverse cancellation')
    need(not admissible(compressed((1,1,-1))), 'mixed sign within label block')
    need(evaluate((1,-1),[1]) == eye(2), 'cancellation unit')
    need(compressed(()) == (), 'empty')
    need(evaluate((1,2),[1,2]) != evaluate((2,1),[1,2]), 'ordered product')
    print('all_words',total)
    print('reduced_including_empty',accepted)
    print('unreduced_refused',rejected)
    print('contiguous_partitions',partition_checks)
    print('two_sided_unit_checks',unit_checks)
    print('nonempty_literal_bindings',bindings)
    print('signed_runs',signed_runs)
    print('negative_runs',negative_runs)
    print('nonzero_corner_checks',nonzero)
    print('negative_control_groups',5)

if __name__ == '__main__':
    main()
