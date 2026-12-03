"""Independent bounded calibration oracle; not a theorem or canonical kernel."""
from itertools import product
from math import prod
from collections import Counter


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def words(rank, bound, signed=False):
    letters = tuple(range(1, rank + 1))
    if signed:
        letters += tuple(-a for a in letters)
    for n in range(bound + 1):
        for w in product(letters, repeat=n):
            if not signed or all(a != -b for a, b in zip(w, w[1:])):
                yield w


def inverse(w):
    return tuple(-a for a in reversed(w))


def reduce_word(w):
    stack = []
    for a in w:
        if stack and stack[-1] == -a:
            stack.pop()
        else:
            stack.append(a)
    return tuple(stack)


def runs(w):
    from itertools import groupby
    return [(a, sum(1 if b > 0 else -1 for b in g))
            for a, g in groupby(w, abs)]


def matrix(w, labels, modulus=None):
    # Independent column recurrence for right multiplication by I +/- 2N.
    n = len(labels) + 1
    M = [[int(i == j) for j in range(n)] for i in range(n)]
    for a in w:
        for j in range(1, n):
            if labels[j-1] == abs(a):
                for i in range(n):
                    M[i][j] += (2 if a > 0 else -2) * M[i][j-1]
                    if modulus:
                        M[i][j] %= modulus
    return M


def magnus(w, target):
    # Coefficient by independent enumeration of all allocations of degree
    # across signed letters (positive: 0 or 1; negative: geometric series).
    from functools import lru_cache
    @lru_cache(None)
    def rec(i, j):
        if i == len(w):
            return int(j == len(target))
        a = w[i]
        result = rec(i+1, j)
        for t in range(1, len(target)-j+1):
            if target[j+t-1] != abs(a) or (a > 0 and t > 1):
                break
            result += (-1 if a < 0 and t % 2 else 1) * rec(i+1, j+t)
        return result
    return rec(0, 0)


def depth_ok(M, d):
    return all((x-int(i == j)) % (2**d) == 0
               for i, row in enumerate(M) for j, x in enumerate(row))


def substitute(w, images):
    return tuple(b for a in w for b in (images[abs(a)-1] if a > 0 else inverse(images[abs(a)-1])))


def loop(rect):
    a,b,c,d = rect
    return reduce_word(a + inverse(c) + d + inverse(b))


def factor(rect):
    # Independent brute search over the cut in u00, with derived other cuts.
    a,b,c,d = rect
    for k in range(len(a)+1):
        p,q = a[:k],a[k:]
        if b[:k] != p or len(b) < k or len(c) < len(q):
            continue
        t = len(c)-len(q)
        if c[t:] == q and c[:t]+b[k:] == d:
            return p,c[:t],q,b[k:]
    return None


def pad(rect, pads):
    return tuple(pads[i]+rect[2*i+j]+pads[2+j] for i in range(2) for j in range(2))


def main():
    count = Counter()
    for w in words(3,5,True):
        if not w: continue
        r = runs(w); labels = tuple(a for a,e in r)
        expected = prod(e for a,e in r)
        top = matrix(w,labels)[0][-1]
        require(top == 2**len(r)*expected != 0, 'matrix detector')
        require(magnus(w,labels) == expected, 'Magnus coefficient')
        m = abs(top).bit_length()
        require(matrix(w,labels,2**m)[0][-1] != 0, 'separating modulus')
        count['ternary_matrix_magnus'] += 1
    images = [w for w in words(2,4) if len(w) in (2,4) and all(w.count(a)%2==0 for a in (1,2))]
    count['even_morphisms'] = len(images)**2
    for s in product(images,repeat=2):
        for w in words(2,3,True):
            if not w: continue
            count['binary_contraction_cases'] += 1
            r = runs(w); labels = tuple(a for a,e in r)
            m = abs(matrix(w,labels)[0][-1]).bit_length()
            modulus = 2**m
            require(matrix(w,labels,modulus)[0][-1] != 0, 'initial separation')
            # Directly inflate the signed word and both letters; unlike the
            # canonical proposal this does not refresh full generator matrices.
            x, g, h = w, (1,), (2,)
            for d in range(2,m+1):
                x,g,h = (substitute(y,s) for y in (x,g,h))
                require(all(depth_ok(matrix(y,labels,modulus),d) for y in (x,g,h)), 'contraction')
                count['depth_refreshes'] += 1
            require(depth_ok(matrix(x,labels,modulus),m), 'eventual kill')
    tiny = list(words(2,1))
    for rect in product(words(2,3),repeat=4):
        count['rectangles'] += 1
        identity = not loop(rect)
        f = factor(rect)
        require(identity == (f is not None), 'literal factorization iff loop')
        if identity:
            count['identity_loops'] += 1
            choices = product(tiny,repeat=4)
        else:
            choices = [((1,),(),(2,),(1,))]
        for pads in choices:
            p = pad(rect,pads)
            require(loop(p) == reduce_word(pads[0]+loop(rect)+inverse(pads[0])), 'padding conjugacy')
            require((factor(p) is not None) == identity, 'padded factorization')
            if identity:
                count['identity_padding_assignments'] += 1
                p0,p1,q0,q1 = f
                # Explicit common-factor witness transported by pads.
                require(p == (pads[0]+p0+q0+pads[2],pads[0]+p0+q1+pads[3],pads[1]+p1+q0+pads[2],pads[1]+p1+q1+pads[3]), 'transported witness')
            else:
                count['nonidentity_padding_controls'] += 1
    # Period doubling 1->12, 2->11 has odd letter multiplicity in image 1.
    require(not depth_ok(matrix((1,2),(1,),4),2), 'odd-count refusal')
    require(matrix((1,),(1,),2)[0][-1] == 0, 'small modulus collision')
    comm = (1,2,-1,-2)
    require(all(comm.count(a)==comm.count(-a) for a in (1,2)), 'abelian zero')
    require(magnus(comm,(1,2)) == 1 and matrix(comm,(1,2,1,2))[0][-1] == 16, 'commutator detector')
    # Finite signed-cut arithmetic only: expanding left/right endpoints and
    # preserving a zero cut. Not a tiling realization test.
    for z in (-3,0,3):
        p,q=(4,5),(6,7)
        l,r=tuple(z-a for a in p),tuple(z+b for b in q)
        require(all(l[i]+p[i]+q[j]==r[j] for i in range(2) for j in range(2)), 'cut equality')
        end=2**4*z
        require((end < -32 if z<0 else end > 32 if z>0 else end==0), 'cut signs')
    count['negative_control_groups'] = 4
    for k,v in count.items(): print(k,v)
    return count


if __name__ == '__main__':
    main()
