#!/usr/bin/env python3
"""Independent exact finite controls, not a proof or PIP/PSC census.

The geometry is calibrated using rational positive lengths at exact expansion.
The sweep refines two interval partitions, rather than trusting a row table,
its child counts, or an external reverse-reachability implementation. Keep
the ordered occurrence addresses and all three integer residual coordinates.
The rational-length fixtures are necessarily dependent; their physical
diagonals and native integral diagonals must not be conflated.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product

ALPHABET = range(3)
ZERO = (0, 0, 0)


def require(test, reason):
    if not test:
        raise ValueError(reason)


def plus(u, v):
    return tuple(a + b for a, b in zip(u, v))


def minus(u, v):
    return tuple(a - b for a, b in zip(u, v))


def counts(w):
    return tuple(w.count(a) for a in ALPHABET)


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def inflate(s, w):
    return tuple(a for x in w for a in s[x])


def act(s, delta):
    return tuple(sum(delta[a] * s[a].count(b) for a in ALPHABET)
                 for b in ALPHABET)


def balanced_blocks(u, v):
    require(counts(u) == counts(v), "unbalanced tracks")
    cuts = [i for i in range(len(u) + 1) if counts(u[:i]) == counts(v[:i])]
    return [(lo, hi, u[lo:hi], v[lo:hi]) for lo, hi in zip(cuts, cuts[1:])]


def starts(w, lengths, origin=Q(0)):
    out = [Q(origin)]
    for a in w:
        out.append(out[-1] + lengths[a])
    return out


def overlay(u, v, lengths, x=Q(0), y=Q(0)):
    """Two independent prefix partitions; intersect consecutive cells."""
    a, b = starts(u, lengths, x), starts(v, lengths, y)
    i = j = 0
    while i < len(u) and j < len(v):
        left, right = max(a[i], b[j]), min(a[i+1], b[j+1])
        if left < right:
            yield i, j, right-left, b[j]-a[i]
        ai, bj = a[i+1], b[j+1]
        i += ai <= bj
        j += bj <= ai


def word_occurrences(u, v, lengths):
    """Origin-aligned words; index every positive intersection, not a set."""
    out = []
    for i, j, h, shift in overlay(u, v, lengths):
        p = (u[i], v[j], minus(counts(u[:i]), counts(v[:j])))
        assert shift == -dot(lengths, p[2])
        out.append((i, j, p, h))
    return out


def integral_diagonal(p):
    return p[0] == p[1] and p[2] == ZERO


def physical_diagonal(p, lengths):
    return p[0] == p[1] and dot(lengths, p[2]) == 0


def mass(p, lengths):
    a, b, delta = p
    shift = -dot(lengths, delta)
    return max(Q(0), min(lengths[a], shift+lengths[b])-max(Q(0), shift))


def children(s, lengths, beta, p):
    a, b, delta = p
    require(mass(p, lengths) > 0, "boundary/nonoverlap source")
    u, v = s[a], s[b]
    out = []
    for i, j, h, shift in overlay(u, v, lengths, Q(0), -beta * dot(lengths, delta)):
        q = (u[i], v[j], plus(act(s, delta), minus(counts(u[:i]), counts(v[:j]))))
        assert shift == -dot(lengths, q[2])
        assert h == mass(q, lengths)
        out.append((i, j, q, h))
    assert sum(h for _, _, _, h in out) == beta * mass(p, lengths)
    return out


def geometry(s, lengths, beta):
    require(beta > 1 and all(x > 0 for x in lengths), "nonpositive geometry")
    require(all(sum(lengths[b] for b in s[a]) == beta*lengths[a] for a in ALPHABET),
            "wrong length inflation")


def localize(u, v, lengths):
    rows = word_occurrences(u, v, lengths)
    local_rows = []
    for lo, hi, ub, vb in balanced_blocks(u, v):
        for i, j, p, h in word_occurrences(ub, vb, lengths):
            assert p[2] == minus(counts(u[:lo+i]), counts(v[:lo+j]))
            local_rows.append((lo+i, lo+j, p, h))
    assert rows == local_rows
    return len(rows)


def transport(s, lengths, beta, u, v):
    geometry(s, lengths, beta)
    parent = word_occurrences(u, v, lengths)
    fu, fv = inflate(s, u), inflate(s, v)
    aoffs = [sum(len(s[a]) for a in u[:i]) for i in range(len(u)+1)]
    boffs = [sum(len(s[b]) for b in v[:j]) for j in range(len(v)+1)]
    from_parents = []
    for a, b, p, h in parent:
        r = children(s, lengths, beta, p)
        assert sum(ch for _, _, _, ch in r) == beta*h
        from_parents.extend((aoffs[a]+i, boffs[b]+j, q, ch)
                            for i, j, q, ch in r)
    actual = word_occurrences(fu, fv, lengths)
    # Sorting retains every repeated packet/target occurrence.
    assert sorted(from_parents) == sorted(actual)
    return len(parent), len(actual)


def closure(seed, row, cap=256):
    """Finite certificate extraction with an explicit cap refusal."""
    reached, todo = set(), set(seed)
    while todo:
        require(len(reached) < cap, "finite closure not established")
        p = todo.pop()
        if p in reached:
            continue
        reached.add(p)
        todo.update(q for q in row(p) if q not in reached)
    return reached


def strict_carrier(s, lengths, beta, pairs):
    geometry(s, lengths, beta)
    C = set(pairs)
    require(bool(C), "empty strict carrier")
    for u, v in C:
        require(u != v and len(balanced_blocks(u, v)) == 1, "not a strict block")
        require(all((a, b) in C for _, _, a, b in balanced_blocks(inflate(s,u),inflate(s,v))),
                "missing literal child block")
    packets = {p for u, v in C for _, _, p, _ in word_occurrences(u, v, lengths)}
    require(packets and not any(integral_diagonal(p) for p in packets),
            "non-strict packet")
    require(all(q in packets for p in packets for _, _, q, _ in children(s,lengths,beta,p)),
            "missing positive literal packet child")
    return packets


def replay_carrier(s, lengths, beta, support, proposed):
    """Independent exact row check including ordered multiplicity."""
    for p in support:
        actual = children(s,lengths,beta,p)
        require(Counter(proposed[p]) == Counter(actual), "forged/missing ordered occurrence")
        require(all(q in support or integral_diagonal(q) for _, _, q, _ in actual),
                "incomplete positive strict support")


def reject(f, reason):
    try:
        f()
    except ValueError as exc:
        assert reason in str(exc), (reason, exc)
        print("REJECT", reason)
    else:
        raise AssertionError("unexpected acceptance: "+reason)


def word_census():
    geoms = [(Q(1),Q(1),Q(1)),(Q(1),Q(2),Q(3)),
             (Q(1,2),Q(1),Q(3,2)),(Q(2),Q(3),Q(5))]
    models = [
        (((0,1),(1,2),(0,1)), geoms[0], Q(2)),
        (((0,1),(0,0),(2,2)), geoms[0], Q(2)),
        (((1,),(0,2),(1,0,2)), geoms[1], Q(2)),
        (((1,),(2,0),(2,1,0)), geoms[2], Q(2)),
        (((0,0),(1,1),(2,2)), geoms[3], Q(2)),
    ]
    word_pairs = overlays = parent_marks = child_marks = 0
    for n in range(1,5):
        groups = {}
        for w in product(ALPHABET,repeat=n):
            groups.setdefault(counts(w),[]).append(w)
        for group in groups.values():
            for u in group:
                for v in group:
                    word_pairs += 1
                    for lengths in geoms:
                        overlays += localize(u,v,lengths)
                    for s,lengths,beta in models:
                        p,c = transport(s,lengths,beta,u,v)
                        parent_marks += p
                        child_marks += c
    print("BALANCED_PAIRS",word_pairs,"LOCALIZED_POSITIVE_OCCURRENCES",overlays)
    print("AFFINE_TRANSPORT",parent_marks,"parents;",child_marks,"ordered child occurrences")


def physical_graph(s, lengths, beta, seeds):
    """Physical calibration only: deliberately collapse integral residuals
    by dot product; never use output as native lattice evidence."""
    def rows(p):
        a,b,t = p
        return [(i,j,(s[a][i],s[b][j],shift),h)
                for i,j,h,shift in overlay(s[a],s[b],lengths,Q(0),beta*t)]
    reached = closure(seeds,lambda p:(q for _,_,q,_ in rows(p)))
    strict = {p for p in reached if not(p[0]==p[1] and p[2]==0)}
    diag = reached - strict
    tab = {p:rows(p) for p in strict}
    h = {p:sum(x for _,_,_,x in row)/beta for p,row in tab.items()}
    assert all(x>0 for x in h.values())
    hit = set(diag)
    rounds = 0
    while True:
        expanded = hit | {p for p,row in tab.items() if any(q in hit for _,_,q,_ in row)}
        if expanded == hit:
            break
        hit = expanded
        rounds += 1
    v = dict(h)
    for _ in range(max(len(strict),1)):
        v = {p:sum((v[q] for _,_,q,_ in row if q in strict),Q(0))/beta for p,row in tab.items()}
    assert all((v[p] < h[p]) == (p in hit) for p in strict)
    bad = strict-hit
    assert all(q in bad for p in bad for _,_,q,_ in tab[p])
    assert all(v[p] == h[p] for p in bad)
    if strict and not bad:
        q = (1+max(v[p]/h[p] for p in strict))/2
        assert 0 < q < 1 and all(v[p]<=q*h[p] for p in strict)
    if not strict:
        assert not bad and not v
    return len(strict), not bad, rounds


def graph_census():
    words = list(product(ALPHABET,repeat=2))
    lengths,beta = (Q(1),)*3,Q(2)
    total = good = bad = vertices = maxdepth = 0
    for s in product(words,repeat=3):
        geometry(s,lengths,beta)
        for a in ALPHABET:
            for b in range(a):
                seed = [(a,b,Q(0)),(b,a,Q(0))]
                n, productive, depth = physical_graph(s,lengths,beta,seed)
                total += 1
                good += productive
                bad += not productive
                vertices += n
                maxdepth = max(maxdepth,depth)
    print("PHYSICAL_ONLY_CENSUS", total,"swap graphs;",vertices,"strict states across graphs")
    print("PRODUCTIVE",good,"NONPRODUCTIVE",bad,"MAX_FIRST_HIT",maxdepth)


def variable_geometry_census():
    lengths,beta = (Q(1),Q(2),Q(3)),Q(2)
    images={a:[w for n in range(1, int(beta*lengths[a])+1)
              for w in product(ALPHABET,repeat=n)
              if sum(lengths[b] for b in w)==beta*lengths[a]]
            for a in ALPHABET}
    total=good=bad=vertices=maxdepth=nonzero_seed=0
    for s in product(*(images[a] for a in ALPHABET)):
        geometry(s,lengths,beta)
        for a in ALPHABET:
            for b in range(a):
                seed = [(x,y,-dot(lengths,r)) for _,_,(x,y,r),_
                        in word_occurrences((a,b),(b,a),lengths)]
                nonzero_seed+=any(t!=0 for _,_,t in seed)
                n, productive, depth=physical_graph(s,lengths,beta,seed)
                total+=1
                good+=productive
                bad+=not productive
                vertices+=n
                maxdepth=max(maxdepth,depth)
    assert nonzero_seed>0
    print("VARIABLE_LENGTH_PHYSICAL_ONLY",total,"swap graphs;",vertices,"strict states across graphs")
    print("PRODUCTIVE",good,"NONPRODUCTIVE",bad,"MAX_FIRST_HIT",maxdepth,
          "NONZERO_SHIFT_SEEDS",nonzero_seed)


def adjacent_chain(u,v):
    """Construct a finite permutation chain by moving the next target
    occurrence leftward. Each pair reports the raw-word swap position."""
    require(counts(u)==counts(v),"unbalanced permutation chain")
    w=list(u)
    for k,a in enumerate(v):
        j=w.index(a,k)
        while j>k:
            assert w[j]!=w[j-1]
            before=tuple(w)
            w[j-1],w[j]=w[j],w[j-1]
            yield before,tuple(w),j-1
            j-=1
    assert tuple(w)==v


def power(s,w,k):
    for _ in range(k): w=inflate(s,w)
    return w


def tags(w,l):
    r={(a,x) for a,x in zip(w,starts(w,l))}
    assert len(r)==len(w)
    return r


def edit(u,v,l):
    a,b=tags(u,l),tags(v,l)
    require(len(a)==len(b),"unequal tagged lengths")
    n=len(a-b)
    assert n==len(b-a) and 2*n==len(a^b)
    return n


def permutation_census():
    models=[
        (((0,1),(1,2),(0,1)),(Q(1),)*3),
        (((1,),(0,2),(1,0,2)),(Q(1),Q(2),Q(3)))]
    cases=steps=triangles=context_nonempty=0
    # Exact orientation: every adjacent swap of unequal letters is tested
    # in its actual prefix/suffix context at each inflation depth.
    for n in range(1,5):
        groups={}
        for w in product(ALPHABET,repeat=n):
            groups.setdefault(counts(w),[]).append(w)
        for g in groups.values():
            for u in g:
                for v in g:
                    chain=list(adjacent_chain(u,v))
                    for s,l in models:
                        for k in range(3):
                            a0=power(s,u,k)
                            target=power(s,v,k)
                            total=0
                            cases+=1
                            for a,b,i in chain:
                                assert a[:i]==b[:i] and a[i+2:]==b[i+2:]
                                assert a[i:i+2]==b[i:i+2][::-1]
                                aa,bb=power(s,a,k),power(s,b,k)
                                cost=edit(aa,bb,l)
                                local=edit(power(s,a[i:i+2],k),
                                           power(s,b[i:i+2],k),l)
                                assert cost==local
                                # Use direct distance from original to
                                # intermediate states, not an assumed metric.
                                assert edit(a0,bb,l)<=edit(a0,aa,l)+cost
                                triangles+=1
                                total+=cost
                                steps+=1
                                context_nonempty+=bool(a[:i] and a[i+2:])
                            assert edit(a0,target,l)<=total
    assert context_nonempty>0
    print("PERMUTATION_CHAINS",cases,"inflated balanced comparisons;",
          steps,"adjacent context equalities;",triangles,"triangle controls;",
          context_nonempty,"with both contexts nonempty")
    reject(lambda: list(adjacent_chain((0,1),(0,2))),"unbalanced permutation chain")


def controls():
    lengths,beta = (Q(1),)*3,Q(2)
    boundary_hit=(0,1,ZERO)
    assert dot(lengths,boundary_hit[2]) == 0 and not integral_diagonal(boundary_hit)
    reject(lambda: children(((0,0),(1,1),(2,2)),lengths,beta,(0,1,(1,0,0))),
           "boundary/nonoverlap source")

    u,v = (0,2,1),(1,2,0)
    assert len(balanced_blocks(u,v)) == 1 and u!=v
    row = word_occurrences(u,v,lengths)
    p = next(p for i,j,p,_ in row if i==j==1)
    assert p==(2,2,(1,-1,0)) and physical_diagonal(p,lengths) and not integral_diagonal(p)
    print("CONTROL dependent lengths: 021/120 has physical but not integral diagonal")

    # Actual finite strict C4 system disjoint from a productive seed of the
    # very same primitive but constant-length/non-Pisot substitution.
    s = ((0,1),(1,2),(0,1))
    reached_letters = [{a} for a in ALPHABET]
    for _ in range(3):
        reached_letters = [{c for b in rs for c in s[b]} for rs in reached_letters]
    assert reached_letters == [set(ALPHABET)]*3
    C = {((1,0),(0,1)),((1,2,0,1),(0,1,1,2)),((0,1,1,2),(1,2,0,1))}
    cp = strict_carrier(s,lengths,beta,C)
    T=(0,2),(2,0)
    initial={p for _,_,p,_ in word_occurrences(*T,lengths)}
    seeds=closure(initial,lambda p:(q for _,_,q,_ in children(s,lengths,beta,p)))
    assert cp.isdisjoint(seeds)
    assert inflate(s,T[0])==inflate(s,T[1])
    assert all(integral_diagonal(q) for p in initial for _,_,q,_ in children(s,lengths,beta,p))
    print("CONTROL primitive non-PIP: productive seed disjoint from literal closed strict carrier:",
          len(seeds),"seed packets;",len(cp),"strict packets")
    reject(lambda: strict_carrier(s,lengths,beta,[]),"empty strict carrier")
    reject(lambda: strict_carrier(s,lengths,beta,[((1,0),(0,1))]),"missing literal child block")
    p = min(cp)
    full = {q:children(s,lengths,beta,q) for q in cp}
    assert all(not integral_diagonal(q) for q in cp)
    assert sum(h for _,_,_,h in full[p]) == beta*mass(p,lengths)
    missing=dict(full)
    missing[p]=full[p][1:]
    assert sum(h for _,_,_,h in missing[p]) < beta*mass(p,lengths)
    reject(lambda: replay_carrier(s,lengths,beta,cp,missing),"forged/missing ordered occurrence")
    q = next(q for _,_,q,_ in full[p] if q!=p)
    trunc=cp-{q}
    reject(lambda: replay_carrier(s,lengths,beta,trunc,full),"incomplete positive strict support")
    # Distinct literal positions sharing one full native strict packet.
    s2=((0,1,0,1),(1,0,1,0),(2,2,2,2))
    beta2=Q(4)
    p2=(0,1,ZERO)
    rr=children(s2,lengths,beta2,p2)
    a,b=rr[0],rr[2]
    assert a[2]==b[2]==p2 and a[:2]!=b[:2] and not integral_diagonal(a[2])
    support=closure([p2],lambda p:(q for _,_,q,_ in children(s2,lengths,beta2,p)))
    proposal={q:children(s2,lengths,beta2,q) for q in support}
    proposal[p2]=rr[:2]+rr[3:]
    reject(lambda: replay_carrier(s2,lengths,beta2,support,proposal),"forged/missing ordered occurrence")
    print("CONTROL repeated native strict packet with distinct literal digit indices",a[:2],b[:2])
    assert all(integral_diagonal(p) for _,_,p,_ in word_occurrences((0,1),(0,1),lengths))
    n,good,_=physical_graph(s,lengths,beta,[(0,0,Q(0))])
    assert n==0 and good
    print("CONTROL valid empty strict support (identical tracks)")
    reject(lambda: closure({0},lambda p:[p+1],cap=4),"finite closure not established")


if __name__ == "__main__":
    word_census()
    graph_census()
    variable_geometry_census()
    permutation_census()
    controls()
    print("PASS exact independent C4 realization/contraction controls")
