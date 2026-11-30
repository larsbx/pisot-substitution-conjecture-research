"""Independent oracle for the KLOSW balanced-pair certificate packets of sigma_k^2.

Canonical implementation: kernel/psc/klosw_balanced_pairs.mojo, driven by
kernel/klosw_certificate.mojo and pinned by kernel/tests/test_klosw_balanced_pairs.mojo.
This stdlib script shares no code with it. It recomputes, from sigma_k alone:

* the seed (0y, y0), y the first return word of 0 in the fixed word of sigma_k^2;
* the closure of the seed's irreducible factors, with the coincidences first;
* the children, rank witnesses, seed indices, depths and parents;

and renders them in the same canonical text packet. tests/test_klosw_oracle.py
requires the two to agree byte for byte, for k = 1, ..., 6 and for the committed
k = 1 packet tools/data/klosw-certificate-k1.txt. Usage:

    python3 oracles/python/klosw_balanced_pairs.py K
"""
from __future__ import annotations

import sys
from collections import Counter


def sigma(k: int) -> dict[int, tuple[int, ...]]:
    return {0: (1,), 1: (0,) + (1,) * k + (2,), 2: (0, 0, 1)}


def square(s: dict[int, tuple[int, ...]]) -> dict[int, tuple[int, ...]]:
    return {a: tuple(c for b in s[a] for c in s[b]) for a in s}


def image(t, w):
    return tuple(c for a in w for c in t[a])


def split(u, v):
    """Cut where the prefix letter multisets agree (Counter, not a running vector)."""
    assert len(u) == len(v)
    out, start, cu, cv = [], 0, Counter(), Counter()
    for j, (a, b) in enumerate(zip(u, v)):
        cu[a] += 1
        cv[b] += 1
        if cu == cv:
            out.append((u[start:j + 1], v[start:j + 1]))
            start, cu, cv = j + 1, Counter(), Counter()
    return out


def first_return(t):
    u = (0,)
    while 0 not in u[1:]:
        u = image(t, u)
    return u[1:u.index(0, 1)]


def certificate(k: int, cap: int = 20000) -> dict:
    t = square(sigma(k))
    y = first_return(t)
    seed = ((0,) + y, y + (0,))
    queue = list(dict.fromkeys(split(*seed)))
    seen = set(queue)
    i = 0
    while i < len(queue):
        if len(queue) > cap:
            raise ValueError("closure exceeds the cap")
        for c in split(image(t, queue[i][0]), image(t, queue[i][1])):
            if c not in seen:
                seen.add(c)
                queue.append(c)
        i += 1
    pairs = [p for p in queue if p[0] == p[1]] + [p for p in queue if p[0] != p[1]]
    index = {p: j for j, p in enumerate(pairs)}
    children = [[index[c] for c in split(image(t, a), image(t, b))] for a, b in pairs]
    seeds = [index[c] for c in split(*seed)]
    n = len(pairs)
    rank = [0 if a == b else None for a, b in pairs]
    witness = [0] * n
    changed = True
    while changed:
        changed = False
        for j in range(n):
            if rank[j] is None:
                ranked = [c for c in children[j] if rank[c] is not None]
                if ranked:
                    best = min(ranked, key=lambda c: rank[c])
                    rank[j], witness[j], changed = rank[best] + 1, best, True
    if None in rank:
        raise ValueError("a pair reaches no coincidence")
    depth, parent, frontier = [None] * n, [0] * n, []
    for s in seeds:
        if depth[s] is None:
            depth[s] = 0
            frontier.append(s)
    while frontier:
        nxt = []
        for f in frontier:
            for c in children[f]:
                if depth[c] is None:
                    depth[c], parent[c] = depth[f] + 1, f
                    nxt.append(c)
        frontier = nxt
    if None in depth:
        raise ValueError("a pair is not generated from the seed")
    return {"k": k, "y": y, "pairs": pairs, "children": children, "rank": rank,
            "witness": witness, "seed": seeds, "depth": depth, "parent": parent}


def render(c: dict) -> str:
    word = lambda w: "".join(map(str, w))
    ints = lambda label, v: " ".join([label] + [str(x) for x in v])
    lines = ["klosw-certificate 1", f"k {c['k']}", f"y {word(c['y'])}", f"pairs {len(c['pairs'])}"]
    lines += [f"p {word(a)} {word(b)}" for a, b in c["pairs"]]
    lines += [ints("c", row) for row in c["children"]]
    lines += [ints(name, c[name]) for name in ("rank", "witness", "seed", "depth", "parent")]
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    sys.stdout.write(render(certificate(int(sys.argv[1]))))
