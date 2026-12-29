"""Exploratory floating sanity check (not a certificate) of the explicit box-size
bound N(sigma) >= |B(sigma)| >= K_V against the recorded K_V values."""
import itertools, math, sys
from collections import deque
import numpy as np
import sympy as sp

sys.setrecursionlimit(10**6)
B_ = sp.Symbol('B')


def run(sub):
    d = len(sub)
    M = sp.zeros(d, d)
    for a, w in enumerate(sub):
        for ch in w:
            M[int(ch), a] += 1
    cp = sp.Poly(M.charpoly(B_).as_expr(), B_)
    roots = sorted(cp.nroots(n=30), key=lambda r: -abs(complex(r)))
    adj_ = (M.T - B_ * sp.eye(d)).adjugate()
    col = next(c for c in range(d) if any(abs(complex(adj_[r, c].subs(B_, roots[0]))) > 1e-9 for r in range(d)))
    vecs = [[complex(adj_[r, col].subs(B_, rt)) for r in range(d)] for rt in roots]  # Galois-consistent
    if vecs[0][0].real < 0:
        vecs = [[-v for v in vv] for vv in vecs]
    ell = [v.real for v in vecs[0]]
    mus = [abs(complex(r)) for r in roots[1:]]
    P = [[[w[:p].count(str(a)) for a in range(d)] for p in range(len(w))] for w in sub]
    F = {tuple(q[a] - p[a] for a in range(d)) for Pi in P for Pj in P for p in Pi for q in Pj}
    sk = lambda k, w: sum(vecs[k][a] * w[a] for a in range(d))
    Bk = [max(abs(sk(k, c)) for c in F) / (1 - mus[k - 1]) for k in range(1, d)]
    Th = np.linalg.inv(np.array(vecs))  # w = Th @ (sigma_k(t))_k
    lmax = max(ell)
    R = [math.ceil(abs(Th[m, 0]) * lmax + sum(abs(Th[m, k]) * Bk[k - 1] for k in range(1, d))) for m in range(d)]
    A = [max(Bk[k - 1], sum(R[m] * abs(vecs[k][m]) for m in range(d))) for k in range(1, d)]
    Rp = [abs(Th[m, 0]) * lmax + sum(abs(Th[m, k]) * A[k - 1] for k in range(1, d)) for m in range(d)]
    N = d * d * math.prod(2 * math.floor(r) + 1 for r in Rp)
    # lattice-volume bound: d^2 vol(K + P) / covol, Minkowski coordinates
    s0 = sum(abs(e) for e in ell)
    sks = [sum(abs(vecs[k][a]) for a in range(d)) for k in range(1, d)]
    cplx = abs(complex(roots[1]).imag) > 1e-12
    if cplx:
        vol = 2 * (lmax + s0) * math.pi * (A[0] + sks[0]) ** 2
        cov = abs(np.linalg.det(np.array(vecs))) / 2
    else:
        vol = 2 * (lmax + s0) * 2 * (A[0] + sks[0]) * 2 * (A[1] + sks[1])
        cov = abs(np.linalg.det(np.array(vecs)))
    Nvol = d * d * vol / cov
    t = lambda w: sum(ell[a] * w[a] for a in range(d))
    unit = [tuple(int(a == b) for b in range(d)) for a in range(d)]

    def ov(i, j, w):
        if w == unit[i] or tuple(-c for c in w) == unit[j]:
            return False
        tt = t(w)
        return -ell[j] < tt < ell[i]

    def kids(i, j, w):
        tw = [sum(int(M[a, c]) * w[c] for c in range(d)) for a in range(d)]
        for p, a in zip(P[i], sub[i]):
            for q, b in zip(P[j], sub[j]):
                nw = tuple(tw[r] + q[r] - p[r] for r in range(d))
                if ov(int(a), int(b), nw):
                    yield (int(a), int(b), nw)

    seen, dq = set(), deque()
    for w in itertools.product(*[range(-r, r + 1) for r in R]):
        for i in range(d):
            for j in range(d):
                if ov(i, j, w):
                    seen.add((i, j, w)); dq.append((i, j, w))
    adj = {}
    while dq:
        v = dq.popleft(); ks = list(set(kids(*v))); adj[v] = ks
        for u in ks:
            if u not in seen:
                seen.add(u); dq.append(u)
    rev = {v: [] for v in seen}
    for v, ks in adj.items():
        for u in ks:
            rev[u].append(v)
    dist = {v: 0 for v in seen if not any(v[2])}
    dq = deque(dist)
    while dq:
        u = dq.popleft()
        for v in rev[u]:
            if v not in dist:
                dist[v] = dist[u] + 1; dq.append(v)
    idx, low, st, on, cnt, cyc = {}, {}, [], set(), [0], set()

    def sc(v):
        idx[v] = low[v] = cnt[0]; cnt[0] += 1; st.append(v); on.add(v)
        for u in adj[v]:
            if u not in idx:
                sc(u); low[v] = min(low[v], low[u])
            elif u in on:
                low[v] = min(low[v], idx[u])
        if low[v] == idx[v]:
            comp = []
            while True:
                u = st.pop(); on.discard(u); comp.append(u)
                if u == v:
                    break
            if len(comp) > 1 or v in adj[v]:
                cyc.update(comp)

    for v in seen:
        if v not in idx:
            sc(v)
    rec = [v for v in cyc if v[0] != v[1] or any(v[2])]
    KV = max(dist.get(v, -1) for v in cyc)
    print(sub, 'mu', [round(m, 4) for m in mus], '|B|', len(seen), 'recurrent', len(rec),
          'K_V', KV, 'maxdepth', max(dist.values()), 'unreached', len(seen) - len(dist), 'N', N, 'Nvol', round(Nvol), flush=True)


for s in [("01", "02", "0"), ("1", "2", "01"), ("1", "021", "001"), ("1", "222", "0222")]:
    run(s)
