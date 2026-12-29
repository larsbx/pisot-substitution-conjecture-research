"""Independent rational calibration of the indexed certificate; not PIP evidence."""
from fractions import Fraction as Q
from pathlib import Path
import runpy

reverse_distances = runpy.run_path(str(Path(__file__).with_name(
    "class_a_reversal_quotient.py")))["reverse_distances"]


def rows(sigma, lengths, beta, states):
    if beta <= 1 or any(h <= 0 for h in lengths):
        raise ValueError("invalid expansion or lengths")
    if any(sum(lengths[b] for b in w) != beta * lengths[a]
           for a, w in enumerate(sigma)):
        raise ValueError("scale mismatch")
    ids = {p: i for i, p in enumerate(states)}
    if len(ids) != len(states):
        raise ValueError("duplicate support")
    def mass(p):
        a, b, shift = p
        return max(0, min(lengths[a], shift + lengths[b]) - max(0, shift))
    def diagonal(p):
        return p[0] == p[1] and p[2] == 0
    adj, losses, h = [], [], []
    for p in states:
        a, b, shift = p
        if diagonal(p) or mass(p) <= 0:
            raise ValueError("not positive strict")
        h.append(mass(p))
        retained, loss = [], []
        x = 0
        for i, u in enumerate(sigma[a]):
            y = 0
            for j, v in enumerate(sigma[b]):
                child = (u, v, beta * shift + y - x)
                if mass(child) > 0:
                    if diagonal(child):
                        loss.append((i, j))
                    elif child not in ids:
                        raise ValueError("incomplete support")
                    else:
                        retained.append((ids[child], i, j))
                y += lengths[v]
            x += lengths[u]
        adj.append(retained)
        losses.append(loss)
    return adj, losses, h


def produce(sigma, lengths, beta, states):
    adj, losses, h = rows(sigma, lengths, beta, states)
    dist, chosen = reverse_distances(adj, [i for i, ls in enumerate(losses) if ls])
    if len(dist) != len(states):
        raise ValueError("closed strict region")
    D = 1 + max(dist.values(), default=0)
    v = h[:]
    for _ in range(D):
        v = [sum((v[j] for j, _, _ in row), Q(0)) / beta for row in adj]
    q = (1 + max((x/y for x, y in zip(v, h)), default=Q(0))) / 2
    cert = (adj, losses, dist, chosen, D, q)
    verify(sigma, lengths, beta, states, cert)
    return cert


def verify(sigma, lengths, beta, states, cert):
    adj, losses, dist, chosen, D, q = cert
    expected, exits, h = rows(sigma, lengths, beta, states)
    if adj != expected or losses != exits or set(dist) != set(range(len(h))):
        raise ValueError("forged or incomplete witness")
    if not 0 < q < 1 or not 1 <= D <= max(1, len(h)):
        raise ValueError("invalid block")
    for i, row in enumerate(adj):
        r = dist[i]
        if not 0 <= r < D or (r == 0) != bool(losses[i]):
            raise ValueError("false rank")
        if r and (chosen.get(i) not in row or dist[chosen[i][0]] != r - 1):
            raise ValueError("false descent")
        if not r and i in chosen:
            raise ValueError("false terminal edge")
        if any(r > dist[j] + 1 for j, _, _ in row):
            raise ValueError("nonshortest rank")
    v = h[:]
    for _ in range(D):
        v = [sum((v[j] for j, _, _ in row), Q(0)) / beta for row in expected]
    if any(x > q*y for x, y in zip(v, h)):
        raise ValueError("false block inequality")
