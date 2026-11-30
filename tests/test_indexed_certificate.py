"""Regressions for the indexed balanced-pair certificate generator."""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import make_indexed_certificate as mic  # noqa: E402

TIMINGS = ROOT / "tools/data/indexed-certificate-k1-seconds.json"


def dec(base: int, n: int) -> list[int]:
    """Mirror of the Lean `decB` (without fuel)."""
    out = []
    while n:
        out.append(n % base - 1)
        n //= base
    return out


def test_committed_k1_modules_are_current():
    run = subprocess.run([sys.executable, str(ROOT / "tools/make_indexed_certificate.py"),
                          "--k", "1", "--timings", str(TIMINGS), "--check"],
                         capture_output=True, text=True)
    assert run.returncode == 0, run.stdout + run.stderr


def test_encoding_round_trips_including_zero_entries():
    for base, w in [(4, (0, 0, 2, 1, 0)), (1024, [0, 514, 0, 3]), (4, ())]:
        assert dec(base, mic.encode(w, base)) == list(w)


def test_closure_sizes_match_the_fixed_k_certificates():
    # Sizes of the independent membership certificates (stop/go note table).
    assert {k: len(mic.certificate(k).pairs) for k in (2, 3, 4, 5, 6)} == \
        {2: 131, 3: 63, 4: 51, 5: 51, 6: 51}


def test_k1_witnesses_satisfy_the_indexed_checkers():
    c = mic.certificate(1)
    n = len(c.pairs)
    assert (n, max(len(a) for a, _ in c.pairs), c.y) == (515, 4872, (1, 2, 1))
    t = mic.square(mic.sigma(1))
    for i, (a, b) in enumerate(c.pairs):
        assert mic.split(mic.image(t, a), mic.image(t, b)) == [c.pairs[j] for j in c.children[i]]
        if c.rank[i] == 0:
            assert a == b
        else:
            w = c.rank_witness[i]
            assert w in c.children[i] and c.rank[w] == c.rank[i] - 1
        if c.depth[i] == 0:
            assert i in c.seed
        else:
            p = c.parent[i]
            assert c.depth[p] == c.depth[i] - 1 and i in c.children[p]
    assert mic.split((0,) + c.y, c.y + (0,)) == [c.pairs[j] for j in c.seed]


def test_chunks_respect_the_budget_and_parts_cover_every_chunk_once():
    c = mic.certificate(1)
    chs = mic.chunks(c, 6000)
    assert [i for ch in chs for i in ch] == list(range(len(c.pairs)))
    assert all(len(ch) == 1 or sum(len(c.pairs[i][0]) for i in ch) <= 6000 for ch in chs)
    ps = mic.parts([float(len(ch)) for ch in chs], 8)
    assert sorted(j for p in ps for j in p) == list(range(len(chs)))
    assert [p[0] for p in ps] == sorted(p[0] for p in ps)


def test_parts_form_the_requested_import_chains():
    files = mic.render(mic.certificate(4), 200, 4, 2, None)
    heads = {n: t.splitlines()[0] for n, t in files.items() if "Closed" in n}
    assert heads["BetaFamilyBalancedPairsK4Closed0.lean"] == "import PscVerif.BetaFamilyBalancedPairsK4Data"
    assert heads["BetaFamilyBalancedPairsK4Closed2.lean"] == "import PscVerif.BetaFamilyBalancedPairsK4Closed0"
    assert heads["BetaFamilyBalancedPairsK4Closed3.lean"] == "import PscVerif.BetaFamilyBalancedPairsK4Closed1"


def test_timings_for_another_budget_are_refused():
    run = subprocess.run([sys.executable, str(ROOT / "tools/make_indexed_certificate.py"),
                          "--k", "1", "--budget", "5000", "--timings", str(TIMINGS), "--check"],
                         capture_output=True, text=True)
    assert run.returncode != 0 and "another k or budget" in run.stderr
