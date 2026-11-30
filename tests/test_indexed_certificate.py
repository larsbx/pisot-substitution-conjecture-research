"""Regressions for the indexed balanced-pair certificate renderer (packet in, Lean out)."""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import make_indexed_certificate as mic  # noqa: E402

TIMINGS = ROOT / "tools/data/indexed-certificate-k1-seconds.json"
ORACLE = __import__("runpy").run_path(str(ROOT / "oracles/python/klosw_balanced_pairs.py"))


def packet(k):
    return mic.parse_packet(ORACLE["render"](ORACLE["certificate"](k)))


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


def test_k1_packet_parses_and_matches_the_lean_shape():
    c = mic.parse_packet(mic.packet_path(1).read_text())
    assert (c.k, len(c.pairs), max(len(a) for a, _ in c.pairs), c.y) == (1, 515, 4872, (1, 2, 1))
    assert (max(c.rank), max(c.depth), len(c.seed)) == (2, 15, 1)


def test_malformed_packets_are_refused():
    text = mic.packet_path(1).read_text()
    for bad in (text.replace("klosw-certificate 1", "klosw-certificate 2", 1),
                text.rsplit("parent", 1)[0], text.replace("\nrank ", "\nranks ", 1)):
        try:
            mic.parse_packet(bad)
        except SystemExit:
            continue
        raise AssertionError("malformed packet accepted")


def test_chunks_respect_the_budget_and_parts_cover_every_chunk_once():
    c = mic.parse_packet(mic.packet_path(1).read_text())
    chs = mic.chunks(c, 6000)
    assert [i for ch in chs for i in ch] == list(range(len(c.pairs)))
    assert all(len(ch) == 1 or sum(len(c.pairs[i][0]) for i in ch) <= 6000 for ch in chs)
    ps = mic.parts([float(len(ch)) for ch in chs], 8)
    assert sorted(j for p in ps for j in p) == list(range(len(chs)))
    assert [p[0] for p in ps] == sorted(p[0] for p in ps)


def test_parts_form_the_requested_import_chains():
    files = mic.render(packet(4), 200, 4, 2, None)
    heads = {n: t.splitlines()[0] for n, t in files.items() if "Closed" in n}
    assert heads["BetaFamilyBalancedPairsK4Closed0.lean"] == "import PscVerif.BetaFamilyBalancedPairsK4Data"
    assert heads["BetaFamilyBalancedPairsK4Closed2.lean"] == "import PscVerif.BetaFamilyBalancedPairsK4Closed0"
    assert heads["BetaFamilyBalancedPairsK4Closed3.lean"] == "import PscVerif.BetaFamilyBalancedPairsK4Closed1"


def test_timings_for_another_budget_are_refused():
    run = subprocess.run([sys.executable, str(ROOT / "tools/make_indexed_certificate.py"),
                          "--k", "1", "--budget", "5000", "--timings", str(TIMINGS), "--check"],
                         capture_output=True, text=True)
    assert run.returncode != 0 and "another k or budget" in run.stderr
