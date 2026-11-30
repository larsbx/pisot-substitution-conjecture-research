"""Independent Python oracle for the KLOSW balanced-pair certificate packets.

The canonical construction is kernel/psc/klosw_balanced_pairs.mojo (driver
kernel/klosw_certificate.mojo, regression test
kernel/tests/test_klosw_balanced_pairs.mojo). The committed packet
tools/data/klosw-certificate-k1.txt is the driver's output for k = 1, and CI
diffs the two. Here the stdlib oracle oracles/python/klosw_balanced_pairs.py
recomputes the packet from sigma_1 alone and must reproduce it byte for byte;
its closures must have the sizes of the Lean certificates, and its witnesses
must satisfy the conditions the Lean indexed checkers re-check.
"""
import runpy
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
ORACLE = runpy.run_path(str(ROOT / "oracles/python/klosw_balanced_pairs.py"))
PACKET = ROOT / "tools/data/klosw-certificate-k1.txt"


def test_oracle_reproduces_the_committed_k1_packet():
    assert ORACLE["render"](ORACLE["certificate"](1)) == PACKET.read_text()


@pytest.mark.parametrize("k,size", [(1, 515), (2, 131), (3, 63), (4, 51), (5, 51), (6, 51)])
def test_sizes_and_witnesses(k, size):
    c = ORACLE["certificate"](k)
    t = ORACLE["square"](ORACLE["sigma"](k))
    pairs = c["pairs"]
    assert len(pairs) == size
    for i, (a, b) in enumerate(pairs):
        assert ORACLE["split"](ORACLE["image"](t, a), ORACLE["image"](t, b)) == \
            [pairs[j] for j in c["children"][i]]
        if c["rank"][i] == 0:
            assert a == b
        else:
            w = c["witness"][i]
            assert w in c["children"][i] and c["rank"][w] == c["rank"][i] - 1
        if c["depth"][i] == 0:
            assert i in c["seed"]
        else:
            p = c["parent"][i]
            assert c["depth"][p] == c["depth"][i] - 1 and i in c["children"][p]


def test_cap_refuses():
    with pytest.raises(ValueError):
        ORACLE["certificate"](1, cap=100)
