"""Emit the KLOSW balanced-pair certificate packet for `sigma_k^2`.

    pixi run mojo run -I . klosw_certificate.mojo K [CAP]

prints the canonical packet of `psc.klosw_balanced_pairs` (default cap 20000
pairs). `tools/data/klosw-certificate-k1.txt` is this output for `K = 1`, and
`tools/make_indexed_certificate.py` renders the Lean modules from it.
"""
from std.sys import argv
from psc.klosw_balanced_pairs import certificate, render


def main() raises:
    var args = argv()
    if len(args) < 2:
        raise Error("usage: klosw_certificate.mojo K [CAP]")
    var k = Int(args[1])
    var cap = 20000
    if len(args) > 2:
        cap = Int(args[2])
    print(render(certificate(k, cap)), end="")
