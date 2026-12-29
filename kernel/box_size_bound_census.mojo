"""Exact check of the box-graph size bound N(sigma) over a PIP corpus.

For each specimen `psc.box_size_bound.CheckedVerdict` builds the box graph of
Proposition V, computes N(sigma) = min(N_box, N_vol) and raises unless the graph
has at most N(sigma) states and K_V <= N(sigma) - 1
(docs/ppvc-effective-depth-bound-2026-12-16.md, controls 2 and 3). The summary
gives the extreme values of states / N(sigma), compared exactly.

Usage: `mojo run -I . box_size_bound_census.mojo [START END]` over the 4554
standing specimens, or a slice of them.
"""

from std.sys import argv
from finite_exact.rat_q import Q
from parallel_fold.map_fold import parallel_map_fold
from psc.box_size_bound import CheckedVerdict
from psc.corpus import Specimen, pip_corpus
from psc.exact import q_int, q_string, require_q

comptime WORKERS = 4


struct Extreme(Copyable, Movable):
    """The specimen with the least or greatest `states / N`; index -1 is empty."""

    var index: Int
    var ratio: Q

    def __init__(out self, index: Int, var ratio: Q):
        self.index = index
        self.ratio = ratio^


struct SizeCensus(Copyable, Movable):
    var within: Int
    var capped: Int
    var volume_wins: Int
    var failed_index: Int
    var least: Extreme
    var greatest: Extreme

    def __init__(out self):
        self.within = 0
        self.capped = 0
        self.volume_wins = 0
        self.failed_index = -1
        self.least = Extreme(-1, Q.zero())
        self.greatest = Extreme(-1, Q.zero())


def merge(a: SizeCensus, b: SizeCensus) -> SizeCensus:
    var out = a.copy()
    out.within += b.within
    out.capped += b.capped
    out.volume_wins += b.volume_wins
    if b.failed_index >= 0 and (out.failed_index < 0 or b.failed_index < out.failed_index):
        out.failed_index = b.failed_index
    # strict comparisons keep the first specimen in canonical order
    if b.least.index >= 0 and (out.least.index < 0 or b.least.ratio.lt(out.least.ratio)):
        out.least = b.least.copy()
    if b.greatest.index >= 0 and (out.greatest.index < 0 or out.greatest.ratio.lt(b.greatest.ratio)):
        out.greatest = b.greatest.copy()
    return out^


def evaluate(index: Int, spec: Specimen) -> SizeCensus:
    var out = SizeCensus()
    try:
        var c = CheckedVerdict(spec.sigma)
        if c.verdict.capped:
            out.capped = 1
            return out^
        out.within = 1
        out.volume_wins = 1 if c.bound.volume.lt(c.bound.box) else 0
        var ratio = require_q(q_int(c.verdict.states).div(c.bound.value()), "states / N")
        out.least = Extreme(index, ratio.copy())
        out.greatest = Extreme(index, ratio^)
    except:
        out.failed_index = index
    return out^


def report(name: String, corpus: List[Specimen], e: Extreme) raises:
    var c = CheckedVerdict(corpus[e.index].sigma)
    print(name, "states / N(sigma): specimen", corpus[e.index].label(), " states", c.verdict.states,
          " N_box", q_string(c.bound.box), " N_vol", q_string(c.bound.volume))


def main() raises:
    var args = argv()
    if len(args) != 1 and len(args) != 3:
        raise Error("usage: box_size_bound_census.mojo [START END]")
    var full = pip_corpus()
    var start = Int(String(args[1])) if len(args) == 3 else 0
    var end = Int(String(args[2])) if len(args) == 3 else len(full)
    if start < 0 or start >= end or end > len(full):
        raise Error("slice lies outside the corpus")
    var corpus = List[Specimen]()
    for s in range(start, end):
        corpus.append(full[s].copy())

    def one(s: Int) {corpus} -> SizeCensus:
        return evaluate(s, corpus[s])

    var r = parallel_map_fold(one, merge, SizeCensus(), len(corpus), WORKERS)
    if r.failed_index >= 0:
        # replay sequentially so the kernel's own error is raised
        _ = CheckedVerdict(corpus[r.failed_index].sigma)
        raise Error("box size bound census: worker failure did not replay")
    print("Box size bound census, specimens:", len(corpus))
    print("states <= N(sigma) and K_V <= N(sigma) - 1:", r.within, " capped:", r.capped)
    print("N_vol < N_box:", r.volume_wins)
    if r.within > 0:
        report("least", corpus, r.least)
        report("greatest", corpus, r.greatest)
