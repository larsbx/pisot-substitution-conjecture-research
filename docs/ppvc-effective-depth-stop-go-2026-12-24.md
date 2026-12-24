# Box-graph size bound: literature stop/go gate — 2026-12-24

**Status:** stop/go note (AGENTS.md, "Targeted literature stop/go check") for
[the effective depth note](ppvc-effective-depth-bound-2026-12-16.md) and its
exact diagnostic `kernel/psc/box_size_bound.mojo`. It moves no claim status.

**Order of events.** The check came late. The note and its floating-point probe
were written on 2026-12-16 without it, and it was done after review asked for
it. The Mojo diagnostic was drafted alongside the reading. The decision below
is the one the reading supports, not a gate passed beforehand.

## 0. Decision

**Proceed, narrowed.** Two of the three steps are in print in general form:
that the overlaps are finitely many with an explicit count, and that the count
bounds the first coincidence depth. The work is restricted to

1. the explicit constant for the cubic box graph of Proposition V (Lemmas 1
   and 2), claimed as a specialization and not as a new principle;
2. an exact rational upper enclosure of it, used to refuse a closure that is
   too large, with controls;
3. crediting Lemma 3 to its source.

Not licensed: any novelty claim for Lemma 3 or for finiteness of the graph, any
statement about Conjecture UH, any infinite family, and any use of the bound as
evidence for pure discrete spectrum.

## 1. The proposed claim

For ternary PIP `sigma`, the box graph has at most
`N(sigma) = min(N_box, N_vol)` vertices, with `N` computable from `sigma`
without a graph search. If every vertex reaches offset zero, the depth is at
most `N(sigma) − 1`.

## 2. Prior art

Read for this note: the statements, proofs and hypotheses named below, not the
papers in full.

| Source | What it has | Transfer |
| --- | --- | --- |
| Akiyama–Lee, "Algorithm for determining pure pointedness of self-affine tilings", [arXiv:1003.2898](https://arxiv.org/abs/1003.2898), Lemma 3.2 | At most `m^2 I` classes of potential overlaps, `I` a count of points of a Meyer set in a ball | The same count: `m^2` is our 9 and `I` our lattice count. Their `I` goes through a general Meyer-set constant `F(2l(L − 1))`; for a cubic Pisot module the contracting conjugates give it directly. Lemmas 1 and 2 are that specialization |
| same, Lemma 3.9 | If an overlap reaches a coincidence, it does so before `#G` iterations | **This is Lemma 3** with "coincidence" for "offset zero". The proof is the same pigeonhole |
| same, Remark 1 after Lemma 3.2 | For lattice substitution Delone sets, `m^2 I + 1` iterations, against an earlier exponential bound `2^m − m − 2` | Closest explicit depth bound found. Its setting is a lattice point set; tile vertices of an irreducible cubic Pisot tiling are not a lattice in `R`, so its value of `I` does not transfer |
| Akiyama, "Strong coincidence and overlap coincidence", [arXiv:1509.04471](https://arxiv.org/abs/1509.04471), §2 and proof of Theorem 3.2 | Overlap coincidence means a path to a coincidence from every vertex of a finite graph; its level `n_0` depends only on the tiling | Same graph criterion. The level is not made explicit |
| Akiyama–Barge–Berthé–Lee–Siegel, ["On the Pisot substitution conjecture"](https://www.irif.fr/~berthe/Articles/AkiyamaBargeBertheLeeSiegel.pdf), §4 and Theorem 5.7 | Survey: the overlap algorithm terminates under the Meyer property; what fails without irreducibility | Hypothesis boundary, §3 below |
| Martensen, "A generalized balanced pair algorithm", [arXiv:math/0309194](https://arxiv.org/abs/math/0309194), §1 | Termination of the balanced pair algorithm: known for two letters (Hollander), not known in general at that date | The balanced-pair carrier is a different graph. Finiteness of the box graph says nothing about it |

Terminology: our "vertex of the box graph" is a potential overlap up to
translation, and our target is offset zero (a shared vertex), which is weaker
than a coincidence.

No explicit bound for cubic Pisot substitutions in terms of the contraction
rate was found. That is the outcome of a small targeted search, not a claim
that none exists.

## 3. Hypotheses

| Hypothesis | Needed for | Without it |
| --- | --- | --- |
| Irreducible characteristic polynomial | `phi(Z^3)` is a lattice, offsets determine `w` | Lengths can be dependent, and Lemma 2 has no covolume |
| Pisot | `mu_k < 1`, so the cylinder is invariant | Lemma 1 fails, no finite closure |
| Every vertex reaches offset zero | Lemma 3 only | Depth undefined. In the tiling setting this is what pure discrete spectrum supplies |
| Unit determinant | not used | — |
| Three letters | the implementation, and Proposition V as written | `d` letters unchecked |

**Known counterexample at the boundary.** Thue–Morse (`1 -> 12`, `2 -> 21`) is
primitive with Pisot inflation 2 and a reducible matrix, and does not have pure
discrete spectrum (survey, §4). A size bound alone therefore never gives the
hypothesis of Lemma 3.

## 4. Controls required of the diagnostic

1. The bound must be computed for a box that holds the start vertices **the
   kernel uses**. They are a strict superset of the `|w_m| <= R_m` box: the
   kernel solves for one coordinate over the whole slab `|t| < ell_max`. Using
   `R_m` there gives a number Lemma 2 does not justify. A first draft did so,
   and every comparison passed anyway. The test pins both facts: the enlarged
   box holds every start, and the `R_m` box does not.
2. An altered state count above `N`, and an altered `K_V` above `N − 1`, are
   refused.
3. A capped graph is not compared; a graph that fails the hypothesis of Lemma 3
   is not compared for depth.
