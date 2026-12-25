# Effective vertex-coincidence depth from the imported stationary theorem — 2026-12-16

**Status:** research note, proved here and not reviewed. The bound is a
mathematical corollary of the imported Liu–Liu / PaperLib theorem. It is
conditional at the native level on the P0.2 correspondence, merged in #744 with
independent review pending (§1). Nothing
here is promoted to the ledger, the proof bank, the claim governance surfaces
or the manuscript. Register: [post-stationary obligations](psc-post-stationary-obligations-2026-12-12.md),
P1.2 / P1.4 (effective depth, certificate size).

**Result in one line.** For every ternary PIP substitution `sigma`, every vertex
of the Proposition V box graph `𝔅(sigma)` reaches offset zero within
`|𝔅(sigma)| − 1` inflation levels. `|𝔅(sigma)|` has an explicit
upper bound `N(sigma)` that does not depend on the spectral theorem. It is of
order `(1 − mu)^(−2)` in the contraction rate `mu`. So the uniform depth `K_V`
of [Proposition V](p1b-vertex-coincidence-box-2026-10-02.md#2-proposition-v-the-box-graph)
is *effective*. It is far from *sharp*. The open quantitative problem is the
gap between this graph-size bound and Conjecture UH's `c / log(1/mu)`.

## 1. Dependencies and trust boundary

| Step | Statement | Status |
| --- | --- | --- |
| (a) | Liu–Liu: pure discrete spectrum of the legal two-sided shift and of its suspension for **every** positive Perron length vector | Imported external theorem, P0.0 ([audit](psc-external-closure-2026-12-12.md)) |
| (b) | (a) is the pure discrete spectrum of the self-similar tiling space with natural tile lengths `ell`, the notion that Theorem S uses | Standard mathematically: the suspension under roof `ell` is the tiling `R`-action. Native/formal identification is **P0.2**: [#744](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/744) merged a [native shift and placed-hull correspondence](../archive/2026-12-16/p02/README.md) whose hosted replay passed; independent review is pending. A [definition trace](theorem-s-pds-notion-match-2026-12-25.md) finds that its hull statement is the notion Theorem S uses; that trace is prose, not Lean, and is unreviewed |
| (c) | Theorem S, first arrow: PDS ⇒ PPVC(`sigma`) | Repository-proved ([§5.1](p1b-vertex-coincidence-box-2026-10-02.md#51-a-sandwich-proved-imports-audited-2026-10-04)); Barge 2013/2015 imports audited 2026-10-04, non-unit included |
| (d) | Proposition V(2): PPVC(`sigma`) ⇒ every vertex of `𝔅` has an offset-zero descendant | Repository-proved, unreviewed ([§2](p1b-vertex-coincidence-box-2026-10-02.md#2-proposition-v-the-box-graph)) |
| (e) | Lemmas 1–3 below | Proved here, unreviewed. Lemmas 1–2 use **no** spectral input |

Correction to the planning discussion that preceded this note: the spectral
input enters through Theorem S's first arrow (c), not through
`PDSImpliesSeedwiseTermination` (P0.3). The BPA/renewal carrier is a different
graph; see §5.

## 2. Setting

Notation is that of [Proposition V](p1b-vertex-coincidence-box-2026-10-02.md#2-proposition-v-the-box-graph).
`sigma` is PIP on `{0, 1, 2}` and `ell` is the positive left Perron vector, with
entries in `Q(beta)`. These entries are `Q`-linearly independent because the
characteristic polynomial is irreducible. An overlap is `(i, j, t)` with
`t = <ell, w>`, `w ∈ Z^3` and `−ell_j < t < ell_i`, so `|t| < ell_max`. Its
children are `(a, b, beta t + c)` with `c ∈ F`.

The contracting embeddings are `sigma_1`, `sigma_2`: two real ones, or `varsigma`
and its conjugate. For each `k`, `mu_k = |sigma_k(beta)| < 1`,
`C_k = max_F |sigma_k(c)|` and `B_k = C_k / (1 − mu_k)`.
`theta_0, theta_1, theta_2` is the trace-dual basis, so
`w_m = Tr(theta_m t)`. `R_m` are the integer start radii of Proposition V.
`𝔅` is the closure under children of the start set
`S_0 = {(i, j, w) overlap : |w_m| <= R_m}`.

If an implementation starts from a superset, let `R̃_m >= R_m` be radii of a
box that holds its start vertices, and put `R̃` for `R` throughout. Proposition
V's verdicts do not change. The kernel is such an implementation: on the
coordinate with the largest radius it starts from the whole slab
`|t| < ell_max`, not from `|w_m| <= R_m`. `start_box` in
`kernel/psc/box_size_bound.mojo` computes `R̃` for it.

Define, for `k = 1, 2`,

```text
A_k  = max( B_k , sum_m R_m |sigma_k(ell_m)| )
R'_m = |theta_m| ell_max + sum_{k=1,2} |sigma_k(theta_m)| A_k
```

A complex pair counts twice, with `A_1 = A_2`. We have `A_k >= B_k`, and hence
`R'_m >= R_m`.

## 3. Size of the box graph (no spectral input)

**Lemma 1 (invariant cylinder).** Every vertex `(i, j, t)` of `𝔅` satisfies
`|t| < ell_max` and `|sigma_k(t)| <= A_k` for `k = 1, 2`.

*Proof.* Every vertex is an overlap, so `|t| < ell_max`. For a start vertex,
`sigma_k(t) = sum_m w_m sigma_k(ell_m)`, so `|sigma_k(t)| <= sum_m R_m |sigma_k(ell_m)| <= A_k`.
If a vertex satisfies the bound, its child satisfies
`|sigma_k(beta t + c)| <= mu_k A_k + C_k <= A_k`. The last inequality is
`C_k <= (1 − mu_k) A_k`, which holds because `A_k >= B_k`. Induct along the
closure. `square`

**Lemma 2 (two counts).** Write `K` for the cylinder of Lemma 1 in Minkowski
coordinates `phi(w) = (t, sigma_1(t), sigma_2(t))`, with values in `R^3`, or in
`R x C` for a complex pair. Then

```text
|𝔅| <= N_box(sigma) := 9 prod_{m=0..2} (2 floor(R'_m) + 1)
|𝔅| <= N_vol(sigma) := 9 vol(K+) / covol(Lambda)
```

Here `Lambda = phi(Z^3)`. The enlarged cylinder is
`K+ = {|x_0| < ell_max + s_0, |x_k| <= A_k + s_k}`, with `s_0 = sum_a ell_a` and
`s_k = sum_a |sigma_k(ell_a)|`. Its volume is

- `vol(K+) = 2(ell_max + s_0) · 2(A_1 + s_1) · 2(A_2 + s_2)` in the real case;
- `vol(K+) = 2(ell_max + s_0) · pi (A + s)^2` in the complex case.

The covolume is `covol(Lambda) = |det G|` (real) or `|det G| / 2` (complex,
`(Re, Im)` coordinates), where `G = (sigma_k(ell_a))_{k,a}`.

*Proof.* The ninefold factor counts `(i, j)`. Since `w_m = Tr(theta_m t)` is a
sum over the three embeddings, Lemma 1 gives `|w_m| <= R'_m`, and the box count
follows. `phi` is injective and linear because the `ell_a` are independent, so
`Lambda` is a lattice. Let `P = phi([0,1)^3)`. Its translates `lambda + P`,
`lambda ∈ Lambda`, are pairwise disjoint. For `lambda ∈ K` they lie in
`K + P ⊂ K+`, because each coordinate of a point of `P` is bounded by `s_0`
or `s_k`. Compare volumes. `square`

Neither count depends on pure discrete spectrum. They bound the closure that
`psc.vertex_coincidence` builds for **every** PIP specimen. A state cap of at
least `N(sigma) := min(N_box, N_vol)` is sufficient, so a closure that exceeded
`N(sigma)` would be a kernel defect, not a mathematical verdict.

**Scaling.** The start term in `A_k` is `O(B_k)` at fixed `theta`, `ell` and
`C`. So `A_k ≍ C_k / (1 − mu_k)`. At fixed remaining data, `N_vol` is of order
`ell_max A_1 A_2 / covol`, that is `(1 − mu)^(−2)`. `N_box` loses one further
factor `(1 − mu)^(−1)`, because the coordinate box does not see that `Lambda`
is thin along the expanding direction. Both counts are invariant under scaling
`ell`.

## 4. The effective depth

For `v ∈ 𝔅`, let `delta(v)` be the least `m` such that `v` has an offset-zero
descendant at depth `m`. This is the first left-aligned depth of
`first_left_aligned_depths`. Let `Z_0` be the set of offset-zero vertices of
`𝔅`, those with `w = 0`; there are at most 9.

Lemma 3 is Akiyama–Lee's Lemma 3.9 with offset zero in place of coincidence
([literature note](ppvc-effective-depth-stop-go-2026-12-24.md), §2).

**Lemma 3 (shortest path).** If every vertex of `𝔅` has an offset-zero
descendant, then `delta(v) <= |𝔅 \ Z_0| <= |𝔅| − 1` for every `v ∈ 𝔅`.

*Proof.* Take a shortest path `v = v_0 -> … -> v_m` with `v_m ∈ Z_0`. All of
its vertices lie in `𝔅`, which is closed under children. They are pairwise
distinct, and `v_0, …, v_(m−1)` are not in `Z_0`, by minimality. So
`m <= |𝔅 \ Z_0|`. `Z_0` is nonempty, because `𝔅` is nonempty and the
hypothesis applies. `square`

**Theorem E (effective vertex-coincidence depth).** Assume (a)–(d) of §1. For
every PIP substitution `sigma` on three letters,

```text
K_V(sigma) <= max_{v ∈ 𝔅} delta(v) <= |𝔅(sigma)| − 1 <= N(sigma) − 1.
```

In particular, by the Remarks of Proposition V, every periodic pair of
PPVC(`sigma`) shares a vertex within `N(sigma) − 1` levels of its common
centre's overlap, for every period `r` at once. `N(sigma)` is computable from
`sigma` alone, from the radii of §2 and the counts of Lemma 2, with no graph
search.

*Proof.* (a)–(c) give PPVC(`sigma`). (d) gives the hypothesis of Lemma 3.
Lemmas 1–3 then give the rest. `square`

**Uniformity.** The bound is uniform over any set of PIP substitutions on which
`ell_max / covol`, `|theta_m|`, `|sigma_k(theta_m)|`, `C_k` and
`1 / (1 − mu_k)` are bounded, at the normalisation `ell_max = 1`. For finitely
many specimens, such as the 4,554-specimen corpus, this is automatic. For an
infinite parameter family, the only mechanism by which the bound can blow up
is `mu -> 1` or a degenerating lattice. Theorem E says nothing finer.

**General alphabets.** Lemmas 1–3 use only irreducibility and the Pisot
property. On `d` letters, with `d − 1` contracting embeddings, the same proof
gives `N_vol = O((1 − mu)^(−(d−1)))`. Proposition V itself is written and
implemented for `d = 3`. Its `d`-letter form has not been checked here, so no
`d`-letter statement is asserted.

## 5. What the bound says, and what it does not

**Comparison with the data.** The table comes from an exploratory
floating-point probe (`archive/2026-12-16/ppvc-effective-depth-probe/`). It is
**not** a certificate. It reproduces the exact recurrent counts and `K_V` that
the Mojo kernel pins (§3 of the [box note](p1b-vertex-coincidence-box-2026-10-02.md#3-exact-certificate-pscvertex_coincidence)),
which validates the model of `𝔅` that it uses.

| specimen | `mu` | recurrent | `K_V` | max `delta` | `|𝔅|` | `N_vol` | `N_box` |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Tribonacci `01, 02, 0` | 0.7374 | 14 | 3 | 7 | 627 | 14,036 | 21,879 |
| plastic `1, 2, 01` | 0.8688 | 74 | 14 | 28 | 3,565 | 66,532 | 380,835 |
| golden pump `1, 021, 001` | 0.9387 | 716 | 15 | 29 | 25,557 | 402,251 | 5,009,121 |
| cube `1, 222, 0222` | 0.9565 | 1,166 | 17 | 44 | 67,337 | 1,098,466 | 30,527,865 |

**Exact values.** `psc.box_size_bound` computes rational upper enclosures of the
two counts, rounded down to integers. `states` is the kernel's own graph, whose
start set is larger than the probe's, so it is compared with the bound for its
own box `R̃`. The columns for `R` give `N(sigma)` of the Proposition V box; they
differ from the probe where the kernel's `R_m` is rounded up differently. The
bounds are pinned in `kernel/tests/test_box_size_bound.mojo`. These four
specimens all have a complex pair, so the test also pins two with real
conjugates, `1, 02, 022` and `01, 112, 011`, where the exact counts for `R`
equal the probe's.

| specimen | `N_vol` for `R` | states | `N_vol` for `R̃` | `N_box` for `R̃` |
| --- | --- | --- | --- | --- |
| Tribonacci | 14,036 | 743 | 17,866 | 28,215 |
| plastic | 71,178 | 9,913 | 217,343 | 2,500,875 |
| golden pump | 412,784 | 61,337 | 1,027,694 | 21,692,853 |
| cube | 1,159,843 | 85,287 | 1,527,120 | 50,394,555 |

**Corpus.** `kernel/box_size_bound_census.mojo`, run on 2026-12-24 over the
4,554 standing specimens, found `states <= N(sigma)` and
`K_V <= N(sigma) − 1` (with `R̃`) on every one. No graph was capped, and
`N_vol < N_box` throughout. The ratio `states / N(sigma)` runs from
3,779 / 190,045 (about 0.020) to 2,493 / 30,444 (about 0.082). This was a local
run; CI runs the 13-specimen slice of the test, not the full census.

*Reading* (probe table).

- `|𝔅| / N_vol` stays between 0.045 and 0.064 on these four specimens. That is
  consistent with growth like the lattice volume, `(1 − mu)^(−2)`, with Lemma 2
  losing a constant factor of about 16 to 22. Finite data does not show that
  the order is sharp.
- The depth does not grow that way. `K_V / |𝔅|` falls from about `5·10^(−3)` to
  `2.5·10^(−4)`, while `K_V log(1/mu)` stays between 0.76 and 1.97, inside
  envelope E7 of [§5.5a](p1b-vertex-coincidence-box-2026-10-02.md#55a-depth-laws-checked-exactly-on-images-of-length-at-most-4).
  Lemma 3 is the place where Theorem E loses.
- **Restated open problem.** Conjecture UH asks to replace Lemma 3's
  graph-size bound, `(1 − mu)^(−2)`, by `a + c / log(1/mu)`, which is
  `≍ (1 − mu)^(−1)`. That is, it asks to save one full power of the contraction
  rate *and* the lattice constant. A proof cannot come from finiteness of `𝔅`
  alone. It needs the cancellation mechanism of
  [§5.6](p1b-vertex-coincidence-box-2026-10-02.md#56-working-the-argument-cancellation-not-shrinkage),
  where hits occur long before the contracting size is small.

**Negative controls this note creates.**

1. Under (a)–(d), a `fails` verdict from `psc.vertex_coincidence` contradicts
   Theorem E. It must be treated as a kernel defect or as a counterexample to
   the imported theorem, never as an expected outcome. The code path and its
   tests stay; nothing is deleted.
2. A closure larger than `N(sigma)` contradicts Lemma 2 **unconditionally**.
3. A recorded `K_V > N(sigma) − 1` contradicts Theorem E.

**Non-claims.**

- No native Lean statement, no proof-bank entry, no change to the ledger,
  `claim_governance.toml` or the TLA surfaces. Independent human review is
  pending.
- The exact Mojo check covers the listed specimens and corpus only. It tests
  Lemmas 1–3 on finite data; it does not prove them.
- Not a bound on the balanced-pair or renewal carriers of P0.3 / #46. Merged PRs
  #725 and #741 bound those by a word-length envelope `W(L)^2` with the same
  shortest-path principle. The geometric envelope here applies to the overlap
  box `𝔅` only.
- Not Conjecture UH, not E7, and not a uniform constant over infinite families.
- The (b) identification is mathematically standard. Its native form (P0.2) is
  merged in #744, but independent review is pending. Until it is accepted, Theorem E is a mathematical corollary, not a native
  receipt.

**Literature.** The finite-graph-plus-contraction principle is that of the
Akiyama–Lee overlap algorithm, already credited in Proposition V's Remarks.
Their Lemma 3.2 is a count of the same kind as Lemma 2, and their Lemma 3.9 is
Lemma 3. The cylinder invariance and the lattice-point count are elementary.
The note claims no novelty beyond the explicit constants for the cubic box
graph and the restated gap. The [literature stop/go
note](ppvc-effective-depth-stop-go-2026-12-24.md) was written on 2026-12-24,
after this one, and records what was read.
