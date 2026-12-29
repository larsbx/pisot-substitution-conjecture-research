# Parameter family stop/go — November 14, 2026

**Decision: redirect the proposed root-nullity search.** The family below is
primitive irreducible nonunit Pisot, but its parameters `k >= 2` already admit
short strong-coincidence witnesses using an existing repository argument.
The useful remaining candidate is finite actual forward reachability. The
bounded identification screen below found no applicable all-parameter import;
broader conjugacy questions remain recorded without a novelty claim.
Published trace-bound coverage already supplies PDS for `k=1,2`; the
substantive infinite-extension question starts at `k>=3`.

This note records a feasibility and literature review. The displayed algebra
and word identities were hand-derived and independently checked by a second
agent. They were not Lean-compiled, tested by a new executable, or accepted as
new governed claims. The current named-termination acceptance remains separate.

## Proposed family and exact arithmetic

For an integer `k >= 1`, with ordinary word repetition, define

\[
\sigma_k(0)=1,\qquad\sigma_k(1)=0\,1^k\,2,\qquad\sigma_k(2)=001.
\]

The `k=1` member is the named fixture `1/012/001`. Its source-column incidence
matrix and square are

\[
M_k=\begin{pmatrix}0&1&2\\1&k&1\\0&1&0\end{pmatrix},\qquad
M_k^2=\begin{pmatrix}1&k+2&1\\k&k^2+2&k+2\\1&k&1\end{pmatrix}>0.
\]

Thus it is primitive. Its determinant is `2`, and its characteristic polynomial
is `f_k(x)=x^3-kx^2-2x-2`. The only possible rational roots are `±1, ±2`, with
values `-k-3`, `-k-1`, `2-4k`, `-4k-6`; none is zero. The cubic is irreducible.
Its discriminant is

\[
\Delta_k=-8k^3+4k^2-72k-76=-4(2k^3-k^2+18k+19)<0.
\]

There is one real root `beta_k`, greater than `2` because `f_k(2)<0`, and a
complex-conjugate pair. Their squared modulus is `2/beta_k<1` by Vieta.
This verifies the Pisot and nonunit conditions throughout the stated range.
The boundary `k=0` has its real root below `2`, so that boundary cannot inherit
the Pisot conclusion.

## Coincidence already has a short route

Put `A=0 1^k 2` and `B=001`. The complete second iterates are

\[
\sigma_k^2(0)=A,\quad \sigma_k^2(1)=1A^kB,\quad \sigma_k^2(2)=11A.
\]

For every `k >= 3`, their prefixes of length three are `011`, `101`, `110`.
All have Parikh vector `(1,2,0)`, and their next letter is `1`. Hence one
simultaneous three-letter prefix coincidence occurs at depth two.

For every `k >= 2`, including the boundary `k=2`, the following pairwise
witnesses suffice:

| Pair | Substitution depth | Equal-Parikh prefixes | Common next letter |
| --- | ---: | --- | ---: |
| `1,2` | 1 | empty / empty | 0 |
| `0,1` | 2 | `01` / `10` | 1 |
| `0,2` | 3 | `10` / `01` | 1 |

The last row uses `sigma_k^3(0)=sigma_k^2(1)` and
`sigma_k^3(2)=sigma_k^2(0) sigma_k^2(0) sigma_k^2(1)`: the same witness is
read inside the initial blocks. This includes literal word order and does
not extrapolate from finitely many parameters.

The mechanism is existing repository material:
`docs/p1a-a1-prime-2026-10-05.md`, §3c.2 **Lemma L_y**, proves the `xy/yx`
prefix witness when `sigma(x)=y`, `sigma(y)=x y^r c`, `r>=2`; §3c **Lemma T**
is the prefix-transfer argument. Their proofs specialize here even though
the complete F1/F2 family definitions do not. No novelty claim is made.

The existing formal consumer in `proof/PscVerif/PscVerif/StrictSystem.lean` is

```lean
theorem no_strictSystem_of_strongCoincidence {s : α → List α}
    (hw : ∀ c c', c ≠ c' → StrongCoincidenceWitness s c c')
    (C : Finset (List α × List α)) : ¬ StrictSystem s C
```

Parameterizing the witnesses would therefore supply strict exclusion without
constructing a new inverse-overlap graph. The `k=1` base case has its own
historical accepted geometric proof; this note does not transfer that receipt
to the uncompiled family specialization.

## Proportional primary-source review

1. **Barge, Pure discrete spectrum for a class of one-dimensional substitution
   tiling systems**, [arXiv:1403.7826v2](https://arxiv.org/html/1403.7826v2),
   Theorem 3.13 and Remark 3.14. The theorem requires primitive Pisot inflation,
   injective initial letters, and constant or eventually constant final
   letters. These requirements cannot be replaced by a common suffix alone.

2. **Barge, The Pisot Conjecture for beta-substitutions**,
   [arXiv:1505.04408v2](https://arxiv.org/html/1505.04408v2), Theorem 15.
   The PDS result concerns the actual substitution arising from the
   beta-transformation. It does not cover every substitution having the same
   characteristic polynomial.

3. **Minervino and Thuswaldner, The geometry of non-unit Pisot substitutions**,
   [publisher PDF](https://www.numdam.org/item/10.5802/aif.2884.pdf),
   Definition 2.1, §8.2 and Theorem 9.10. Strong coincidence gives
   measure-disjoint subtiles in the nonunit representation; the stated tiling
   theorem also requires geometric property `(F)`. The actual prefix-tile and
   measure identifications must be proved before importing measure conclusions.
   Strong coincidence is not silently promoted to PDS.

4. **Barge, Štimac and Williams, Pure discrete spectrum in substitution tiling
   spaces**, [author PDF](https://web.math.pmf.unizg.hr/~sonja/PDSfinal.pdf),
   §3, Theorem 3.2 and Corollary 2. Termination with coincidence includes finite
   irreducible-factor closure and productivity of every factor. For irreducible
   Pisot substitutions, one unequal-letter swap seed satisfying this complete
   condition suffices for tiling PDS. Finiteness remains a separate obligation.

5. **Akiyama, Gähler and Lee, Determining pure discrete spectrum for some
   self-affine tilings**, [publisher PDF](https://dmtcs.episciences.org/en/articles/2089/download),
   Proposition 2.2, pp. 307–309. Primitive irreducible cubic Pisot substitutions
   of trace at most `2` have PDS, including nonunits. Here `tr(M_k)=k`, so this
   covers `k=1,2`, but not the infinite `k>=3` range. It does not supply this
   repository's literal forward-carrier certificate. The source was already
   recorded in `docs/p1b-catch-up-free-ppvc-2026-10-07.md`, §3.

6. **Gohlke, Mitchell, Rust and Samuel, Rauzy fractals of random substitutions**,
   *Advances in Mathematics* 485 (2026), 110713,
   [publisher PDF at the authors' university](https://pure-oai.bham.ac.uk/ws/files/284512886/GohlkeP2025Rauzy.pdf),
   Corollary 6.5, p. 48. The compatible-collection criterion requires
   unimodularity and an enveloping Rauzy-volume bound. Here `det(M_k)=2`,
   and no required volume bound has been established. Question 8.5, p. 57,
   presents related mixture-volume control as an open direction, not an
   automatic transfer between word orderings.

The bounded screen included the literal family, its notation `(b,ab^kc,aab)`,
the exact parameterized cubic, and relevant cubic/nonunit results. It found
no applicable theorem for the entire `k>=3` range. This records the search
outcome, not an exhaustive absence theorem. The proportional gate permits
the scoped forward-closure target below; later source identifications should
be reused if discovered.

## Prior coverage and conjugacy screen

**December 12 continuation.** The [cohomological corollary and end-to-end native Lean candidate](c4-family-nonconjugacy-2026-12-12.md) now excludes all tiling-space homeomorphisms and symbolic shift conjugacies to the canonical greedy beta-substitution at every positive parameter. At k=1 the actual greedy comparator has five letters, not the three-letter same-cubic companion. The older one-step screen below is retained as historical evidence, not the remaining status of this specific comparison.

The candidate is not literally one of the inspected catch-up-free A–D or
F1/F2 normal forms: its image `001` differs from their prescribed run-ending
words. In the determinant-two parity description, the odd letters are `0,2`,
and the proper prefix `00` has even parity; catch-up-free family conclusions
must not be assigned by resemblance. The November 4 forward/reversed run
families have different literal images and incidence polynomials. This screen
establishes no exhaustive nonconjugacy theorem.

The candidate's first- and last-letter maps are `(1,0,0)` and `(1,2,1)`.
Every positive power has image size two. Consequently powers, relabelling and
reversal do not directly satisfy the Barge endpoint condition; there is no
common nonempty prefix or suffix of the powered images for the standard
common-word rotation shortcut.

For `k>=2`, `f_k(k)<0<f_k(k+1)` and the finite greedy digit sequence of `1`
is `(k,2,2)`: the first remainder is `beta_k-k`, its next product is
`beta_k(beta_k-k)=2+2/beta_k`, and the remaining products give digit `2`
followed by zero remainder.
The standard beta-substitution is `psi_k=(0^k1,002,00)`. Shared polynomial
data supplies no conjugacy. There is a precise elementary obstruction to
literal **one-step nonerasing** word-morphism intertwiners:

- If `h sigma_k = psi_k h`, put `q(a)=last(h(a))`. Then
  `q L_sigma = L_psi q`, with `L_sigma=(1,2,1)` and `L_psi=(1,2,0)`.
  The two-cycle `1<->2` forces `q(1)=L_psi^2(q(1))`, impossible because
  the square of that three-cycle has no fixed point.
- If `g psi_k = sigma_k g`, put `p(a)=first(g(a))`. Then
  `p F_psi = F_sigma p`, where `F_psi=(0,0,0)` and `F_sigma=(1,0,0)`.
  At `0` this forces `p(0)=F_sigma(p(0))`, but `F_sigma` has no fixed point.

Thus a nonerasing one-step factorization `sigma_k=uv`, `psi_k=vu` is also
impossible: it would give `v sigma_k = psi_k v`. These are hand-checked
identities, not compiled theorems. They do **not** establish dynamical
nonconjugacy. Powers, shifted word identities, return substitutions and more
general symbolic or tiling conjugacies remain unresolved. Prior coverage
must be rechecked if such an identification is found.

The companion `0->1, 1->02 1^k, 2->001` is a useful stopping control: every
image ends in `1`, so every inflated nonempty balanced pair has terminal diagonal
factor `(1,1)`. Its strict exclusion needs no new root-nullity machinery.

## First actual child rows and the path quantifier

For `k>=2`, the following hand-derived reductions are complete minimal
balanced factorizations, independently checked with their original ordering:

\[
\operatorname{Red}(\sigma_k(01),\sigma_k(10))=
[(10,01),\underbrace{(1,1),\ldots,(1,1)}_{k-1},(12,21)],
\]

\[
\operatorname{Red}(\sigma_k(12),\sigma_k(21))=
[(0,0),(1^k2001,0101^k2)].
\]

In the first row, the initial factor occupies `[0,2)`, the singleton at
factor ordinal `j` occupies `[j+1,j+2)` for `1<=j<=k-1`, and the last
factor, ordinal `k`, occupies `[k+1,k+3)`. Concatenation recovers both
inflated words. The unequal-letter swap factors have no balanced proper
nonempty prefix, and each singleton is minimal.

In the second row, the remaining factor has ordinal `1`, interval `[1,k+5)`
and length `k+4`. Its two words have Parikh vector `(2,k+1,1)`. For prefix
lengths `1<=r<=k`, its top word has no `0` while the bottom word does. For
`k+1<=r<=k+3`, the top contains `2` while the bottom does not. These exhaust
all proper nonempty prefixes, proving that the remaining factor is
irreducible. Both displayed rows therefore retain every child occurrence.

The source definition in `Descendants.lean` makes `ChildNC` require a
noncoincident **parent**; coincident targets are permitted and terminal.
Swapping tracks in the first row gives a genuine reachable two-cycle
`(01,10) -> (10,01) -> (01,10)`, alongside the immediate `(1,1)` exits.
Thus an infinite walk through noncoincident states can coexist with a path
to coincidence. The cycle is not a closed nonproductive component, and
these two rows do not form a complete forward carrier. This illustrates the
path quantifier without claiming finite closure or family Lean acceptance.

## Narrow next obligation and scope

**Stop the proposed new root-nullity search for this family.** Reuse the
short existing coincidence mechanism. After the proportional screen above,
the precise further target is: for every `k>=2`, prove
finite actual `ChildNC` reachability from `([0,1],[1,0])`. A parameter-dependent
finite carrier and bound are sufficient. Its membership proof must include
the seed and every actual child, with ordered words and complete reduction.
No new census, fixed parameter sample or resource cap supplies this theorem.
The clean all-`k>=2` statement may retain `k=2` as a known-PDS control;
research priority is the unbounded `k>=3` extension.

The existing finite-productivity bridge can then combine finiteness with
strict exclusion. A spectral consequence would additionally retain the exact
published bridge and its hypotheses. This remains a family forward-closure
target; universal A1′, BH, C4, G1, #84 and PSC are unchanged. This note adds no executable implementation or governed status change;
merge decisions remain with the user.
