# Liu–Liu PSC: the rigidity mechanism and the role of irreducibility

**Audit date: 16 December 2026.** This is a review of the pinned manuscript, the corresponding formal source and its dependency structure, together with exact algebraic negative controls. It does not report a new Lean build or claim historical priority for the argument.

**Finding.** The proof’s decisive mechanism is a comparison theorem for the growth of finite lattice cycles. Under the irreducible Pisot hypotheses, every nonzero cycle generates the full cycle space under substitution. A geometric argument supplies one cycle with sub-Perron growth. A permanently noncoinciding overlap would supply another cycle with Perron-rate growth. The comparison makes those two behaviours incompatible. The characteristic-polynomial irreducibility hypothesis is used explicitly at several essential steps. [M], [N], [A], [P]

**Companion assessment:** [Novelty, prior art and repository contributions](liu-liu-novelty-contribution-audit-2026-12-16.md). The mechanism identified here is attributed to the pinned upstream proof; this document does not present it as a new repository theorem.

## 1. The question and the exact setting

The spatial dimension is one. The parameter $d$ is the alphabet size, equivalently the dimension of the incidence matrix. These are different notions of dimension.

For a substitution $\sigma$, the column-incidence matrix is
$$
M_{ij}=|\sigma(j)|_i.
$$
The manuscript assumes that its characteristic polynomial is irreducible over $\mathbb Q$, has a real root $\beta>1$, and has all other roots strictly inside the unit circle. Under these hypotheses the matrix is primitive, the degree of $\beta$ is $d$, and the other matrix eigenvalues are exactly its contracting algebraic conjugates.

Let $\ell$ be a positive left Perron eigenvector, used as tile lengths, and let $f$ be the positive right Perron eigenvector normalized by $\sum_i f_i=1$. The theorem concerns the legal two-sided symbolic shift and every suspension with positive Perron lengths. The argument treats nonunit determinants as well as units. [M] (introduction and §2)

“Irreducible” here means irreducibility of the characteristic polynomial over $\mathbb Q$. It does not merely mean irreducibility of the nonnegative matrix as a directed graph. A matrix with every entry positive can still have reducible characteristic polynomial.

## 2. The theorem that replaces the two-letter shortcut

The cycle argument below assumes $d\ge2$. The manuscript treats the one-letter case separately; physical space is one-dimensional throughout.

Encode a labelled lattice edge starting at $u\in\mathbb Z^d$ by $X^u e_i$. Work over
$$
R=\mathbb Q[X_1^{\pm1},\ldots,X_d^{\pm1}],
\qquad F=\operatorname{Frac}(R).
$$
Finite signed edge chains are elements of $R^d$. Their boundary and coefficient norm are
$$
\partial C=\sum_i(X_i-1)C_i,
\qquad
\|C\|_1=\sum_i\sum_u |[X^u]C_i|.
$$
Equal labelled edges are collected before taking the norm. Thus the norm measures surviving disagreement after cancellation.

Substitution is the semilinear operator
$$
SC=J\alpha(C),\qquad
\alpha(X^u)=X^{Mu},\qquad
J_{ij}=\sum_{\sigma(j)=p\,i\,s}X^{[p]}.
$$
The matrix $J$ retains the prefix position of every letter occurrence. In particular, the argument does not replace ordered words by their count vectors. It uses $J(1)=M$ and $\partial S=\alpha\partial$. [M] (§3)

The manuscript’s **Theorem 3.1, cycle comparison**, states that for any fixed finite cycles $C\ne0$ and $D$,
$$
\exists K(C,D)>0\ \forall n\ge0,\qquad
\|S^nD\|_1\le K(C,D)\|S^nC\|_1.
$$
The constant depends on the two cycles but not on $n$. When both cycles are nonzero, exchanging them gives comparison in both directions.

The crucial algebraic input is **Proposition 3.3**:
$$
C,SC,\ldots,S^{d-2}C
$$
are linearly independent over $F$ for every nonzero finite chain $C$. When $C$ is closed, these $d-1$ vectors form a basis of $\ker\partial$.

For $d=2$, the cycle space has dimension one, so a nonzero cycle already spans it. For $d\ge3$, that shortcut disappears. The proof must exclude every proper nonzero forward-invariant subspace of ranks $1,\ldots,d-2$. That exclusion is the general-dimensional contribution within this argument. [M] (Theorem 3.1 and Proposition 3.3); [I]

## 3. The arithmetic obstruction to a small invariant sector

Suppose a forward-invariant $F$-subspace $W$ has dimension $r$, with
$$
1\le r\le d-2.
$$
Clear denominators in a basis to obtain a matrix $B$ over $R$. Invariance gives
$$
J\alpha(B)=BH
$$
for an $r\times r$ matrix $H$ over $F$.

Take the maximal minors of $B$, and remove their common Laurent-polynomial factor. The resulting nonzero primitive vector $Q$ satisfies
$$
(\wedge^r J)\alpha(Q)=aQ.
$$
Here $a$ lies in $R$, not merely in $F$: a denominator in lowest terms would divide every coordinate of $Q$, contradicting the removal of their common factor. Consequently $a(1)$ is rational.

Direct evaluation at $X=1$ is insufficient because every coordinate of $Q$ may vanish there. The proof instead specializes along the formal curve
$$
X_i=\exp(\ell_i t).
$$
Irreducibility makes the coordinates of $\ell$ rationally independent. Distinct lattice monomials therefore have distinct heights $\ell u$; a Vandermonde argument proves that this formal-exponential specialization is injective.

Let $t^k v$, with $v\ne0$, be the first nonzero term of the specialized $Q$. Because $\ell M=\beta\ell$, monomial substitution acts on this curve by $t\mapsto\beta t$. Taking the first nonzero coefficient gives
$$
\beta^k(\wedge^r M)v=a(1)v.
$$
The eigenvalues of $\wedge^rM$ are products of $r$ conjugates of $\beta$. Thus
$$
a(1)=\beta^k\theta_1\cdots\theta_r
$$
for suitable conjugates, and this number is nonzero. [M] (Proposition 3.3); [L], [N]

### The missing-conjugate argument

The expression involves at most $r+1\le d-1$ distinct roots, counting $\beta$. Since the minimal polynomial has degree $d$, some conjugate $\gamma$ is missing. Choose a Galois automorphism sending $\gamma$ to $\beta$.

Every root actually appearing in the expression is sent to a root other than $\beta$, hence to one of modulus less than one. The image of the product has modulus less than one. But the product is a nonzero algebraic integer. If it were rational, it would be a nonzero integer and would be fixed by the automorphism. This is impossible.

This is **Lemma 3.2**, and it is where full-degree irreducibility and Pisot contraction meet decisively. The conclusion excludes the hypothesized invariant sector. A first linear dependence among $C,SC,\ldots,S^{d-2}C$ would generate exactly such a sector, so the cyclic-basis result follows. [M] (Lemma 3.2); [A], [P]

The rank bound is exact. The cycle space itself is an invariant space of rank $d-1$. At that rank the omitted-conjugate argument need not apply; products involving all roots can give the rational integer $\det M$.

Injectivity of physical height does not assert that its image is discrete. The argument separates finitely many monomials at a time; it does not treat the projection of the full population lattice as a discrete real lattice.

### The formal implementation

The Lean proof packages the determinant data into a tensor eigenline. Its product lemma allows repeated conjugates, so this encoding still gives the needed arithmetic contradiction.

In **General20.no_small_stable_columns**, the hypothesis
$$
\operatorname{minpoly}_{\mathbb Q}(\beta)
=
\operatorname{charpoly}(J(1))
$$
is explicit. It is consumed in the proof to identify the full matrix spectrum with the conjugates and to derive the degree bound. It is not merely carried along unused. **Algebra.leadingVector_equation** supplies the first nonzero Taylor-coefficient equation, and the proof then invokes the general omitted-conjugate obstruction. [N], [L], [P], [A]

## 4. Why field spanning is not enough

Expressing $D$ in the cyclic basis and clearing denominators gives
$$
AD=\sum_{j=0}^{d-2}U_jS^jC
$$
with $A\ne0$. After $n$ substitutions,
$$
\alpha^n(A)S^nD
=\sum_{j=0}^{d-2}\alpha^n(U_j)S^{n+j}C.
$$
One cannot simply divide norms by a polynomial. A separate uniform estimate is necessary.

The manuscript’s **Lemma 3.4** proves
$$
\|S^nD\|_1\le H(A,D)\|\alpha^n(A)S^nD\|_1.
$$
All edges of $S^nD$ lie in a physical-height interval obtained by scaling a fixed interval by $\beta^n$. Injectivity of $u\mapsto\ell u$ gives $A$ a unique monomial of least height. Write
$$
A=cX^z(1+E),
$$
where every term of $E$ has strictly positive height. A finite geometric-series inverse
$$
V=c^{-1}X^{-z}\sum_{j=0}^{m-1}(-E)^j
$$
can be chosen so its remainder shifts the chain entirely beyond that interval. The same $m$ works after every substitution because the interval width and the remainder shifts scale by the same factor $\beta^n$.

Projection back into the interval is contractive for the coefficient norm. Combining this division estimate with the elementary bound on the growth of $S^j$ proves cycle comparison. This step uses one-dimensional physical height, while the cycle space can have arbitrarily large finite dimension. [M] (Lemma 3.4 and proof of Theorem 3.1); [F]

## 5. The geometry supplies incompatible growth rates

Bounded discrepancy gives a continuous transfer function and a torus phase. The proof retains phases at every ancestral level, producing a compact abelian phase group. Passing to histories makes inflation invertible even when $|\det M|>1$. The manuscript’s Lemma 4.1 proves that almost every phase fibre consists of a fixed finite number $c$ of histories, with no common labelled tile between distinct regular histories. [M] (§4)

### A fixed cycle with sub-Perron growth

Take the closure of tuples enumerating complete typical fibres. Two limiting tuples at an exceptional phase have different labelled endpoint multiplicities.

The proof does not assume such a discrepancy without justification. If all local endpoint-count observations descended continuously to the compact phase group, recurrence, finite possible gaps and integer-valued multiplicities would force a periodic marked endpoint set. Its letter densities are proportional to $f_1,\ldots,f_d$. Their rational independence excludes that periodicity.

This geometric use of irreducibility has a specific formal witness. In AlgebraPacketFrequencies.lean, **actual_packet_marked_densities** obtains rational linear independence of the densities $cf_i/(\ell f)$ through **native_right_perron_independent**. Then **actual_packet_marked_aperiodicity** invokes **independent_densities_exclude_period** for the actual labelled superposition of the rows. This is the complete-packet argument, not merely a claim that an individual row is aperiodic. [Q]

A compact mismatch detector has measure zero for every invariant probability on the space of paired tuples. Compactness of empirical measures upgrades this fact to uniform zero time density. Choosing two cuts outside the detector makes the crossing parent tiles match with multiplicity. The difference of the intervening chains is therefore a closed cycle. The exceptional discrepancy makes it nonzero.

Matching parent tails cancel at every inflation, so the mismatch-density estimate gives
$$
\|S^nC\|_1=o(\beta^n).
$$
The cycle and the cuts are fixed before $n$ varies. This is an existence argument derived from actual labelled tile observations. [M] (Lemmas 5.2–5.3 and §5.2); [O]

### A fast cycle from a permanently noncoinciding overlap

If $c>1$, two distinct regular histories contain overlapping parent tiles. Their descendants cannot coincide in both position and label at any level; otherwise the inflated histories would share a tile.

Embed the two parents into a finite closed lattice chain $D$. The auxiliary words used for the embedding need not be legal language factors. Weight the descendants of one parent by their intersection lengths with the inflated original overlap. The other parent contributes no matching labelled edges there. This yields
$$
\|S^nD\|_1\ge c_0\beta^n
$$
for some fixed $c_0>0$.

Cycle comparison would instead make this norm $o(\beta^n)$. Hence $c=1$. Group characters then provide the spectral conclusion. [M] (§5.3 and §6); [V], [R], [H]

The formal source also isolates a direct overlap endpoint: given cycle comparison and a nonzero slow cycle, **exists_common_descendant_of_small_cycle** proves that every positively overlapping, population-positioned pair of parents has an identical positioned letter at some common substitution level. Its conclusion includes the actual level and positioned letter existentially. It does not provide a uniform algorithmic budget. [G]

## 6. The formal dependency map

The following are proof-bearing declarations in the pinned PaperLib source. Module names and declaration names are distinguished. General20, Algebra and GeneralAlgebra are namespaces under PaperLib.Pisot; the native declarations lie under PaperLib.Pisot.Native, including the nested NativeTorusLift namespace.

| Mathematical step | Module and declaration |
|---|---|
| A low-rank stable column family is impossible | General20/NoSmall.lean: General20.no_small_stable_columns |
| Extract the first nonzero Taylor coefficient | AlgebraLeading.lean: Algebra.leadingVector_equation |
| Exclude a rational product with an omitted conjugate | AlgebraArithmetic.lean: Algebra.conjugateProduct_ne_rat_of_omitted |
| Incorporate a power of $\beta$ and the degree bound | GeneralProduct.lean: GeneralAlgebra.power_mul_conjugateProduct_ne_rat |
| Obtain the first $d-1$ independent iterates | NativeIndependent.lean: native_initial_iterates_fraction_independent |
| Turn independence into coefficient-norm comparison | NativeFiniteComparison.lean: native_cycle_comparison_from_finite_independence |
| Construct the nonzero slow cycle from observed packets | NativeObservedCycle.lean: exists_small_cycle_of_observed_packet_pair |
| Construct a fast cycle from persistent disjoint descendants | NativeFast.lean: fast_cycle_of_disjoint_parents |
| Force an actual common positioned descendant | CycleComparisonGrowth.lean: exists_common_descendant_of_small_cycle |
| Exclude typical packet rank greater than one | NativePacketRank.lean: native_packet_rank_le_one |
| Obtain almost-everywhere singleton history fibres | NativeHistoryRank.lean: NativeTorusLift.ae_history_fibre_encard_one |

The general route uses arbitrary finite index types and alphabet size. The arithmetic obstruction is not a ternary theorem silently reused outside its scope. Source links for the complete map are listed below. [N], [L], [A], [P], [I], [F], [O], [V], [G], [R], [H]

## 7. Irreducibility audit

| Consequence of irreducibility | Specific work it performs |
|---|---|
| Degree of $\beta$ equals $d$; all roots form one Galois orbit | Supplies the omitted conjugate and an automorphism taking it to $\beta$. |
| Rational independence of the Perron lengths | Makes physical height injective on $\mathbb Z^d$, the formal exponential injective, and the least-height monomial unique. |
| Rational independence of the Perron frequencies | Rules out a periodic complete-fibre endpoint-count pattern, forcing an exceptional discrepancy and a nonzero slow cycle. |
| Nonzero determinant | Makes the lattice substitution injective and permits extension of its monomial map to the fraction field. |
| Irreducibility together with the remaining Pisot hypotheses | Gives primitivity; irreducibility supplies separability, while the Pisot root conditions supply contraction. These consequences establish the dynamical setup and bounded discrepancy but do not replace the main rigidity argument. |

Thus the proof uses irreducibility in both its algebraic and geometric halves. It does not simply assume Perron growth and infer coincidence. [M] (introduction, §3 and §5.1); [N], [P]

Two direct formal uses are particularly easy to inspect. In NativePerron.lean, perron_coordinates_independent passes the actual irreducibility conjunct hPisot.1 to Perron.independent_of_irreducible_charpoly; physicalHeight_injective then consumes the resulting coordinate independence (lines 55–73). In NativeNoSmall.lean, the equality between the minimal polynomial of the complex Perron root and the augmented prefix-matrix characteristic polynomial explicitly passes hP.1 to Perron.minpoly_eq_charpoly (lines 70–85). These are proof steps using the hypothesis, not merely theorem signatures mentioning it. [E], [U], [D]

## 8. Reducible controls and the necessary qualification

### Thue–Morse: the comparison theorem fails explicitly

Consider
$$
\sigma(a)=ab,\qquad \sigma(b)=ba,\qquad
M=\begin{pmatrix}1&1\\1&1\end{pmatrix}.
$$
This matrix is positive, but $\chi_M(t)=t(t-2)$. The Perron number $2$ is Pisot; the characteristic polynomial is reducible and the matrix is singular.

With Laurent variables $X,Y$,
$$
\alpha(X)=\alpha(Y)=XY,\qquad
J=\begin{pmatrix}1&Y\\X&1\end{pmatrix}.
$$
Let
$$
D=(1-Y,\;X-1),\qquad C=(X-Y)D.
$$
Both are nonzero closed chains. Direct algebra gives
$$
SD=(1-XY)D,\qquad \|SD\|_1=8,
$$
but
$$
SC=\alpha(X-Y)SD=0.
$$
Therefore no comparison constant can make $\|SD\|_1\le K\|SC\|_1$. The general cycle-comparison conclusion fails already at the first iterate.

These identities were checked by exact symbolic polynomial arithmetic in this audit. The failure is structural: $\ell=(1,1)$ identifies distinct lattice positions, and the monomial substitution kills $X-Y$. Thue–Morse also has a continuous spectral component; the cited primary article discusses it as a nonunit example. [B] (§5)

### Dropping only one conjunct may leave no reducible example

PaperLib’s native root predicate requires the other roots to satisfy
$$
0<|z|<1.
$$
The predicate is stated in the pinned Target.lean module. [T]
If primitivity and this strict, nonzero full-spectrum condition are retained, dropping only the explicit characteristic-polynomial irreducibility conjunct cannot produce a reducible integer matrix.

Indeed, let $p_\beta$ be the minimal polynomial of the simple Perron root and factor the monic integer characteristic polynomial as $p_\beta q$. If $q$ were nonconstant, all its roots would be nonzero and strictly inside the unit circle. Its constant coefficient would then be a nonzero integer of absolute value strictly less than one, which is impossible. Thus $q=1$.

If zero roots are allowed, any additional irreducible factor must instead be $t$; Thue–Morse illustrates this singular possibility. “Irreducibility is used” and “a particular formulation can derive irreducibility from its other assumptions” are compatible statements. The exact predicate matters.

### An invertible reducible Pisot control

A broader Pisot example is twisted Fibonacci:
$$
a\mapsto ab,\quad
\bar a\mapsto\bar a\bar b,\quad
b\mapsto\bar a,\quad
\bar b\mapsto a.
$$
Exact characteristic-polynomial calculation gives
$$
\chi_M(t)=(t^2-t-1)(t^2-t+1),\qquad \det M=-1.
$$
Its Perron root is the golden ratio, but the second factor has roots on the unit circle. Baake and Strungaru describe its mixed spectrum and almost-everywhere two-to-one extension of Fibonacci in §3. It shows that an invertible matrix with a Pisot Perron number is insufficient. It also violates the strict condition on all other matrix roots, so it is not a counterexample to that stronger conjunction. [B]

## 9. Assessment and limits

The identified argument is substantive: arithmetic excludes smaller invariant cancellation sectors; finite-height division converts that algebra into uniform growth comparison; complete-fibre geometry produces a slow cycle; persistent disagreement would produce a fast one. The irreducibility dependencies are explicit and the reducible algebraic control fails where expected.

The audit inspected the pinned manuscript and proof dependencies and checked the displayed counterexample algebra. It did not rerun the Lean toolchain, independently reprove every imported library result, establish a historical priority claim, or extract a uniform executable coincidence bound. The result should therefore be described as a source-grounded mechanism and hypothesis audit, alongside the separately recorded kernel-verification evidence.

## Primary sources

All PaperLib links below refer to commit c563da3cfb34c6d5f92a43ef54308b0029b3ff4e. The manuscript is pinned independently.

[M]: https://github.com/smilexiaoyu/pisot-substitution-paper/blob/df590834239dcfa8c9e170946674a1c7f51c48e6/main.tex
[N]: https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/General20/NoSmall.lean
[L]: https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/AlgebraLeading.lean
[A]: https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/AlgebraArithmetic.lean
[P]: https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/GeneralProduct.lean
[I]: https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/NativeIndependent.lean
[F]: https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/NativeFiniteComparison.lean
[O]: https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/NativeObservedCycle.lean
[V]: https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/NativeFast.lean
[G]: https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/CycleComparisonGrowth.lean
[R]: https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/NativePacketRank.lean
[H]: https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/NativeHistoryRank.lean
[B]: https://link.springer.com/article/10.1007/s11005-021-01399-w
[Q]: https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/AlgebraPacketFrequencies.lean
[T]: https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/Target.lean
[E]: https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/NativePerron.lean
[U]: https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/NativeNoSmall.lean
[D]: https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/Perron.lean

- **M:** Liu–Liu, manuscript, especially Theorem 3.1, Lemma 3.2, Proposition 3.3, Lemma 3.4, Lemma 4.1 and Theorem 5.1. Relevant source ranges are lines 140–288, 313–329, 389–429 and 449–658.
- **N, L, A, P:** Formal arithmetic and leading-term obstruction.
- **I, F:** Formal independence and coefficient-norm comparison.
- **O, V, G:** Formal slow cycle, fast cycle and actual common descendant.
- **R, H:** Formal packet-rank and almost-everywhere history-fibre conclusions.
- **Q:** Actual packet densities and the irreducibility-based exclusion of a period.
- **T:** Exact native hypotheses and target definitions.
- **E, U, D:** Direct consumption of characteristic-polynomial irreducibility for Perron-coordinate independence and full algebraic degree.
- **B:** Michael Baake and Nicolae Strungaru, “Eberlein decomposition for PV inflation systems,” Letters in Mathematical Physics 111, article 59 (2021), especially §§3 and 5.
