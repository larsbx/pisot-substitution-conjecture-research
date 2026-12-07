# C4 priority 1: continuous circle eigenphases detect regional proximality

Date: 2026-12-07. Base: main `d438bae41a64dab97dcdf0978f15c43c3d44df35`,
with the December 6 C4 twin-transport and December 7
actual-stack bonding candidates, now included as unchanged prerequisite archives in the integration PR. This increment does not modify any
governed claim or replace those source candidates.

**Local acceptance boundary:** the general theorem
`Psc.C4PhaseDetection.detects` is kernel-certified, including all 32
standard-axiom receipts. The literal-hull specialization and the five
downstream actual-stack consumers are proposed source bindings, not
freshly elaborated endpoints. The separate main-hull dependency replay
was stopped after two of 37 exact project modules passed (76.7 s and
81.9 s); this is an infrastructure/throughput boundary, not a mathematical
counterexample. The previous stack candidate's source and 47 historical
receipts remain byte-matched. See `local-generic-replay-receipts.txt`.

## Work shown

### Assumptions and hypotheses

The analytical theorem is for a compact Hausdorff uniform space $X$
with a jointly continuous real flow  $T_t$ and dense orbit at every point.
For any pair $x,y$, its hypothesis is equality at $x,y$ of every
continuous $p:X\to\mathbb R/\mathbb Z$ satisfying
$p(T_tz)=p(z)+\eta t\bmod 1$ for some real $η$.
No Pisot, rank, Meyer, recognition, invariant-measure, or maximal
equicontinuous factor hypothesis enters the analytical theorem.

The intended actual-hull binding uses the existing compact Hausdorff
local hull, its actual compatible uniformity, literal supertile primitivity
and expansion $1<\beta$. The downstream fibre and stack statements
retain exactly the established Pisot data, bijective inflation,
irreducibility, and rank-two assumptions where applicable.

### Derivation / reduction

**Invariant measure.** Fix a point and integrate each continuous real
compactly-supported function along its orbit during $[0,n+1]$,
dividing by $n+1$. All such means are bounded by the uniform norm.
Translation changes only the two end integrals, giving discrepancy
at most (2\|f\|_\infty |s|/$n+1$), with no restriction on the sign or
rationality of (s). A single ultrafilter extending the tail filter
defines a positive linear normalized functional. Riesz representation
produces a regular probability. Uniqueness of the represented functional
and the end-integral estimate give invariance under all translations.

**Open invariant relation.** If regional proximality fails, choose an
entourage $E$ witnessing failure and put
$$
R=\bigcup_{t\in\mathbb R}(T_t\times T_t)^{-1}(\operatorname{int}E).
$$
It is open, diagonal-containing and exactly invariant. With
$R_z=\{w:(z,w)\in R\}$, a whole open neighbourhood (V) of (y)
lies in $R_y\setminus R_x$: take $R_y\cap(\operatorname{int}E)_y$.
This invokes the negated entourage witness on the original (x) and
each (w\in V), not only on $x,y$.

**Continuous Hilbert observable.** Compact inside approximations of
open sections and the generalized tube lemma show lower
semicontinuity of $z\mapsto\mu(R_z)$. This mass is invariant, hence
constant by minimality. The same compact inside approximations then
give $\mu(R_z\triangle R_{z'})\to0$ as $z'\to z$. The actual
indicator $v(z)=1_{R_z}\in L^2(X,\mu;\mathbb C)$ is continuous.
Pullback along $T_{-t}$ is a linear isometry $U_t$, with
$U_{s+t}=U_sU_t$ and $v(T_tz)=U_tv(z)$. Every nonempty open set has
positive measure: finitely many translates cover the compact minimal
space. Thus (V) gives $v(x)\ne v(y)$.

**Compact covariance and joint eigenvectors.** Define
$$
K=\int_X \operatorname{rankOne}_{\mathbb C}(v(z),v(z))\,d\mu(z).
$$
Its norm-continuous integrand consists of rank-one compact operators.
The operator-norm closed convex set of compact operators contains its
integral. The inner-product identity for rank-one operators gives
symmetry; using invariance and isometry shows $KU_t=U_tK$.
For $d=v(x)-v(y)\ne0$, strict positivity
$$
\langle d,Kd\rangle=\int_X |\langle v(z),d\rangle|^2\,d\mu(z)>0
$$
holds: at least one of the coefficients at $x,y$ is nonzero, and
full support gives positive integral of the continuous nonnegative
integrand. Each nonzero covariance eigenspace is finite-dimensional.
On it the commuting symmetric components
$U_t+U_{-t}$ and $i(U_t-U_{-t})$ span via simultaneous
diagonalization. Their common eigenvectors are common eigenvectors of
each $U_t$.

**Actual continuous circle phase.** For a joint eigenvector (w),
$\phi(z)=\langle w,v(z)\rangle$ is continuous. Its modulus is
invariant, hence constant; it is either identically zero or has
positive constant modulus. In the latter case, normalization gives
a continuous circle-valued function. The circle homeomorphism
identifies it with an additive period-one phase; translation adds a
continuous additive character $b(t)\in\mathbb R/\mathbb Z$.
Lift (b) through the covering \(\mathbb R\to\mathbb R/\mathbb Z\)
starting at zero. Uniqueness makes each translated-and-subtracted
lift equal to the original lift, so the continuous lift is additive,
hence real-linear. This supplies an actual real-frequency phase,
not a merely measurable eigenfunction or an assumed frequency.

**Separation.** Equality of all continuous real-frequency phases
implies that (d) is annihilated by all common eigenvectors and
therefore orthogonal to every nonzero covariance eigenspace.
The vector (Kd) is also orthogonal to the zero eigenspace by
symmetry. The compact self-adjoint spectral theorem says that the
orthogonal complement of the supremum of all eigenspaces is trivial.
Consequently $Kd=0$, contradicting strict positivity. Thus the
failure of regional proximality is impossible.

### Evidence and replay

Exact Lean pin: `leanprover/lean4:v4.34.0-rc2`, Mathlib
`4edb0dbaa3b3cf729d86d1e2f035474d5ae2ac09`. Run the generic replay
independently using

```sh
bash archive/2026-12-07/c4-eigenphase-detection/replay-generic.sh \
  /path/to/pinned/PscVerif /fresh/output/generic
```

The local generic replay compiled the exact archived 980-line source plus
the audit statements in one clean translation unit using only pinned
Mathlib imports. All 32 receipts passed; the accepted axiom set is
`propext, Classical.choice, Quot.sound`. Both negative controls are
included in this audit.

The direct specialization to the actual main-branch hull is independently
replayable (without the old stack archive):

```sh
bash archive/2026-12-07/c4-eigenphase-detection/replay-literal-hull.sh \
  /path/to/pinned/PscVerif /fresh/output/literal
```

It consumes the actual `LocalHull`, its compact/T2 topology,
`hullUniformity`, literal `window_occurs` primitivity, and the joint
translation laws. Two source comparisons passed: the actual and generic
regional-proximality predicates have identical right-hand sides (up to
whitespace), and `dense_actual_translate` has the same proof body
(up to whitespace) as the historical `C4PartnerTransport.dense_translate`.
Neither comparison is credited as a kernel receipt for the adapter.

The full source-bound replay invokes the literal-hull and previously
delivered exact-stack replays, checks all expected standard-axiom
receipts, and checks the five actual consumers against their fresh output.
It uses the included, unchanged stack-bonding and twin-transport sources from the previously delivered patch
(SHA-256 `0199ff010d35a0777b3c671ee6ae15366333dd2c039f176b6c5866e326eddf5b`):

```sh
bash archive/2026-12-07/c4-eigenphase-detection/replay.sh \
  /path/to/pinned/PscVerif /fresh/output/actual
```

Replay receipts are described in the local verification record.
The literal-hull and actual-stack adapters remain unverified by a fresh kernel replay.
This is deductive Lean code; no new canonical executable census or
arithmetic algorithm is introduced. The existing Mojo-first research
replays are unchanged and not credited as rerun.

### Negative controls

* A null singleton can distinguish literal sets while their two
  indicators are equal in $L^2$. This is why a full open
  neighbourhood and full support, not just $y\notin R_x$, are used.
* Covariance need not be injective on the entire Hilbert space:
  its strict positivity is proved only on a nonzero difference of
  two realized observable values. Repeated values give zero.
* The zero spectral eigenspace must be included: orthogonality of
  (Kd) there follows from symmetry, not finite-dimensionality.
* Zero coefficients are handled before circle normalization.
* The atTop averaging estimate covers negative real shifts and the
  covering-lift proof rules out a discontinuous choice of character lift.

### Non-claims / remaining gaps

[Literature stop/go and hypothesis transfer](../../../docs/c4-eigenphase-detection-stop-go-2026-12-07.md).

The mathematical result is a formalization of the standard real-flow
regional proximality detection theorem; it is not a novelty claim.
The local-hull and imported-archive binding must still be replayed against the *actual* project
sources. The general theorem itself is closed; the actual consumer has an explicit
source proof, not a new abstract hypothesis, but no fresh actual-stack or
cohomology receipt is claimed. The nonunit/extra-spectrum exclusion at the actual
stack remains a separate priority; this increment does not establish
C4, the general rank-two theorem, BH, A1′, H4 recognition, or the
Pisot substitution conjecture.
