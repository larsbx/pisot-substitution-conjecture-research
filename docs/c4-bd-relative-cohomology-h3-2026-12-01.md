# H3: relative cohomology dimension in the Barge–Diamond model

Baseline: PR #669, merge commit `50f23b8761a152107980f9f37704094c6009d91d`.
This is a written proof-development note, not a claim promotion or a compiled Lean endpoint. It develops the existing H3 target in [the rank-two foundations note](c4-rank-two-research-path-and-foundations-2026-11-30.md), following the Barge–Diamond relative sequence and stationary model already selected there. No novelty claim.

**December 6 continuation.** The [end-to-end H4 closure](../archive/2026-12-05/h4-edge-sums/README.md)
is locally kernel-verified at the explicit recognizable primitive expanding
scope. Transport of the H3 model dimension formula to the actual ordinary
hull must still retain H3's nonsingularity and connectivity assumptions;
the direct final dimension consumer and C4 inputs are separate work.
The original written H3 note below is historical.

## Assumptions and hypotheses

Let D be the existing Data α with finite nonempty alphabet, nonempty images, interior and flap closure. K is its BD graph and S its spanning flap-only subgraph. Let ER be the graph of periodic endpoint vertices and periodic legal flaps. If K is connected, then over Q:

    dim BDH1 + b0(ER) = stable_rank(M) + b1(ER) + 1.

In particular for three letters, nonsingular incidence M and connected ER, dim BDH1 = 3 + b1(ER). Irreducibility of the cubic incidence characteristic polynomial excludes zero as a root. Primitive substitutions with genuine legal language give connected K by taking a substituted word containing every letter; its path visits all tile vertices. ER connectivity is an explicit hypothesis, not derived here. No unimodularity, determinant parity or coincidence rank restriction is needed.

## Derivation / reduction

### Relative sequence

Write a cochain as (tile, flap), and the coboundary as (δ_T ψ, δ_S ψ). S spans all vertices, so relative H0 is zero and relative H1 is Q^α. There is an exact sequence

    0 → H0(K) → H0(S) → Q^α → H1(K) → H1(S) → 0.

The maps are inclusion, ψ ↦ δ_T ψ, t ↦ [(t,0)], and [(t,f)] ↦ [f]. The kernel of the connecting map is H0(K). A tile-only representative is a coboundary exactly when its tile values arise from ψ with δ_S ψ=0. If the flap restriction is a coboundary, subtract the corresponding full coboundary to get a tile-only representative. Every flap cochain extends by zero. These facts prove exactness including the endpoints.

The relative transition is M^T, with M_{b,a}=count(b,σ(a)). Flap transition is pullback by F(b,a)=(last σ(b),first σ(a)). All maps commute by the cochain-map identity bdMap_commute and preservation of tile-only cochains. The connecting map commutes because interior flap differences vanish.

### Stable exactness

For exact U → V → W with equivariant maps f,g and finite-dimensional endomorphisms A,B,C, write R_A for the stabilized image of A^n. Equivariance implies that f,g preserve stable ranges. For y in R_B with g(y)=0, choose N at least the stabilization index of A. Invert B^N on R_B to obtain y0 with B^N y0=y. Since g(y0) belongs to R_C and C^N is invertible there, C^N g(y0)=0 implies g(y0)=0. Lift y0 to x0 by exactness, and put x=A^N x0. Then x∈R_A and f(x)=y. The other inclusion is immediate. Injectivity is inherited; surjectivity follows by lifting a stable inverse iterate. Thus stable ranges preserve exactness. H2's limEquiv identifies them with the stationary direct limits.

### ER comparison

On a finite self-map the stabilized image is precisely the periodic set. A legal flap is periodic iff both endpoints are periodic, by taking a common multiple of their periods and using flap closure. This matches periodicLetters and eventualEdges of PeriodicPartnerFixedPointParity, swapping the start/end tags to match ERVertex. Retain isolated vertices.

For sufficiently large N let i:ER→S be inclusion and p:S→ER be the corestriction of F^N. The restriction g of F to ER is an automorphism. Then ip=F^N and pi=g^N. In degrees zero and one, p*i*=(F*)^N and i*p*=(g*)^N. The latter is invertible; the former has stable image for N sufficiently large. Therefore p* is injective and i* is surjective, so p* identifies H^q(ER) with the stable image on H^q(S).

The stable exact sequence now has dimensions 1, b0(ER), stable_rank(M), dim BDH1, b1(ER). Alternating dimensions establish the stated formula. For nonsingular ternary M and connected ER the stable incidence rank is three and b0=1. In particular K2,2 has b1=1 and model dimension four.

### Independent Fibonacci calibration

For a↦ab, b↦a and flaps aa,ab,ba use cycles c1=T_a+F_aa and c2=T_a+F_ab+T_b+F_ba. Both have zero boundary and are independent on the two non-tree edges F_aa,F_ba. Evaluation on them identifies H1 with Q²: a cochain vanishing on the cycles is a coboundary, by integrating along the tree T_a,F_ab,T_b from a fixed initial potential. Every evaluation pair is realized on the two non-tree edges.

The map sends T_a to T_a+F_ab+T_b, T_b to T_a, F_aa and F_ab to F_ba, and F_ba to F_aa. Hence c1→c2 and c2→c1+c2. The cycle matrix and dual cohomology matrix are both [[0,1],[1,1]], determinant -1, inverse [[-1,1],[1,0]]. The cohomology transition is invertible, so H2's finrank_BDH1 and fib_finrank_bdH1 establish dim BDH1(fib)=2 independently of the general dimension formula.

## Evidence and replay

The exact rational exploratory oracle was rerun locally on the unpublished packet; seven specimens and three mutations passed. These are calibration observations, not a universal proof or a canonical executable kernel. No new executable code is merged in this documentation increment, in accordance with the Mojo-first policy.

| Specimen (images in alphabet order) | Stage H1 | b0(ER) | b1(ER) | Limit H1 |
| --- | ---: | ---: | ---: | ---: |
| Fibonacci (01,0) | 2 | 1 | 0 | 2 |
| Fibonacci plus extra transient flap 11 | 3 | 1 | 0 | 2 |
| sigma_2 (1,0112,001) | 5 | 1 | 1 | 4 |
| Tribonacci (01,02,0) | 3 | 1 | 0 | 3 |
| Identity (0,1,2), language 01,12,20 | 1 | 3 | 0 | 1 |
| (012,012,012) | 1 | 1 | 0 | 1 |
| Identity (0,1,2), language 00,11,22 | 3 | 3 | 0 | 3 |

Use the least interior/flap-closed language except for the explicitly supplied languages and enlarged Fibonacci language. Replay construction: enumerate vertices and edges, build signed incidence boundary δ^T and the integer edge substitution matrix P, verify boundary commutation, choose a rational basis C of ker δ^T, solve P C=C A, and compute rank of A^d where d is its dimension. Compute ER by stabilizing the finite endpoint and flap images, retaining isolated vertices. Compare with the alternating dimension formula (replace 1 by b0(K) for disconnected K). No caps or approximation are needed for these small finite inputs.

## Negative controls

Missing Fibonacci aa violates flap closure; reversed internal flap orientation violates boundary commutation; the identity cycle map differs from the computed Fibonacci map. All three mutations were rejected locally. Disconnected ER and singular incidence independently show why the hypotheses of the simplified formula matter. The extra transient flap distinguishes stage rank from limit rank.

## Non-claims / remaining gaps

The Lean/Lake toolchain was unavailable locally. The incomplete Lean draft and Python exploratory script remain outside this PR. No compiled H3 or Fibonacci limit endpoint, no proof-bank or ledger promotion, no H4 Čech comparison, no twin action or C4 closure, and no PSC closure. Next: formalize relative quotient-map exactness, stable-range exactness and the ER graph correspondence in the existing model; compose the final endpoints; run the pinned fresh audit `./tools/check_c4_periodic_partner.sh` and proof-bank/ledger checks. H3 is a written derivation pending formal integration and independent review.
