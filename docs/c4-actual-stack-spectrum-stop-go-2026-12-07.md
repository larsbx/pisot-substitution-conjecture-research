# Actual stack edge spectrum — targeted source decision (2026-12-07)

**Decision: proceed, restricted to the existing source-bound stack graph and
the nonunit irreducible incidence regime.** This is a formalization increment
of the written nonunit stack argument, not a new unconditional C4 theorem.

## Source check

| Primary source | Relevant verified scope |
| --- | --- |
| Anderson–Putnam (1998), [doi:10.1017/S0143385798100457](https://doi.org/10.1017/S0143385798100457) | Inverse-limit presentation of a substitution tiling space and computation of cohomology via inflation, under the presentation hypotheses. This does not say arbitrary subdivision preserves the full edge spectrum. |
| Barge–Diamond (2008), [doi:10.1090/S0002-9939-08-09225-3](https://doi.org/10.1090/S0002-9939-08-09225-3), [open text, Lemma 2, Corollary 3 and Theorem 4](https://arxiv.org/pdf/math/0702669) | The original one-dimensional graph and its flap/eventual-range contribution. The cochain action and its direct limit are compatible with inflation, not merely isomorphic as vector spaces. |
| Barge (2015), [doi:10.24033/bsmf.2691](https://doi.org/10.24033/bsmf.2691), [§4, Proposition 19](https://www.numdam.org/item/10.24033/bsmf.2691.pdf) | Equivariant rational cohomology injection for the proper non-pure-discrete Pisot stack construction; the general stack result is not a theorem about arbitrary graph quotients. The prior archive constructs the relevant actual factor and its equivariance, so we use that injection rather than importing properness or replacing it by a dimension bound. |

See the existing [graph spectrum review](c4-graph-spectrum-review-2026-11-21.md)
and [nonunit word-rigidity derivation](c4-nonunit-stack-word-rigidity-2026-11-20.md)
for the earlier mathematical argument and calibration specimens.

## Exact target and exclusions

Let B be the literal occurrence-count matrix of the already constructed
forward-invariant stack graph; let M be the original substitution's incidence
matrix (columns are letter images). The priority is to obtain a polynomial
annihilating B whose only roots are roots of the actual incidence polynomial,
zero and roots of unity, then prove disjointness from all higher tensor
degrees in the nonunit irreducible regime.

Use the predecessor's actual inflation-equivariant stack-to-BD cohomology
injection. The stationary limit loses precisely a nilpotent part; the vertex
pullback can contribute periodic and nilpotent factors even if no such factor
occurs on the limit. The BD tile cochains form an invariant subspace with
transposed incidence, and quotient flap cochains are pulled back along the
finite legal-flap function. Retaining these factors prevents a false
edge-spectrum/limit-spectrum equality.

The higher-degree separation must use *algebraic* norm (or the Galois orbit
product), not complex modulus. Unimodular cubic determinant +1 gives raw
degree-four resonance, and determinant -1 gives degree-seven resonance.
These controls rule out deleting the nonunit hypothesis. Nilpotent transient
vertices and nontrivial finite cycles control the two peripheral factors.

No assertion of independently reviewed proof, rank-two detection, word
rigidity, strict-system extraction, or governed C4/PSC closure follows solely
from this increment.
