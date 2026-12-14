# Degree-generic literal coincidence certificates

## Stop/go and scope

Extend the previously audited finite-support contract (#710/#712/#714), not a new general proof route. Reuse the repository's source-pinned [Best–Peres audit](best-peres-2026-12-11-audit.md) and [Akiyama–Lee comparison](audit-theorem-omega-2026-10-11.md). Akiyama–Lee's *Algorithm for determining pure pointedness of self-affine tilings* (arXiv:1003.2898, Theorems 2.5, 4.1) concerns realized overlaps and weighted multiplicities; it is not a theorem that an arbitrary supplied formal carrier is complete. The exact finite root count uses the vendored Sturm sequence specification (Sturm 1829); modular polynomial division and interval inclusion are standard algebra, not novelty. The external stationary result in [#711](psc-external-closure-2026-12-12.md) does not furnish executable witness bounds. The #728 cubic reflection remains separate. Proceed with degree-generic finite replay, conditional on the literal substitution, exact positive scaling, a certified root interval, and full child coverage of declared seeds. Do not infer legal hull realization or global productivity from search exhaustion.

## Contract

Let `f` be a supplied nonconstant monic polynomial over Q, with an isolated
sign-changing real root β > 1. Represent a residue by coefficients below
`deg f`. Addition, subtraction, multiplication and Euclidean inverse use
vendored `Q`, `qpoly`, and exact `IQ` Horner bounds. A quotient is a field if
`f` is irreducible; a successful inverse independently verifies a product of
one, and a nonunit or unresolved sign refuses. A root bracket does not alone
prove irreducibility or the Pisot property; those remain separate inputs when
applying spectral theorems. Positive length vectors and literal expansion
identities are checked before constructing overlap tables. Callers must use
`Tables.checked` and treat returned tables as immutable validated input.

For `sigma` on any nonempty explicit alphabet, keep each strict packet as
`(top,bottom,delta)` where delta is a full signed integer Parikh vector. The
physical shift is the evaluated dot product with the tile-length vector.
Enumerate every original pair of literal child positions. The next packet
has delta `M delta + prefix(bottom,j) - prefix(top,i)`. Strict positive
intersection mass is `min(length(top),shift+length(bottom))-max(0,shift)`;
nonpositive results are excluded. Integral equal-letter zero is a loss row.
No quotient by equal real offsets, relabelled orientations or occurrence
multiplicity is performed. Checked machine integers hold Parikh coordinates;
the polynomial arithmetic uses unbounded integers/rationals.

All literal swap seed intersections can be generated, or a caller can supply
an explicit strict seed list. Discover strict child closure by exact keys,
refuse state/pair caps, and check subdivision mass equals β times parent
mass. Reverse BFS provides selected literal exits; the verifier reconstructs
rows and checks every rank, selected edge, all-edge inequality, and mass.
After `D=1+max rank` (1 for empty support), test `den*N^D*h ≤ num*β^D*h` by
exact field signs. Block row actions are computed once before the dyadic
coefficient search. The normalized contraction is conditional on acceptance;
finite support without loss reachability is not a certificate.

## Reproduction and evidence boundary

```
(cd kernel && pixi run mojo run -I . tests/test_generic_coincidence.mojo) > /tmp/generic.log
python oracles/python/generic_coincidence.py /tmp/generic.log
python -m pytest tests/test_generic_coincidence.py
```

The independent Python oracle uses integer tuples and Fraction, direct prefix
recounts, termwise rational power bounds, and iterative distance relaxation.
Its full-row replay compares state order, labels, Parikh coordinates, every
strict occurrence ordinal, selected loss, rank, descent and mass coefficient,
not just summaries. The exact Lean archive gives field evaluation and inverse
identities under the named root equation, sound rational Horner signs under
root membership, literal prefix displacement, exhaustive occurrence indexing,
rank descent for arbitrary finite graph rows, and normalized block inequality.
The actual emitted row ranks and selected literal ordinals are replayed in Lean
using a sound finite checker after the independent geometry replay. The full
polynomial/root/row geometry is not yet a serialized Lean reflection of the
compiled Mojo implementation; geometry replay and formal semantics remain
separate acceptance surfaces. No automatic construction of a minimal
polynomial/eigenrow or proof of global finite carrier/spectral consequence is
asserted. Neither a near-unit cap nor a failed sign check is evidence of
noncoincidence. Native C4/G1, arbitrary realized overlap coverage, and S-adic
closure remain outside this contract.

## Local execution at the candidate source

The complete Mojo 1.0.0 run (available local compiler, not a substitute for the
pinned hosted version) emitted 1,884 strict rows, 3,738 retained literal child
occurrences and 136 loss rows. Independent row-by-row replay matched all six
cases and ten adversarial pytest tests passed.

| Case | Swap seeds | Strict packets | Block depth | Exact q |
| --- | ---: | ---: | ---: | --- |
| Degree 2 | 6 | 6 | 3 | 3/4 |
| Degree 3 | 18 | 28 | 4 | 7/8 |
| Degree 4 | 36 | 76 | 5 | 15/16 |
| Degree 5 | 60 | 160 | 6 | 31/32 |
| Degree 10 | 270 | 1470 | 11 | 1023/1024 |
| Nonunit cubic | 18 | 144 | 6 | 31/32 |

The original Mathlib elaboration failed at the unavailable algebraMap import,
addition orientation and rank proof. The replacements use `Rat.castHom`,
explicit add inequalities, and the separately checked core induction. All eight
Mathlib declarations passed the pinned Lean 4.34.0-rc2 strict warning-as-error
replay with the standard axiom set only. Fresh hosted acceptance is required.

The added CoreRank finite selected-ordinal checker passed five named recursive
receipts and the generated Lean replay accepted all six actual row tables
(including 1,470 degree-ten rows) with three mutation refusals. The initial
monolithic data definition hit recursion depth; separate 32-row data chunks
preserve every row and avoid the elaborator limit. [Local receipts](../archive/2026-12-14/generic-coincidence/local-verification.txt).
Thirteen named endpoints have standard-only local receipts; the combined
fresh current-head replay, with the pinned Mojo toolchain and repository-wide
checks, is still required before integration.
