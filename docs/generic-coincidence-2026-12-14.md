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
using a sound finite checker after the independent geometry replay. At the original rank-only head, the full
polynomial/root/row geometry was not yet a serialized Lean reflection of the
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

## Serialized-field and literal-geometry reflection — follow-up candidate

The original 13-receipt rank boundary is retained. The test driver now exports
`FIELD|case|...` with the **actual** monic modulus, refined rational bracket,
literal words, normalized lengths, and ordered seed packets. The independently
written Python oracle checks these records against its fixed fixture inputs,
endpoint signs and its independently refined bracket, as well as every existing
CASE/ROW record. Six field-record mutation controls extend the original ten.

Lean's `GenericExact` contains the same executable rational Horner bounds
previously defined in `GenericSoundness`; the existing real-enclosure proof
imports and proves those exact definitions. `GeometryChecks` is the
degree- and alphabet-independent executable checker, using Lean's unbounded
`Rat` and `Int`. `ReplayGeometry` parses the original log directly (no
generated Lean expressions or trusted Python conversion). `ReflectedCertificate`
proves soundness of that same executable checker, and `ReflectedRoot` proves
root existence. These are separate from Mojo's canonical producer and its
independent Python replay.

* Polynomial reduction checks the unreduced identity p = q f + r before using
  its remainder. The sign test refuses an unresolved enclosure; the soundness
  theorem quantifies over **every** root inside the bracket.
* Endpoint signs and continuity give an expanding root, even for a singleton
  exact bracket. Positive length and literal expansion equations are recomputed.
* Every original pair of child positions is tested. Literal Parikh child
  coordinates and the evaluated displacement are regenerated. The checker
  requires exactly one retained edge for a strict pair, no retained edge for
  boundary-only or diagonal pairs, valid positions for every supplied edge,
  and a positive integral-diagonal occurrence for the selected loss. It checks
  parent mass and all-occurrence subdivision mass.
* Every declared seed is contained in the supplied rows; rank evidence is
  checked with the unchanged selected-rank consumer. Retained block mass is
  recomputed as the row action with the original occurrence multiplicities.
  Cross multiplication checks a strict rational factor 0 < q < 1.
* The finite-input theorems use the checked context and declared seeds. They do
  not prove arbitrary realized-carrier completeness, the Pisot property,
  irreducibility, uniform complexity, or a semantics-preserving compilation
  theorem for Mojo. The canonical Sturm count still checks isolation;
  the Lean root theorem needs existence and works uniformly for all roots in
  the exported interval rather than claiming uniqueness. The independent
  oracle additionally checks the exact generated swap seed list and row order.

Local calibration: prior complete Mojo CASE/ROW data, with field/seed metadata
reconstructed independently from the fixed fixtures, passes the standalone
Lean geometry consumer on 1,884 rows and nine mutations. Both the independently refined bracket and an independent reconstruction of
the configured 40-step bracket pass. Sixteen Python regressions pass. This is **not** a fresh canonical FIELD export: local Mojo
execution was blocked by a telemetry-related execution restriction. A generated
constructor-term replay exceeded the local memory budget; the direct reader
replaces it without dropping any rows. Fresh exact-head hosted producer replay,
both Lean jobs' full named receipts and all repository/prospective-merge gates
remain mandatory. No proof or claim promotion by this follow-up alone.
