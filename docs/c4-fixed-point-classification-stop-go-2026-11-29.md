# Origin-seed classification of fixed tilings: source decision

**Status:** Source decision for the first Lean item of the roadmap's
[parity and graph formalization](research-roadmap-2026-09-21.md) row: "supply the origin-seed
bijections at all positive powers". The [parity review](c4-nonunit-parity-lean-review-2026-11-21.md)
names the route: extract the seed at the origin, prove uniqueness of its nested legal
extension, and use the growing-seed lemma for existence. Starting revision: `main@e44cf979`.
No governed claim changes.

## Exact target

For a finite nonempty alphabet, `1 < β` and `n > 0`, construct

`fixedPoints (inflateH^[n]) ≃ FixedSeed S n`,

and so discharge the `classify` premise of `hull_count_of_classification` and
`hull_parity_of_classification`.

## Inputs

| Input | Status |
| --- | --- |
| Existence of a fixed tiling containing a growing legal seed | `LengthSubst.periodic_hull_of_seed`, on main. |
| `σⁿ` as a length substitution, and `inflate_pow` | `PeriodicPartnerEvenTails`, on main. |
| Endpoint maps of `σⁿ` | `first_iterWord`, `last_iterWord`, on main. |
| A tile ending at the origin precedes one starting there | `endsAt_of_startsAt_finite`, this branch. |
| `card {i | v.get i = a} = count a` | Mathlib `Fin.card_filter_univ_eq_vector_get_eq_count`. |

No external mathematics is imported. The classification is elementary tiling combinatorics:
the uniqueness of a nested union under inflation, and the fixed-point equation
`x = βⁿ x + off_i` for an interior origin tile.

## Transfer

- **Vertex origin.** The fixed tiling is determined by its seam. The seam is legal
  (`mem_legalSeams_of_origin`), and both endpoint maps fix it, because the first tile of
  `σⁿ(a)` lies at `0` and the last tile of `σⁿ(b)` ends there.
- **Interior origin.** The parent of the origin tile is the same tile, so it is an occurrence
  of its own letter in its own image. The first occurrence would put the tile start at `0`,
  and the last its end. Both contradict an interior origin, so the occurrence is interior.

## Decision

**Proceed.** Construct the equivalence through a seed relation:
- every fixed tiling has a seed;
- the seed of a tiling is unique;
- a shared seed forces equal tilings;
- every seed is realized.

Then map interior positions to `FixedSeed`'s ordinal type by a cardinality equivalence.
