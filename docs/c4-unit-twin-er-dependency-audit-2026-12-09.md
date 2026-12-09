# C4 unit rank two: where #702's Twin/ER construction uses nonunitness — 2026-12-09

Base `main@024efa5c` (#704). Decision 4 of the [unit frontier audit](c4-unit-frontier-and-endpoint-audit-2026-12-08.md)
proposes the independent Twin/ER route for units. That route is attractive because #701's
[`no_rank_two_residue`](../archive/2026-12-02/padded-obstruction/residue-assembly.md) needs no
determinant bound: Theorem R makes the determinant even, so a unit (odd) determinant already
contradicts `Twin S ∧ EventualRange S`. Unit rank two therefore falls as soon as #702's two
constructors work at `|det| = 1`. This note locates every use of `hn : 1 < |det M|` in them.

## The map

`twin_rankTwo_nonunit` and `rankTwo_eventualRange`
([`C4RankTwoNonunitAssembly.lean`](../archive/2026-12-08/c4-rank-two-assembly/C4RankTwoNonunitAssembly.lean))
take `hn` into exactly two leaves. Every other ingredient (phase detection `actual_fibre_iff_RP`,
`noSmall_rankTwo`, `actual_hull_dim_ge_three`, H4, the Euler identity) takes no determinant bound.

| Branch | Feeds | Path to the use of `hn` | Unit status |
| --- | --- | --- | --- |
| interval certificates | `Twin` (`hcert`); `EventualRange` via `rankTwo_dim_ne_three` → `rank_two_wall_actual` | `interval_certificates_rankTwo` → `actual_interval_of_noSmall` → `actual_interval_certificate` → `C4HullIntervalTheorem.interval_certificate` → three coprimality families, each by `C4TensorSpectrum.tensor_coprime` → `weight_not_peripheral_or_incidence` | **refused**: the `χ_M` family is false at d = 7 for every unit ([refusal](../archive/2026-12-09/c4-unit-coprime-refusal/README.md)) |
| stable fork | `Twin` (`hfork`) | `base_stable_fork` → `stable_fork_of_strict` → `periodic_fork_of_strict` → `final_periodic_fork` → `literal_collision_of_words` → `literal_periodic_collision` → `actual_periodic_collision` → `powered_surplus_unbounded` | the unbounded trace surplus is the nonunit form; for units it is open #705's periodic gate |

The three coprimality families inside `interval_certificate`: `χ_M` itself (`hcr` in
`certificate_of_literal_maps`), the collar (`C4SingletonTransience.actual_original_coprime`) and the
path graph (`stack_coprime` → `finite_path_tensor_coprime`). In `literal_stable_pair` the name `hn`
is a period `0 < n`, not the determinant.

## Consequence and the missing lemma

The interval branch cannot be reused with a unit hypothesis in place of `hn`: one of the facts it
derives is false. What is missing is a **resonance-aware interval certificate**: same-fibre stack
reads agree by an argument at the first differing label degree that avoids the unit-resonant degrees
(`d = 3m` with `det^m` torsion, `d = 3m + 1` with `det^m = 1`). It is the interval-label analogue of
#705's raw first-defect gate, which does the same for strict carriers. With it, and #705's periodic
gate in place of `powered_surplus_unbounded`, #702's assembly would run at `|det| = 1`, and #701's
`no_rank_two_residue` would exclude unit rank two. Neither piece exists yet; this note claims neither.
