# C4 unit Twin/ER route — the nonunit coprimality is refused for every unit

Status: archived Lean candidate (a refusal control), outside the governed proof bank. Base:
`main@024efa5c` (#704). Preflight: [receipt](../../../docs/route-preflights/2026-12-09-c4-unit-twin-er-route.json);
literature: [stop/go](../../../docs/c4-unit-twin-er-stop-go-2026-12-09.md); the dependency map it
belongs to: [audit](../../../docs/c4-unit-twin-er-dependency-audit-2026-12-09.md).

## Work shown

### Assumptions and hypotheses

`M : Matrix (Fin 3) (Fin 3) ℚ` with `Irreducible M.charpoly`, and `|det M| = 1` (or `det M = 1` for
degree four). No Pisot, primitivity, geometry or carrier hypothesis is used.

### Derivation / reduction

In a splitting field `M` diagonalizes with distinct roots `x₀, x₁, x₂` (#702's
`distinct_roots_of_splits`, `diagonalization_of_roots`), so `det M = x₀x₁x₂` (`det_eq_prod_roots`)
and `χ_{M^{⊗n}} = ∏ᵢ (X − weight x n i)` (#702's `tensor_charpoly_split`); every weight is a root
(`weight_root`). If `det^k = 1` and an index has weight `(x₀x₁x₂)ᵏ·x₀`, that weight is `x₀`, a root of
`χ_M`; a common root in an extension refutes `IsCoprime` (evaluate `uχ_M + vχ_{M^{⊗n}} = 1` there).

| Name | Content |
| --- | --- |
| `not_coprime_of_resonant_index` | the general form: `det^k = 1` and a weight `(x₀x₁x₂)ᵏ·x₀` refute coprimality at that degree |
| `not_coprime_seven` | `\|det\| = 1`: index `x₀³x₁²x₂²`, `k = 2`: `χ_M`, `χ_{M^{⊗7}}` not coprime |
| `not_coprime_four` | `det = 1`: index `x₀²x₁x₂`, `k = 1`: `χ_M`, `χ_{M^{⊗4}}` not coprime |
| `not_all_degrees_coprime` | the family `∀ d ≥ 2, IsCoprime χ_M χ_{M^{⊗d}}` is false for every unit |

**Why it matters.** `certificate_of_literal_maps` (#702's interval certificate,
`C4DegreeOneBinding.lean`) derives exactly that family (`hcr`, `p = χ_M`) from `tensor_coprime`,
whose only use of `hn : 1 < |det M|` is `weight_not_peripheral_or_incidence`. So the interval
certificates feeding #702's `Twin` and `EventualRange` cannot be obtained at unit determinant by
weakening or replacing `hn`: the argument itself has to change. The full map is in the audit.

### Evidence and replay

    bash archive/2026-12-09/c4-unit-coprime-refusal/replay.sh PINNED_PSCVERIF_PROJECT NEW_EMPTY_OUTPUT

From an empty directory it compiles #702's archived `C4SpectralAlgebra` and `C4TensorSpectrum`
(byte-compared with their archives; Mathlib-only imports) and the new module, which must compile with
no warnings, and audits 9 endpoints: `VERIFIED_REFUSAL_RECEIPTS 9`, axioms within `propext`,
`Classical.choice`, `Quot.sound`. Receipts and toolchain in [`evidence/`](evidence/).

### Negative controls

The refusal is sharp in the expected places. A 60-digit check of all weights (scratch, not archived)
on #705's unit fixtures and a nonunit control:

| σ | det | d = 2 | d = 3 | d = 4 | d = 7 |
| --- | --- | --- | --- | --- | --- |
| (01, 12, 021) | +1 | separated | separated | shared | shared |
| (01, 2, 0) | +1 | separated | separated | shared | shared |
| (1, 02, 022) | −1 | separated | separated | separated | shared |
| (001, 12, 20) | 3 | separated | separated | separated | separated |

The nonunit side is #702's `tensor_coprime`, unchanged.

### Non-claims / remaining gaps

A refusal of one proof step, not of the unit case: it says nothing about whether unit rank two
occurs. Only `χ_M` itself is refused; the collar and path polynomials (`actual_original_coprime`,
`stack_coprime`) are not shown to contain `χ_M` here. The missing lemma is recorded in the audit.
No governed promotion, no review.
