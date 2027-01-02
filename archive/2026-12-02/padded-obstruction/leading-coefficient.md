# The minimal homogeneous coefficient

Status: archived Lean candidate, outside the governed proof bank. Base: `main@f84e20c2`, after #687.
This is obligation (2) of the [free-group binding](free-group-binding.md)'s non-claims: aggregate the
ordered coefficients of a free-group element, and select its least positive degree with a nonzero
coefficient, capped by its number of runs.

## Definition

For a target word `v` over `α`, with repeats allowed, `E v : FreeGroup α →* (Mat ℚ |v|)ˣ` lifts the
units `1 + X_a`. `X_a` is the shift on the cuts of `v`. It is strictly upper triangular, so
`X_a^{|v|+1} = 0` (`pow_cap`), and `1 + X_a` has the finite geometric inverse `∑_{k ≤ |v|} (−X_a)^k`
(`geom_left`, `geom_right`). The **coefficient** of `v` in `g` is the extreme corner:

  `coeff g v := (E v g) 0 |v|`.

The corner sums every contribution of the signed letters of `g` to the monomial `X_v`. It is the
aggregated Magnus coefficient; the bounded replay checks this against truncated noncommutative series.

## Result

Lean: [`LeadingCoefficientDraft.lean`](LeadingCoefficientDraft.lean), audited by
[`AuditLeadingCoefficient.lean`](AuditLeadingCoefficient.lean).

| Name | Content |
| --- | --- |
| `pow_cap`, `geom_left`, `geom_right`, `letter`, `E`, `coeff` | the band cap `A^{n+1} = 0` for strictly upper triangular `A`; the letter unit on any target; the evaluation and the coefficient. |
| `E_eq_evalHom` | on a target without repeats, `E v` is #687's `evalHom v`. |
| `E_band_both` | every evaluation and its inverse are upper triangular. |
| `restrict_mul`, `restrict_shift`, `restrict_E` | **Restriction.** On upper triangular matrices, restricting to the cuts `i, …, i+m` is multiplicative. It sends `X_a` on `v` to `X_a` on the factor `sub v i m`, so it sends `E v g` to `E (sub v i m) g`. |
| `coeff_nil`, `E_entry`, `E_sub_one_band` | **Entries are coefficients.** For `i ≤ j`, entry `(i, j)` of `E v g` is the coefficient of the factor of `v` between cuts `i` and `j`. The diagonal is `coeff g [] = 1`, so `E v g` is unitriangular. |
| `E_leading` | **Leading form.** If all coefficients of `g` of positive degree below `|v|` vanish (`Low g |v|`), then `E v g = 1 + coeff g v · corner`. |
| `coeff_conj` | at that degree the coefficient is invariant under conjugation by any `h`: the corner commutes with unitriangular matrices. |
| `coeff_mul`, `coeff_inv`, `coeff_one`, `coeff_pow` | at that degree the coefficient is additive: `corner² = 0`. |
| `dimSub`, `dimSub_normal` | the `g` with `Low g d` form a normal subgroup. |
| `coeff_cutWord` | at the cut word of #687, the coefficient is the product of the signed run exponents. |
| `exists_coeff_ne_zero`, `exists_leading_degree` | **Minimal homogeneous coefficient.** A nontrivial `g` has a least degree `d > 0` with a nonzero coefficient. `d` is at most its number of runs, `Low g d` holds, and some `v` with `|v| = d` has `coeff g v ≠ 0`. |

Derivation. If `g ≠ 1`, #687 gives `E (cutWord g) g ≠ 1`. That matrix is unitriangular, so some entry
`(i, j)` with `i < j` is nonzero. By `E_entry` that entry is a coefficient of positive degree
`j − i ≤ |cutWord g|`. `Nat.find` takes the least such degree. On a target `v` of that degree, every
entry except the corner is a coefficient of lower positive degree, so it vanishes (`E_leading`).
`1 + c·corner` commutes with every `1 + N` where `N` is strictly upper triangular. It also multiplies
additively, because `corner · corner = 0`.

## Evidence and replay

Local compile with the pinned toolchain and the project's Mathlib. The 25 endpoints use only
`propext`, `Classical.choice` and `Quot.sound` (`check_receipts.py`: `VERIFIED_ENDPOINT_RECEIPTS 25`).

[`check_leading_coefficient.py`](check_leading_coefficient.py) is an independent exact replay in plain
Python with `fractions`. It computes Magnus coefficients by truncated noncommutative series, and the
readout by dense cut matrices with the geometric inverse:

    python3 check_leading_coefficient.py | diff -u leading-coefficient.expected.txt -

The domain is all 936 nonempty reduced signed ternary words through length 4, all 39 targets through
length 3 (repeats included), and all 37 reduced conjugators through length 2.

| Check | Count |
| --- | --- |
| readout equals the aggregated Magnus coefficient | 36504 |
| cut word: coefficient is the product of run exponents, leading degree ≤ runs | 936 |
| leading form `1 + c·corner` at the leading degree | 2952 |
| inverse negates the leading coefficient | 2952 |
| conjugation fixes the leading coefficient | 109224 |
| additivity on products of equal leading degree | 1728 |

## Negative controls

- Above the leading degree conjugation moves coefficients: `ab` has coefficient 0 in `a` and −1 in
  `b a b⁻¹`. So `coeff_conj` needs the `Low` hypothesis.
- A repeated target is not square-zero: `X_a² ≠ 0` on `aa`, and `a²` has coefficient 1 there. `E`
  accepts such targets, unlike the run-label detector of #686, which needs distinct neighbours.

## Non-claims / remaining gaps

This is the Magnus expansion and its dimension subgroups in cut-matrix terms; no novelty is claimed.
The definition is by readout. The replay, not Lean, compares it with the series expansion.

The remaining obligations of the direct nonunit route are untouched:

- the refresh and tensor binding to #681: the leading coefficient of `σ(g)` as the ordered tensor
  action on that of `g`, through `LeadingRefreshDraft`'s `refresh_leading`;
- literal padding and the hull composition.

`GaloisTensorDraft` and `LeadingRefreshDraft` still import `Mathlib.Tactic.Omega` and are not compiled
here. H4, C4 and PSC status are unchanged.

Correction (2027-01-02): #689 repaired both modules without changing their audited statements; the
spectral candidate workflow compiles and audits them. The refresh binding is archived in
[`refresh-binding.md`](refresh-binding.md), literal padding in [`padded-rectangle.md`](padded-rectangle.md).
