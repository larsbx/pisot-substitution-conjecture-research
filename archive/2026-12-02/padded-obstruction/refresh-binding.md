# The refresh binding and no periodic conjugacy class

Status: archived Lean candidate, outside the governed proof bank. Base: `main@960b0ba7`, after #688.
This is obligation (3) of the [free-group binding](free-group-binding.md)'s non-claims, after the
[minimal homogeneous coefficient](leading-coefficient.md). It binds the leading coefficient of `φ(g)` to
the ordered tensor action of the incidence of `φ`, and composes that with #681's spectral endpoint.

## Statement

Let `φ : F(α) →* F(α)` be any endomorphism of a free group, and `inc φ b a := coeff (φ a) [b]` its
abelianized incidence (the signed number of `b` in `φ(a)`). Write `Low g d` for "every coefficient of
`g` of positive degree below `d` vanishes" ([coefficient note](leading-coefficient.md)).

**Refresh binding.** If `0 < |w|` and `Low g |w|`, then `Low (φ g) |w|` and

  `coeff (φ g) w = Σ_{|u| = |w|} coeff g u · Π_i inc φ (w_i) (u_i)`.

**No periodic conjugacy class** (`α = Fin 3`). If the incidence matrix has irreducible characteristic
polynomial and `|det| > 1`, and `φ^p g = h g h⁻¹` for some `p > 0` and some `h`, then `g = 1`.

## Result

Lean: [`RefreshBindingDraft.lean`](RefreshBindingDraft.lean), audited by
[`AuditRefreshBinding.lean`](AuditRefreshBinding.lean); and
[`PeriodicConjugacyDraft.lean`](../nonunit-galois-refresh/PeriodicConjugacyDraft.lean), audited by
[`AuditPeriodicConjugacy.lean`](../nonunit-galois-refresh/AuditPeriodicConjugacy.lean).

| Name | Content |
| --- | --- |
| `wordsOf`, `mem_wordsOf`, `sum_wordsOf_succ` | the finite set of words of length `k`, and the sum over it split by first letter. |
| `band_tight_mul`, `band_tight_prod` | the corner of a product of strictly upper triangular factors is the sum over tight paths. |
| `coeff_of_mul_cons`, `coeff_of_mul_nil` | left multiplication by a letter: `coeff (a·h) (b::u) = coeff h (b::u) + [b = a] coeff h u`. |
| `grade`, `series`, `series_of_mul`, `series_one`, `expand` | **Expansion.** For any unitriangular representation `ψ` on `|v|+1` cuts with `N a = ψ(a) − 1` strictly upper triangular, `ψ g = Σ_u coeff g u · N_{u_1} ⋯ N_{u_k}`, summed through degree `|v|`. |
| `inc`, `refreshLetter_band`, `tw` | the incidence; `E w (φ a) − 1` is strictly upper triangular; the ordered tensor coefficient `tw M u w = Π_i M (w_i) (u_i)`. |
| `pathWeight_refresh`, `coeff_map_expand` | expansion applied to `ψ = E w ∘ φ`: `coeff (φ g) w = Σ_u coeff g u · corner(Π_i (E w (φ u_i) − 1))`. |
| `low_map`, `map_leading` | **Refresh binding**, as stated above. |
| `refresh`, `iterate_leading` | the `p`-fold refresh, `coeff (φ^p g) w = refresh^p (coeff g) w` at the leading degree. |
| `toList`, `exists_toList`, `sum_wordsOf_eq`, `incMat`, `tensor_apply` | ordered tensor indices of #681 are words; the tensor of `incMat φ` has entries `tw (inc φ)`. |
| `refresh_vec`, `refresh_iterate_vec` | the refresh is the action of `tensor (incMat φ) d`, and its `p`-th iterate that of `tensor (incMat φ ^ p) d`. |
| `no_periodic_conjugacy` | **No periodic conjugacy class**, as stated above. |

Derivation. `coeff (φ g) w` is the corner of `E w (φ g)`. `E w ∘ φ` is a unitriangular representation,
so `expand` writes it as `Σ_u coeff g u · Π_i N_{u_i}` with `N a = E w (φ a) − 1`. The corner of a
product of `k` strictly upper triangular factors on `|w|+1` cuts is a sum over paths
`0 = j_0 ≤ j_1 ≤ … ≤ j_k = |w|` with strict steps. Each step `(j, j')` reads an entry of `N a`, which by
`E_entry` is `coeff (φ a)` at the factor of `w` between cuts `j` and `j'`. A term with `0 < |u| < |w|`
has `coeff g u = 0` by `Low`. Terms with `|u| > |w|` have no strict path. At `|u| = |w|` the only path
is the tight one, with factor `[w_i]` at step `i`, so the term is `coeff g u · Π_i inc φ (w_i) (u_i)`.
The same computation below degree `|w|` gives `low_map`, and induction on `p` gives `iterate_leading`.

Composition. Let `g ≠ 1`. #688's `exists_leading_degree` gives `d > 0` with `Low g d` and `v` with
`|v| = d` and `coeff g v ≠ 0`. If `φ^p g = h g h⁻¹`, `coeff_conj` and `iterate_leading` make the
coefficient vector `c = coeff g` on words of length `d` a fixed vector of `tensor (incMat φ ^ p) d`.
#681's `fixed_tensor_zero_nonunit` forces `c = 0`, which contradicts `coeff g v ≠ 0`.

## Repair of #681's tensor module

`GaloisTensorDraft` and `LeadingRefreshDraft` had never compiled: both imported the removed
`Mathlib.Tactic.Omega`. They are repaired without changing the statements of their 12 + 4 audited
endpoints:

- the Omega import is removed;
- `LeadingRefreshDraft` imports `Mathlib.Algebra.BigOperators.Ring.Finset`, which provides the ring sum
  lemmas it uses;
- the identifier `λ` is renamed `lam`;
- the index type `WI α d` was a recursive definition into `Type*` with a universe mismatch, so `WI α (d+1)`
  was not definitionally `α × WI α d`. It is now the reducible `Nat.rec PUnit (fun _ T => α × T) d`, and
  its `Fintype` and `DecidableEq` instances are defined by recursion on `d`;
- `tensor_mul` and `tensor_one` close by `rfl` across the two defeq instances.

## Evidence and replay

Local compile with the pinned toolchain and the project's Mathlib. All four modules compile without
`sorry`. The new endpoints use only `propext`, `Classical.choice` and `Quot.sound`:

- `RefreshBindingDraft`: `VERIFIED_ENDPOINT_RECEIPTS 21`;
- `PeriodicConjugacyDraft`: `VERIFIED_ENDPOINT_RECEIPTS 9`.

The spectral candidate workflow now builds the padded chain, `GaloisTensorDraft` and
`PeriodicConjugacyDraft`, and checks all three receipt sets. The padded-obstruction workflow audits
`RefreshBindingDraft`.

[`check_refresh_binding.py`](check_refresh_binding.py) is an independent exact replay in plain Python
with `fractions`. It reuses the truncated Magnus series of `check_leading_coefficient.py`:

    python3 check_refresh_binding.py | diff -u refresh-binding.expected.txt -

The domain is the 186 nonempty reduced signed ternary words `g` through length 3, with these maps `φ`:

- all 1728 endomorphisms with positive letter images through length 2;
- all 216 with signed one-letter images.

At the leading degree `d` of `g`, the replay checks that `φ g` has no coefficient of positive degree
below `d`, and that its degree-`d` coefficients equal the tensor image.

| Check | Count |
| --- | --- |
| binding, positive images | 321408 |
| binding, signed one-letter images | 40176 |
| `p`-fold refresh against `φ^p`, `p ≤ 3`, `|g| ≤ 2` | 186624 |

## Negative controls

- Above the leading degree the binding fails. `φ(a) = ab` and `g = a` give `coeff (φ g) ab = 1`. The
  degree-2 tensor image of `g`'s degree-2 coefficients, which all vanish, is 0. So `map_leading` needs
  `Low g |w|`.
- The incidence hypotheses are needed. The rotation `a → b → c → a` has characteristic polynomial
  `x³ − 1`, which is reducible, and determinant 1. Its cube fixes every `g`.

## Non-claims / remaining gaps

The binding is the functoriality of the Magnus expansion at the leading degree, in cut-matrix terms; no
novelty is claimed for it. `no_periodic_conjugacy` is stated for an endomorphism of the free group on
three letters with the stated incidence hypotheses. Its hypotheses are not derived here from a
substitution in the C4 setting.

The remaining obligation of the direct nonunit route is literal padding and the hull composition. That
step must produce, from a branch-normalized seam cycle, an actual `g ≠ 1` and `h` with
`φ^p g = h g h⁻¹`. H4, C4 and PSC status are unchanged.
