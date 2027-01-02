# Free-group binding of the signed-run detector

Status: archived Lean candidate, outside the governed proof bank. Base: `main@41e174db`, after #685 and #686.
This is obligation (1) of #686's [non-claims](literal-run-binding.md): bind the literal reduced-list
detector to Mathlib's `FreeGroup`, through its normal form and its universal property.

## Result

Lean: [`FreeGroupBindingDraft.lean`](FreeGroupBindingDraft.lean), audited by [`AuditFreeGroupBinding.lean`](AuditFreeGroupBinding.lean).

| Name | Content |
| --- | --- |
| `reduced_of_isReduced`, `reduced_toWord` | Mathlib's `IsReduced` (a chain: equal labels force equal signs) implies the literal `Reduced`. So the normal form `g.toWord` of every `g : FreeGroup α` is a literal reduced list. |
| `evalHom` | `FreeGroup.lift` of the positive letter units `1 + X_a`: a homomorphism `FreeGroup α →* (Mat ℚ n)ˣ` for any cut word `v` with no adjacent repeats. |
| `letterUnit_false`, `evalHom_mk`, `eval_eq_of_mk_eq` | **Factorization through the quotient:** on every word, reduced or not, the literal evaluation equals `evalHom` on its class (`FreeGroup.lift_mk`), so free-group-equal words evaluate equally. |
| `evalHom_apply` | `evalHom v h g` is the literal evaluation of `g.toWord` (`FreeGroup.mk_toWord`). |
| `cutWord`, `cutWord_noRepeat` | the cut word of `g`: the run labels of `g.toWord`; it has no adjacent repeats. |
| `evalHom_ne_one`, `eq_one_of_forall_evalHom` | **Separation:** every nontrivial `g` is detected by the unitriangular evaluation on its own cut word, so an element killed by every signed-run evaluation is `1`. |

## Repairs to the chain it imports

The `C4 padded obstruction foundation replay` workflow had never passed: it failed on #683, and #686 merged
while its run was still queued. Compiled against the pinned toolchain, the chain had these errors, each
repaired without changing a statement:

- `CutBandDraft`: it imported `Mathlib.Tactic.Omega`, a module the pinned Mathlib does not have (`omega` is in
  core). Separately, `simp [corner, h]` in `corner_mul_strict` and `strict_mul_corner` normalized `i.val = 0` to
  `i = 0` before it could use `h`; replaced by `simp only [corner, if_neg h, …]`. `wordMatrix_entry` was missing
  the `R` annotation in its `change`, and its two `simp` closings did not finish; they are now explicit.
- `UpperBandDraft`: `rw [… Finset.sum_eq_single t]` already closes the main goal, so the following `· rfl`
  failed; removed.
- `SignedRunDetectorDraft`: `simp [shift, ht, hn]` in `shift_sqzero` rewrote `t` before using `hn`;
  replaced by `if_pos ht` and `if_neg hn`.
- `LiteralRunBindingDraft`: `weight_ne_zero` left both sign cases open, now closed by `linarith` from
  `0 ≤ r.2`; `eval_unit_val` coerced at the wrong type, now annotated `(… : (Mat ℚ v.length)ˣ)`.

The workflow no longer requests `Mathlib.Tactic.Omega` from the cache. It also fetches
`Mathlib.GroupTheory.FreeGroup.Reduce`, compiles `FreeGroupBindingDraft`, and audits it.

## Evidence and replay

Local compile with the pinned toolchain and the project's Mathlib. Every endpoint uses only `propext`,
`Classical.choice` and `Quot.sound`:

| Audit | Checker | Endpoints verified |
| --- | --- | --- |
| foundation | the workflow's inline checker | 19 (`PADDED_FOUNDATION_ENDPOINTS_VERIFIED`) |
| `AuditSignedRunDetector` | `check_receipts.py` | 9 |
| `AuditLiteralRunBinding` | `check_receipts.py` | 20 |
| `AuditFreeGroupBinding` | `check_receipts.py` | 11 |

The three bounded Python replays still match their expected receipts.

## Non-claims / remaining gaps

The theorem is separation of the free group by unitriangular rational matrices: a residual-nilpotence
statement in the literal detector's terms, with no novelty claimed. The remaining obligations of the
direct nonunit route are untouched:

- the minimal homogeneous coefficient (aggregated ordered coefficients and the band cap);
- the refresh and tensor binding to #681;
- literal padding and the hull composition.

`GaloisTensorDraft` and `LeadingRefreshDraft` in `../nonunit-galois-refresh` also import
`Mathlib.Tactic.Omega`; they are not compiled by this workflow and are not repaired here. H4, C4 and PSC
status are unchanged.

Correction (2027-01-02): #688 discharged the first obligation ([`leading-coefficient.md`](leading-coefficient.md)).
#689 discharged the second ([`refresh-binding.md`](refresh-binding.md)) and the algebraic half of the third
([`padded-rectangle.md`](padded-rectangle.md)), and repaired both modules named above without changing
their audited statements.
