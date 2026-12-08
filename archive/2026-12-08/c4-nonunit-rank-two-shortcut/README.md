# C4 — nonunit rank two excluded at #702's scope

Status: archived Lean candidate, outside the governed proof bank. Base: `main@c50cbbf`, after #692
([rectangle origin](../../2026-12-02/padded-obstruction/rectangle-origin.md)), #701
([determinant discharge](../../2026-12-02/padded-obstruction/residue-assembly.md)) and #702
([actual rank-two assembly](../c4-rank-two-assembly/README.md)). Stop/go:
[c4-nonunit-rank-two-shortcut-stop-go-2026-12-08](../../../docs/c4-nonunit-rank-two-shortcut-stop-go-2026-12-08.md).

## Work shown

### Assumptions and hypotheses

Exactly #702's: `S : LengthSubst (Fin 3)`, `data : PisotData S`, bijective `inflateH` (`hR`),
`1 < S.β`, primitive supertile occurrence `∀ a c, ∃ t, (a, t) ∈ S.supertile c e`, irreducible
`(wordMatrix S.σ).charpoly` over `ℚ`, and `1 < |det (wordMatrix S.σ)|`. Nothing is added.

### Derivation / reduction

**Theorem** (`not_rankTwo_nonunit`). Under these hypotheses, `¬ RankTwo S data hR`: the actual
ordinary hull does not have coincidence rank two.

1. #702 constructs, from `RankTwo`, an actual `Twin S` (`twin_rankTwo_nonunit`) and an actual
   `EventualRange S` (`rankTwo_eventualRange`). These are the proof bank's
   `PeriodicPartnerHull.Twin` and `EventualRange` (`PeriodicPartnerHullTheoremR.lean`), the same
   constants #692 consumes; #702 itself feeds them to the proof bank's `theoremR`.
2. The incidence conventions agree on the nose (`wordMatrix_eq_incidence`): #702's
   `wordMatrix S.σ i j = count i (σ j)` is #692's `S.incidence.map Nat.cast`. `ext; simp`.
3. #701's `no_rank_two_residue` refutes `Twin S ∧ EventualRange S` given `β > 1` and an irreducible
   incidence: Theorem R gives an even determinant, irreducibility makes it nonzero, so `|det| ≥ 2`,
   which is #692's nonunit premise for `no_twin_eventualRange_nonunit`. Packaged for any premise
   `P` with `P → Twin S` and `P → EventualRange S` as `not_of_twin_eventualRange`.
4. Instantiate `P := RankTwo S data hR` with step 1.

| Name | Module | Content |
| --- | --- | --- |
| `wordMatrix_eq_incidence` | [`NonunitRankTwoBridge.lean`](NonunitRankTwoBridge.lean) | step 2 |
| `not_of_twin_eventualRange` | [`NonunitRankTwoBridge.lean`](NonunitRankTwoBridge.lean) | step 3 |
| `not_rankTwo_nonunit` | [`NonunitRankTwoShortcut.lean`](NonunitRankTwoShortcut.lean) | the theorem |

The new content is the two-line glue and the check that the two archives can be loaded in one
environment. The mathematics is #692's, #701's and #702's.

### Evidence and replay

    bash archive/2026-12-08/c4-nonunit-rank-two-shortcut/replay-shortcut.sh PINNED_PSCVERIF_PROJECT NEW_EMPTY_OUTPUT

From an empty output directory, one process compiles 237 modules in the import order that
[`order.py`](order.py) computes: #702's whole `source-plan.tsv` (its five archived repairs included),
#692's 14-module consumer chain ([`consumer-plan.tsv`](consumer-plan.tsv), all byte-identical to their
archives), the two new modules, and every proof-bank module they import (76 `PscVerif.*` in all, from
canonical source). It then requires the three endpoints to use only `propext`, `Classical.choice` and
`Quot.sound`. Result: `VERIFIED_SHORTCUT_RECEIPTS 3 (237 modules)`, in 18 minutes. The order, the
per-module exits, the audit, the repair diff, the toolchain and the base revision are in
[`evidence/`](evidence/).

Two deviations from #702's own replay, both forced by loading #692's chain in the same environment:

- **`PscVerif.KernelCofactor`** is the canonical proof-bank source, not #702's archived
  declaration slice. #692's chain imports `PscVerif.SectorBridge`, which uses
  `KernelCofactor.ctrl_irreducible`, absent from the slice. The slice's declarations are a subset
  of the canonical module's, and all 205 plan modules compile against the canonical one; they also
  compile against the slice (first local run).
- **`C4TracePower`** is read from [`repaired/`](repaired/C4TracePower.lean), one token changed:
  `simp [g, smul_pow]` becomes `simp [g, _root_.smul_pow]`. Under the canonical `KernelCofactor`
  the import closure contains Mathlib's `Polynomial.smul_pow`, and `open Polynomial` makes the
  bare name ambiguous. The archived original is not overwritten.

### Negative controls

- **Unit case.** `hn : 1 < |det|` is used by #702's constructors (`base_stable_fork`,
  `interval_certificates_rankTwo`), so nothing here concerns `|det| = 1`.
- **Irreducibility.** It is used on both sides: by #702 throughout, and by step 3 to make the even
  determinant nonzero. A reducible incidence can have `det = 0`.
- **Odd determinant.** #702's `not_rankTwo_of_odd_det` already excluded that case; the new reach is
  the even-determinant case, where Theorem R's parity conclusion alone is not contradictory.

### Non-claims / remaining gaps

This is a composition of archived candidates, none of them in the governed proof bank, and it
inherits all of their hypotheses and evidence limits: #702's five repaired sources and its local
(not hosted) replay, and #692's chain. No hosted CI runs this replay. Higher coincidence rank, the
unit case, recognizability and the realization of `PisotData` from an algebraic Pisot polynomial,
general C4 and PSC are untouched. No independent review is claimed.
