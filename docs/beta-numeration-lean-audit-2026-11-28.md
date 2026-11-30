# Typed endpoint audit for the beta-numeration Lean modules (2026-11-28)

Status: acceptance tooling for already compiled results. No new mathematics, no PSC claim, ledger entry, vendor pin or theorem status change.

This closes the recurring non-claim "no dedicated typed-endpoint audit file accompanies the module" in the beta notes.

## What the audit checks

Replay script [`proof/PscVerif/BetaNumerationAudit.lean`](../proof/PscVerif/BetaNumerationAudit.lean), run in an isolated workspace by [`tools/check_beta_numeration_lean.sh`](../tools/check_beta_numeration_lean.sh) and by the [`beta-numeration-lean.yml`](../.github/workflows/beta-numeration-lean.yml) workflow.

1. **Every local constant** of the modules `BetaGoldenEndpoint`, `BetaMetallicUnique`, `BetaMetallicNormalForm`, `BetaFamilyFixedWord`, `BetaFamilyComplexity`, `BetaFamilyXi`, `BetaFactorBounded`, `BetaGoldenCoding`, `BetaGoldenMultiplicity`, `BetaMetallicCarry` `BetaMetallicSchmidt`, `BetaFamilyBalancedPairs`, `BetaFamilyBalancedPairsData`, `BetaFamilySymbolic`, `BetaFamilyUniform`, and (2026-11-30) `BetaFamilyIndexed`, `BetaFamilyBalancedPairsK1Data`, `BetaFamilyBalancedPairsK1Closed0` to `…Closed7`, `BetaFamilyBalancedPairsK1`, `BetaFamilyAllK` and `BetaFamilyConditional` is checked for local axioms and for axioms outside `propext`, `Classical.choice` and `Quot.sound`. That is 1834 declarations, 1241 of them theorems (28 modules, after the 2026-11-30 conditional transcendence module).
2. **Twenty-nine endpoints** must be theorems owned by their stated module, with a type definitionally equal to an independently written acceptance type. The types are the uniqueness classifications (golden, metallic, normal form, cardinalities), non-periodicity and linear complexity of `w`, bounded-complexity periodicity, greedy golden coding, golden multiplicity, the seven-state criterion and its reachability, and Schmidt periodicity with `ξ_{k,m} ∉ ℚ(β_m)`, irrationality and `golden_code_not_mem`, plus the balanced-pair certificates for `k = 2, 4, 6`, and (2026-11-29) symbolic `img` (`img_instL`), `split_append`, engine soundness (`eng_sound`), the certificate for every `k ≥ 5` (`certificate_uniform`) for every `k ≥ 2` (`certificate_all`), and (2026-11-30) the `k = 1` certificate (`K1.certificate1`) the certificate for every `k ≥ 1` (`certificate_pos`), the transcendence of `ξ_{k,m}` conditional on KLOSW Lemma 8 and Theorem 9 as typed hypotheses (`xi_transcendental`), and the control that periodic words are echoing (`echoing_of_periodic`).
3. **Seventy-one refusal controls.** For every endpoint, a wrong-typed theorem and a missing declaration must be refused. In addition, thirteen altered contracts must be refused:
   - the golden classification with only `0^∞`;
   - metallic uncountability from `m ≥ 2`;
   - non-periodicity without `k ≥ 1`;
   - Schmidt without the greedy hypothesis;
   - the seven-state criterion with "some time" in place of "every time";
   - golden multiplicity with countable and uncountable swapped;
   - the `k = 4` certificate claimed for `k = 5`;
   - `split_append` without the balance hypothesis;
   - the uniform certificate claimed from `k ≥ 4`;
   - the `k = 1` certificate claimed for `k = 2`;
   - the all-`k` certificate claimed without `1 ≤ k`;
   - the conditional transcendence with a seed-only certificate in place of the return-closed one;
   - every word claimed echoing.

## Replay

```sh
./tools/setup_lean.sh
./tools/check_beta_numeration_lean.sh
```

The runner copies sources only (`make_proof_bank.py --prepare-audit-workspace`) and never local `.olean` caches. It verifies the Lean and Lake pins before and after the build, and requires exactly `PSC_BETA_MODULE ×28`, `PSC_BETA_ENDPOINT ×29`, `PSC_BETA_CONTRACT_REFUSED ×13`, `PSC_BETA_REFUSAL_CONTROLS 71` and `PSC_BETA_AUDIT_COMPLETE 29 1834 1241`.

## Negative controls

The altered contracts above. They are the overstrong or weakened variants each note names as its negative control, now enforced mechanically rather than only stated.

## Non-claims / remaining gaps

- The counts bind the current sources. Adding a declaration to a beta module changes them, and the runner fails closed until they are updated deliberately.
- The audit does not replace the complete `tools/check_lean.sh` gate, which compiles the whole root import closure.
