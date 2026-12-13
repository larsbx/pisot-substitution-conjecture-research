# Hosted replay receipt — historical head 8ffaca8 (2026-12-13)

[Native exact packet premise reflection, run 49096399206](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/49096399206), job 151024297952, completed successfully.

- Head: `8ffaca8623064e0974b5488c0ba549e6fac7daea`
- Tree: `853f5a481ea1f10c60733a7b97b57275c8d321d5`
- Native build and archived sources compiled; the workflow bound checkout to the event SHA and compared the revision before and after. The receipt artifact also includes the revision and tree.

Extracted from the hosted job log (timestamps retained):

```text
2026-12-13T11:58:44.0572237Z Build completed successfully (2203 jobs).
2026-12-13T11:59:07.8649146Z Exact named recursive axiom receipts accepted
2026-12-13T11:58:55.5451517Z 'Psc.RenewalPacketReflection.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T11:58:57.0907769Z 'Psc.RenewalPacketReflection.reflected_selected_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T11:58:57.0908481Z 'Psc.RenewalPacketReflection.reflected_enumeration' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T11:58:57.0909101Z 'Psc.RenewalPacketReflection.reflected_length' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T11:58:59.1801513Z 'Psc.RenewalPacketReflection.sign_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T11:58:59.1802376Z 'Psc.RenewalPacketReflection.lower_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T11:59:01.0051436Z 'Psc.RenewalPacketReflection.classify_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T11:59:02.6719485Z 'Psc.RenewalPacketReflection.exact_scaling' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T11:59:04.3883063Z 'Psc.RenewalPacketReflection.finite_certificate_enumeration' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T11:59:04.3884209Z 'Psc.RenewalPacketReflection.finite_certificate_selected_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T11:59:04.3885268Z 'Psc.RenewalPacketReflection.root_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T11:59:04.3886357Z 'Psc.RenewalPacketReflection.finite_certificate_length' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T11:59:07.7400266Z 'AcceptedProjection.length_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T11:59:07.7401109Z 'AcceptedProjection.enumeration_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T11:59:07.7402224Z 'AcceptedProjection.selected_hit_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T11:59:07.7403361Z ACCEPT /home/runner/work/pisot-substitution-conjecture-research/pisot-substitution-conjecture-research/archive/2026-12-13/renewal-packet-premise-reflection/fixtures/nonunit.json 131072
2026-12-13T11:59:07.7405117Z ACCEPT /home/runner/work/pisot-substitution-conjecture-research/pisot-substitution-conjecture-research/archive/2026-12-13/renewal-packet-premise-reflection/fixtures/trib.json 256
2026-12-13T11:59:07.7406688Z REFUSE /home/runner/work/_temp/psc46/refusals/boundary.json: invalid complete cover
2026-12-13T11:59:07.7407409Z REFUSE /home/runner/work/_temp/psc46/refusals/budget.json: invalid budget
2026-12-13T11:59:07.7408098Z REFUSE /home/runner/work/_temp/psc46/refusals/closed-rank.json: invalid complete cover
2026-12-13T11:59:07.7465692Z REFUSE /home/runner/work/_temp/psc46/refusals/empty.json: invalid complete cover
2026-12-13T11:59:07.7466396Z REFUSE /home/runner/work/_temp/psc46/refusals/field.json: nonpositive length
2026-12-13T11:59:07.7467102Z REFUSE /home/runner/work/_temp/psc46/refusals/missing-packet.json: invalid complete cover
2026-12-13T11:59:07.7467823Z REFUSE /home/runner/work/_temp/psc46/refusals/polynomial.json: invalid bracket
2026-12-13T11:59:07.7468532Z REFUSE /home/runner/work/_temp/psc46/refusals/primitive.json: invalid primitive exponent
2026-12-13T11:56:33.9342952Z nonunit (147, 6, 2, 131072)
2026-12-13T11:56:33.9343287Z trib (31, 4, 3, 256)
2026-12-13T11:56:33.9343538Z REFUSE field-sign
2026-12-13T11:56:33.9343764Z REFUSE root
2026-12-13T11:56:33.9343964Z REFUSE edge
2026-12-13T11:56:33.9344154Z REFUSE seed
2026-12-13T11:56:33.9344351Z REFUSE rank
2026-12-13T11:56:33.9344552Z REFUSE budget
2026-12-13T11:56:33.9344767Z REFUSE boundary
2026-12-13T11:56:33.9344986Z REFUSE empty
```

This receipt is tied to the historical head only. The route preflight for that head refused because main had advanced; new exact-head checks are required after reconciliation. It is not upstream #721/#725/#726 acceptance, an all-input producer, or issue #46 closure.
