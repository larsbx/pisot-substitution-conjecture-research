# Source decision: raw literal degree-three layer and the determinant sector (2026-12-10)

Main `25d3a971170cb02af32b1b82df157fd46a979ce2` (#705), [repository-first receipt](route-preflights/2026-12-10-c4-raw-degree-three.json). Continues the "Next" line of the [#705 archive](../archive/2026-12-08/c4-unit-leading/README.md) and item 3 of the [unit frontier audit](c4-unit-frontier-and-endpoint-audit-2026-12-08.md).

## Proposed claim

For an actual strict system `C` over a primitive substitution `σ` on three letters with irreducible Pisot incidence `M` and first defect degree three: (i) #705's raw ordered first layer `D₃` is the canonical `K₃`, and its literal first degree equals `defectDegree C`; (ii) every literal column satisfies `M^{⊗3} D₃(p) = det M · D₃(p)`; (iii) `D₃ N = det M · D₃` for the ordered occurrence operator `N` (all repeated red children); (iv) each coordinate `p ↦ K₃(p)(abc)` is an integral `det M`-harmonic function on the actual occurrence lists; (v) `1 ≤ rank D₃ ≤ 2`. No unit or nonunit hypothesis, no swap closure, no periodic injectivity.

## Prior art and transfer

| Source | Transfer and boundary |
|---|---|
| Manuscript `thm:deg23` (iii) and `comp:defect`; canonical `Psc.Degree3Sector`, `Psc.StrictSystem.StrictSystem.deg23_iii` | Already proves (ii) and the rank bound for the canonical signed columns `K₃(T)` of every state, through the swap closure; flat carriers are covered. Nothing here reproves the sector. |
| Ree's shuffle characterisation of Lie elements, as used by `Psc.Lie3` (`shuffleAnnih`, Lyndon basis) | Standard; the identification `K₃ ∈ Lie₃` for `∼₂` pairs is canonical (`k3_shuffle_left/right`). Not re-inspected in this session. |
| Rigo–Salimov (TCS 601, 2015) and Rigo–Stipulanti–Whiteland (EJC 118, 2024), inspected for #705 | Scattered counts with multiplicity and Pascal concatenation; transfer exactly to the raw coefficients. No fixed separating degree and no strict-carrier statement follow. |
| Barge (Bull. SMF 143, 2015), inspected for #705 | No statement about the determinant sector of a strict carrier; no transfer. |

No new primary source was inspected: the claim is a binding of two repository-proved layers whose literature decision is the [#705 record](c4-unit-leading-stop-go-2026-12-08.md). The determinant sector itself is a reductio constraint, not a contradiction: nonzero primitive tensors exist in the two-dimensional `ker(Φ₃ − det M) ∩ Lie₃`, for unit determinant ±1 as for nonunits.

## Decision

**Go, narrowed to an adapter plus its literal consequences.** Reuse `StrictSystem.deg23_iii` with `lexNorm`; prove only the coefficient, degree and Kronecker-coordinate identities and derive (ii)–(v). Controls: the census state over `011 / 2 / 120` (det `+1`) is not det-harmonic after one literal inflation; a Parikh-balanced pair with `K₂ ≠ 0` is refused by `Lower 3`; the exact sector dimension is 2 for both unit fixtures and the census substitution. Excluding the two-dimensional sector needs a realizability argument (literal ancestry, seam or occurrence-measure constraints) and is not attempted here.
