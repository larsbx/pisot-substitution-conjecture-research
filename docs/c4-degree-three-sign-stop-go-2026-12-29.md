# Source decision: degree-three sign rigidity on strict components (2026-12-29)

Main `c4ff3ed54f983d24971729b79529dfc5d776cdfa`, [repository-first receipt](route-preflights/2026-12-29-c4-degree-three-sign.json). This continues the "realizability input" obligation of the [raw degree-three archive](../archive/2026-12-10/c4-raw-degree-three/README.md) and the [December 10 ladder entry](proof-ladder.md#december-10-raw-degree-three-binding).

## Proposed claim

Take an actual strict component `C` over a primitive substitution on three letters with irreducible Pisot incidence `M` and first defect degree three. For every word `abc`, the integral coordinate `T ↦ K₃(T)(abc)` either vanishes on `C` or takes both strict signs on `C`, and some coordinate does the latter. On a strict system, a coordinate that is nonnegative on `C` vanishes on every strict component reachable inside it. The determinant is arbitrary.

## Prior art and transfer

| Source | Transfer and boundary |
|---|---|
| Perron–Frobenius theory for irreducible nonnegative matrices: E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, 1981, Chapter 1; R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., CUP, 2013, Chapter 8 (both cited for the same chapters in the [phase-lattice gate](c4-phase-lattice-index-literature-gate-2026-11-05.md)) | Classical: a nonnegative, nonzero eigenvector of an irreducible nonnegative matrix is positive and belongs to the Perron root. Steps 4–5 of the archive apply exactly this to the literal child operator, with the Perron length as the positive right eigenvector. These chapters were not re-read in this session, and no novelty is claimed for the mechanism. |
| `Psc.PerronCore.pos_of_eigen`, `super_eigen_eq` | The repository's matrix form of the same positivity argument, on a strongly connected `N` with a positive left eigenvector. It is reused in spirit, not in form: the sign statement is needed on literal ordered child lists of a component that is connected only up to swap, where the matrix and normalisation would have to be rebuilt. |
| `StrictComponent.closed_walk_sign`, `no_strictComponent_deg4_of_hasBothSigns` | The degree-four sign route constrains orientations of children (a gauge). It does not constrain the signs of `K₃` coordinates, so there is no overlap. |
| `C4RawDegreeThree.harmonic`, `StrictSystem.deg23_iii` | Supply the integral `det M`-harmonic identity and the Perron data. They are reused unchanged. |

## Decision

**Go, narrowed to a sign-rigidity specialisation.** Prove the literal Perron-length identity, the abstract zero-propagation and minimum-ratio lemmas, and their degree-three consequences, with controls for sharpness at `d = r`, for the need for connectivity, and for the need for swap antisymmetry.

Not licensed:

- any exclusion of the two-dimensional determinant sector;
- any rank conclusion;
- any novelty claim for the Perron–Frobenius step;
- any use of the result as evidence for pure discrete spectrum.

The next refinement, occurrence-measure orthogonality, needs the left Perron vector of the literal child operator and is not attempted.
