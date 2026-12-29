# PaperLib and native PSC: an intermediate chain/moment crosswalk

**Status:** source-attributed correspondence candidate; dedicated fresh cross-source
Lean replay is required. No change to canonical claim status.

## Stop/go (before proof development)

Consulted the tracked tree at `866aa58b91a2b2db1c7e3c5633c982be87387505`,
with the route receipt in [route-preflights](route-preflights/2026-12-13-paperlib-intermediate-correspondence.json).
The following primary source scopes govern the route:

- [Liu–Liu, final source, signed cycles and cycle-size comparison](https://github.com/smilexiaoyu/pisot-substitution-paper/blob/df590834239dcfa8c9e170946674a1c7f51c48e6/main.tex): literal directed population paths, collecting equal signed edges before measuring coefficient mass. Fraction-field cyclicity and regular history argument are separate inputs.
- [PaperLib's pinned actual chain and prefix operator](https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/Native.lean) and [finite comparison](https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/NativeFiniteComparison.lean): use actual coefficient positions, boundary, substitution action and norm inequality. Positivity and irreducible Pisot assumptions are necessary for norm comparison, not for the literal algebraic dictionary.
- [Native degree-two intertwiner](../proof/PscVerif/PscVerif/Intertwiner2.lean)
  and [concentration audit](c4-concentration-attack-2026-11-06.md): native scattered counts and ordered children, not merely adjacent digrams; vanishing degree-two moment cannot be equated to equality of words.
- [Best–Peres pinned source](https://github.com/slakov/pisot/tree/84f475a9b5fa8d0163fb2604c584fbd2ad70ce65) and [its separately scoped audit](best-peres-2026-12-11-audit.md): uniform edit exponents have their own literature-input boundary. Cycle comparison alone is not that estimate.
- [Native literal occurrence transport](../proof/PscVerif/PscVerif/OccurrenceTransport.lean):
  full integral positions, label and prefix/suffix, with top-minus-bottom orientation.

Decision: proceed with the exact first-moment, occurrence and balanced-cycle dictionary,
not a new stationary spectral proof or an attempted equivalence of whole proof systems.
Use native and upstream intermediate declarations only; keep independent source trust.

## Mathematical dictionary

Write $P_z(w)$ for PaperLib's actual `wordChain z w`, $A$ for its
`edgeSubstitution`, and $D_z(u,v)=P_z(u)-P_z(v)$. All coordinates are
integral population vectors, not scalar positions or unordered letters.

For each letter $b$, coefficient at position $x$ is the number of
occurrences having label $b$ and start $x$; native `Mark` is the actual
prefix/selected-letter/suffix split. Its start is $z+\operatorname{Parikh}(p)$.
The two signed coefficients are subtracted **before** any norm is taken.

With $m_a(x,b)=x_a$ on label $b$ and zero on other labels, the actual
PaperLib `edgeScore` defines the moment $F_{ab}$. Direct induction on a word
gives
$$
F_{ab}$P_z(w)$=N_{ab}(w)+z_a|w|_b.
$$
Here $N_{ab}$ is precisely the existing native scattered two-letter count
`Psc.Binomial.n2`. On a balanced pair the origin term cancels, yielding
$$
F_{ab}(D_z(u,v))=K_2(u,v)_{ab}.
$$
Transport `Psc.Intertwiner2.kw_subst` on the three native wedge coordinates,
and use the actual upstream operator identity
$A^nD_z(u,v)=D_{M^nz}(\sigma^n u,\sigma^n v)$, where the upstream push is
the already bound column incidence. No dimension comparison of wedge and
fraction-field cycle spaces is being asserted.

The actual PaperLib boundary is zero at common origin exactly for
`Equiv1 u v`: the word-chain boundary is the difference of endpoint
monomials, and distinct integer exponents have different coefficients.
For the literal reduction $\operatorname{red}(\sigma u,\sigma v)$, every
child is balanced. The parent image chain is exactly the sum of child
chains at translated prefix positions; the recursive sum retains order
and multiplicity. It is not an unordered set or an assumed closed graph.

For a nonzero closed chain of a literal balanced pair in the ternary
irreducible Pisot regime, the first two PaperLib iterates span every
literal closed chain over its fraction field; by the pinned finite
comparison theorem their norms obey an all-depth uniform-in-level ratio
bound. This is a **comparison for fixed pairs**, not an exponential estimate,
an effective constant, or a universal bound uniform over substitutions.
The native incidence and Perron length hypothesis dictionary supplies
the exact premise without importing either spectral endpoint.

## Replay and trust boundaries

Source: [IntermediateCorrespondence.lean](../archive/2026-12-13/paperlib-intermediate-correspondence/IntermediateCorrespondence.lean).
The new isolated workflow rebuilds the actual pinned upstream imports and
the transitive canonical native sources under Lean 4.36.0. It uses the
existing six-declaration word dictionary, with its original version and
receipt surface pinned. It deliberately does not import the full
stationary endpoint, the G1 small-cycle extraction or G1 result, or any
Best–Peres proof. This is neither a change to native Lean 4.34.0-rc2 nor a
canonical proof-bank registration. Exact expected recursive receipts: six
existing word dictionary and 23 new correspondence endpoints; standard
Lean axioms only. Fresh source build and actual kernel output are required,
not just the declared receipt names.

Independent finite calibration:
`python3 archive/2026-12-13/paperlib-intermediate-correspondence/calibration.py`.
This uses direct enumeration and integer arithmetic as an independent
calibration, **not** a new canonical executable or proof of the universal
statements. Keep the `0110/1001` counterexample to equating zero degree-two
defect with zero signed chain or literal coincidence. Reject unbalanced
tracks, label-only matching and reversal of the track order. The dedicated
gate rejects nonstandard, missing, extra and duplicate receipts; source
checks cannot substitute for actual Lean compilation.

## Remaining correspondence

- The full dynamical carrier/topology/action/measure equivalence (P0.2)
  is separate, as is the pending G1 exact-head replay (#44).
- Exact finite support, least hitting depth, executable renewal certificates,
  and serialized reflection remain #46.
- Higher-degree tensor/free-Lie moments and literal C4 seam/recurrent
  exclusions are not supplied by the degree-two identity; preserve #461.
- The Best–Peres uniform tagged mismatch exponent is not identified with
  PaperLib's pairwise coefficient-norm comparison.
- No independent human validation, all-alphabet native extension, or
  S-adic spectral claim. The classical external theorem retains its
  separately audited proof and attribution.

### Initial local evidence

The pinned-base whole-tree route scan and preflight passed (six affected
research paths). The source controls checked all ten explicit upstream
source/toolchain pins, the pinned word dictionary and helper gate, and all
14 actual native transitive modules in the candidate dependency closure.
The 23 declaration names and six reused names are an **expected** receipt
surface, not actual kernel results. Source/receipt mutation controls,
Python syntax, YAML parsing and Git diff integrity passed. Independent
finite calibration: 6,552 positioned first moments, 66,430 boundary pair
checks, and 5,404 complete ordered child-chain decompositions. See the
[deterministic receipt](../archive/2026-12-13/paperlib-intermediate-correspondence/calibration.json).

Local full cross-toolchain compilation was not performed: the executor
has no installed Lean 4.36.0 toolchain and insufficient free space for the
fresh dependencies. The dedicated hosted workflow is the acceptance
vehicle; the PR remains a candidate until it passes at the exact head.
