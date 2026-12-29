# Executable contraction candidate — 2026-12-12

## Work shown
### Assumptions and hypotheses
Pinned visible main f6bf3b172946dd934e1efae8c7df40bce1581563 contains the
reverse archive. PR #710 head c8a90abec0c1ce92a2d16025387ae6a281439a9b
and #711 head 3bbee57f52877e41d38abd718f753b0f05ecb244 were inspected;
#711 does not supply this producer. #435 head c297a1e468f70a98da05bb14fc35c52aa4042022
provides backwards and verify_shortest_distance_bounds; reuse both directly.
This is implementation of the existing reviewed contract, not a new theorem
route. See prior route preflight best-peres-reverse-quantitative-2026-12-11.json
and its Best–Peres literature and native occurrence audit.

Input: a supplied finite carrier of distinct positive strict physical overlap
states, existing exact ternary Perron tables constructed from the substitution.
The physical shift is the negative of Lean's top-minus-bottom offset. Exact
cubic arithmetic is checked and bounded; overflow or cap exhaustion refuses.
No arbitrary carrier realizability or global seed completeness inferred.

### Derivation / reduction
Enumerate all ordered child positions, recompute strict positive targets,
require every such target in the support, and record a positive diagonal
position pair for each losing row. Zero intersection is ignored. Recompute
total child mass and require beta times parent mass. Use indexed reverse BFS
from loss rows and independently check ranks, all-edge inequalities, and
descending selected literal occurrences. D is one plus maximum finite rank
(empty support gives D=1). Compute N^D h by repeated multiplicity preserving
row action, and beta^D h in parallel. For dyadic q=(den-1)/den check
den*N^D h <= (den-1)*beta^D h using exact signs at the Perron root.
The verifier reconstructs the entire row table, checks ranks independently
of BFS, and replays the block comparison. Default pair cap 20 million,
denominator cap 2^20; checked arithmetic can refuse sooner.

### Evidence and replay
Python independent rational calibration:
python -m pytest tests/test_best_peres_contraction_oracle.py -q
Five tests passed locally. These equal-length fixtures calibrate the
algorithm, not the irreducible Pisot domain.
Mojo candidate: kernel/psc/best_peres_contraction.mojo and
kernel/tests/test_best_peres_contraction.mojo; intended replay from kernel:
mojo -I . tests/test_best_peres_contraction.mojo
Lean candidate: BestPeresExecutableBlock.lean beside #710 archive; consume
takes explicit D and q and native normalizedCounts and invokes block_decay.
Neither toolchain is installed here; no compilation, axiom or hosted receipt.
The adapter is conditional on the native block inequality, not a verified
serialization/reflection proof. The physical cubic labels require a
source-pinned correspondence to native Parikh packets before use as Lean
evidence. Public entry points accept existing trusted Perron tables.

### Negative controls
Independent oracle passed incomplete support, duplicate fabricated literal
multiplicity, closed strict cycle, empty carrier, boundary-only state, and
false block coefficient. Mojo test source includes productive graph, empty
carrier, boundary intersection, forged occurrence and cap exhaustion.
Native closed-cycle and incomplete-support executions remain pending.

### Non-claims / remaining gaps
No universal productivity, finiteness, PSC, C4 or S-adic result. No governed
promotion. Native compilation and regression execution, source-pinned
physical-to-Parikh/Lean comparison and serialization remain outstanding.
Publication authorized for PR review; merge contingent on native and repository checks.
