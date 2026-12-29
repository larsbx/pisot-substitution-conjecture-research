# Normalized producer refinement and exact cap boundary (#46 P1.2)

## Work shown

### Assumptions and hypotheses
The vendored normalized builder uses literal normalized children, terminal coincidences, FIFO discovery and explicit state/length caps. Actual ordered finite reachability is the existing native terminal graph. No extra Pisot or determinant premise for the quotient/lift result.

### Derivation / reduction
Candidate Lean theorem: the independently defined normalized reachable set is exactly the image of the actual native ordered carrier under lexicographic track normalization; lifting the normalized set by swap recovers the actual ordered carrier. Row normalization preserves original order/multiplicity under swap. Native finiteness therefore transfers to normalized finiteness. The exact cost of the ordered lift of a balanced normalized list equals twice the nonterminal normalized expansion sum, and the expansion cap is admissible exactly when it meets both this sum and the single-inflation bound.

Canonical Mojo changes: align direct API and emitted v1 cap domain (positive, at most 99,999,999), compute exact ordered expansion before ordered orientation/row allocation, retain the per-row budget checks, verify final total equals preflight. The borrowed vendored builder is untouched. Its normalized discovery occurs BEFORE preflight; the expansion budget is not a total time/memory budget on that discovery or serialization.

### Evidence and replay
Independent exact integer reconstruction of minimum cap triples (normalized count, max word length, max of exact ordered expansion and single inflation bound): Tribonacci (6,4,44), nonunit (69,53,5764), identity (3,2,12), long 01/22/100 (1502,48020,16424208). Candidate runtime tests at the exact nonunit and identity boundaries and individual one-short refusals, plus independent oracle exact-boundary tests for all three small specimens. Existing canonical replay of all four specimens retained. Added native source-bound Lean gate requiring 18 named standard-only receipts. No local Lean/Mojo execution.

### Negative controls
Each independent one-short cap, out-of-domain direct API caps, existing cap refusal/absence of summary, nonproductive identity and existing independent strict replay. Preserve original sources and failed receipts.

### Non-claims / remaining gaps
This is a mathematical normalization/ordered-lift and cost correspondence, not a formal proof of Mojo machine execution or queue tie-breaking. The normalized builder completeness under state and length bounds, exact canonical BFS ordering, checked machine arithmetic/resource refusal and all-field Lean replay remain to be accepted. G1 does not imply representability under finite v1 caps. No #46 closure. Do not merge before applicable CI and upstream #721 acceptance.
