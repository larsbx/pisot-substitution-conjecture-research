# Native nonconjugacy of the literal determinant-two family

**Scope:** every integer parameter `k ≥ 1`. The exact ordered literal
substitution is `(1,01^k2,001)`. The canonical greedy comparator is
`(0^k1,002,00)` at `k ≥ 2`, and `(001,2,03,4,00)` at `k = 1`.

The [written proof](../../../docs/c4-family-nonconjugacy-2026-12-12.md)
establishes different rational first Čech ranks and therefore nonhomeomorphism
of the Perron-length tiling spaces. This archive also contains the full native
Lean argument, including recognition and the actual symbolic suspension
correspondence—not just a finite graph calibration. The final endpoint
`Psc.C4FamilyNonconjugacyFinal.every_positive_parameter_no_shift_conjugacy`
quantifies over the legal word shifts and only assumes the positive integer
parameter. The displayed comparator geometries are actual ordered
substitutions, not an unrelated substitution with the same polynomial.

## Work shown

### Assumptions and hypotheses

Base `09f55e0b9b943e19afb06bca347f526de7676235`, tree
`bcbf656caf7dc6e4f8518009183dc0058bdd9179` (main after #712). The pinned Lean
version is `4.34.0-rc2`, commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`;
external Mathlib commit `4edb0dbaa3b3cf729d86d1e2f035474d5ae2ac09` plus all other
manifest package revisions are checked by the fresh replay. No native proof
object is reused from another PSC checkout; the explicit external package
binary-cache boundary is described in [REPLAY-LEAN.md](REPLAY-LEAN.md).

The generic H3/H4 lemmas retain their full hypotheses. The final concrete
composition proves them at the actual common expanding root, and supplies
positive length eigenvectors, placed primitivity, injective and surjective
inflation separately. The abstract legal-word suspension uses finite discrete
alphabets and actual primitive expansive length substitutions, not a surrogate
Cantor system. Every one of these premises is discharged for the final family.

### Derivation / reduction

| Module | Role |
| --- | --- |
| `C4ParameterFamilyGreedy` | Greedy digits, exact remainder termination, uniqueness, and simple-Parry construction |
| `C4FamilyNonconjugacyRoot` | Expanding root existence and uniqueness from literal incidence |
| `C4FamilyComparatorGeometry` | Concrete positive lengths and actual placed primitivity levels 2, 3, 6 |
| `C4FamilyNonconjugacyER`, `C4FamilyNonconjugacyBinding` | Actual finite graph labels, incidence injectivity, connected ER, ranks 4/3/5 and greedy link |
| `C4FamilyLiteralRecognition` | Exact literal parent recovery at the common root |
| `MarkerParentRecognition`, `C4FamilyComparatorMarkers` | Unique placed terminal-child marker recovers parent label and start |
| `C4FamilyComparatorNoRepeat`, `C4FamilyComparatorRecognition` | All-iterate literal adjacency invariants exclude consecutive unmarked parent type, giving actual legal inflation injectivity |
| `H4PrimitiveOnto` | Actual closed inflation image and placed recurrence give surjectivity |
| `H4CechHomeomorphism`, `H4Nonhomeomorphism`, `C4FamilyNonconjugacyH4`, `C4FamilyGeometryNonconjugacyH4` | Reuse source-replayed `H4Closure.h4`; compare Čech ranks under homeomorphism, bind concrete geometries |
| `C4GenericSymbolicSection`, `C4GenericSymbolicLanguage` | Actual origin transversal and complete legal two-sided itinerary homeomorphism |
| `UnitSuspension`, `C4GenericHullSuspension`, `C4GenericSymbolicSuspension` | Closed endpoint-glued quotient, roof rescaling to ordinary hull, symbolic conjugacy lift |
| `C4FamilyNonconjugacyFinal` | Exact common root and greedy comparator, hull nonhomeomorphism and actual symbolic nonconjugacy for both parameter cells |

The key recognition argument is local: each nonfinal parent has a unique
nonzero child marker. Its label and literal placed offset identify the
parent label and start. The only unmarked type cannot repeat: the three-letter
comparator excludes `22`; the five-letter exceptional comparator excludes
`33`, and therefore `44`. These are invariants of all literal iterates,
transported to actual placed legal seams. A predecessor of an unmarked
parent is therefore marked; the recovered predecessor end fixes the start
of the unmarked parent in both preimages. Positivity and unique tiling of
the line eliminate any conflicting marked successor. This is injectivity on
the legal hull, not on unrestricted all-zero tilings.

The symbolic interface does not require a constant physical roof: the
unit-strip quotient identifies precisely `(x,1)` with `(shift x,0)`.
Rescaling each strip by its own positive tile-length roof yields the actual
ordinary hull; the final proof uses compactness and Hausdorffness of the
ordinary local topology. Its homeomorphism is a topological correspondence,
not a claim of time-preserving conjugacy between differing roof flows.

### Evidence and replay

Run the following independent checks from the repository root:

```sh
A=archive/2026-12-12/c4-family-nonconjugacy
python3 "$A/c4_family_nonconjugacy.py" | diff -u "$A/oracle.expected.txt" -
python3 "$A/check_ap.py" | diff -u "$A/ap.expected.txt" -
python3 "$A/check_recognition.py" | diff -u "$A/recognition.expected.txt" -
python3 "$A/test_replay_lean.py"
```

The finite replay computes greedy digits exactly in Q[x]/p, uses affine run
supports for the entire `k=2+n` cell and independently checks literal legal
and stable ER graphs at `k=1,2,3,4,16,10^6`. Ten rejection controls pass;
the independent collared Anderson–Putnam implementation agrees on both
ranks and determinant at five calibration parameters (ten substitution
instances). Marker recovery additionally replays 171 legal parent windows
with marked anchors (`k=1,2,3,16`), five malformed-control refusals, and
an exact ambiguity witness for unrestricted all-zero tilings. The affine
cell independently confirms marker support and absence of repeated final
parents at all k≥2. Finite window coverage is not used to prove an unbounded
language theorem. Existing production Mojo H1 machinery is unchanged; the
new Python files are independent validation only.

See [fresh Lean replay instructions](REPLAY-LEAN.md). The `Audit*.lean`
files name the exact endpoints; the fresh script checks every recursive axiom
receipt, source SHA-256 and the exact pinned base and manifest. Local initial
endpoint receipts are in `receipts/`; no generated `.olean` artifacts are
included. The complete fresh run and final verification summary are recorded
separately below after acceptance.

### Negative controls

- The exceptional same-cubic three-letter companion cannot be the greedy
  comparator: the actual endpoint digits are `20102` and not `122`.
- A false legal or eventual seam, an omitted periodic edge, a transient
  flap inserted into ER, an isolated artificial endpoint or a missing
  incident endpoint is refused. The connected square and stars have the
  claimed exact vertex sets.
- Zero is not a unique marker: two literal zero offsets refute it in each
  comparator. The forbidden repeated final seams `22`, `33`, and `44` are
  proved absent, while `00` is positively witnessed as legal in both
  comparators. Repeated unmarked parents or unmatched zero prefixes are
  rejected in the independent replay. The two distinct partitions of the
  unrestricted all-zero grid show why legality matters.
- A nonexistent or ambiguous endpoint audit, a custom axiom, a `sorry`,
  or a missing receipt fails the replay parser. The parameter guard is not
  erased. No theorem claims native recognition for all primitive substitutions.

### Non-claims / remaining acceptance

This is an independent structural theorem, not a new proof of the stationary
PSC or a stronger spectral assertion. The archived local source proof is
separate from hosted exact-head CI, canonical proof-bank registration,
publication and independent human review. The five-letter comparator is
reducible at the characteristic-polynomial level; no irreducible-spectrum
import is used in the nonconjugacy argument. The native theorem excludes
actual tiling-space homeomorphism and symbolic shift conjugacy; it does not
rule out all forms of measurable or Cantor-base orbit equivalence.

## Fresh-source replay result (2026-12-12)

**PASS** — 94 freshly compiled project/archive modules, including 21 new
candidate modules; 14 audit scripts, 114 distinct standard-only recursive
axiom receipts. Every reached PSC and H4 source was rematerialized from its
pinned Git blob. All 35 candidate/audit source digests matched the material
actually compiled. Exact compiler and package identities are recorded in
`receipts/fresh-source-provenance.json`; `receipts/fresh-source-replay.log`
records the successful module/audit sequence, and
`receipts/fresh-axioms.json` preserves the resolved endpoint names and axiom
sets. This is the complete local archived replay with the manifest-pinned
external library object cache, not a hosted PR verification.
