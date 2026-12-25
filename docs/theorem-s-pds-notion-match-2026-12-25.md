# Does #744 prove the pure discrete spectrum that Theorem S uses? — 2026-12-25

**Status:** definition trace, not reviewed. **Finding: yes, for every ternary
PIP substitution.** The comparison is a written argument, not a Lean theorem.
It changes no ledger node, claim status or proof-bank entry.

## 1. The two statements

- **Supplied.** `Psc.ExternalP02.stationary_native_pair`
  ([source](../archive/2026-12-16/p02/PaperLibNativeConclusion.lean)) gives
  `NativeHullPurePoint` of `geometryOfPerron s β ℓ` for *every* positive Perron
  row `ℓ`. It says that translation on `LocalHull` has exactly one invariant
  Borel probability `μ`, and that its eigenfunctions span a dense subspace of `L²(μ)`.
- **Needed.** The first arrow of
  [Theorem S](p1b-vertex-coincidence-box-2026-10-02.md#51-a-sandwich-proved-imports-audited-2026-10-04)
  needs `cr = 1`. Its source is Barge, arXiv:1301.7094, Theorem 4(5), and
  arXiv:1505.04408, §1 item (2): the `R`-action on the tiling space `Ω` has pure
  discrete spectrum iff `cr = 1`. There, pure discrete spectrum means that the
  eigenfunctions span `L²` (1505.04408, §1).

The symbolic half of #744 (`NativeShiftPurePoint`) is not what Theorem S uses.

## 2. Comparison

Barge's definitions are read from 1301.7094 §2 and 1505.04408 §§1–2. The second
states the tiling space for `β`-substitutions; the general case is the same.

| Item | Barge | Native | Why they agree |
| --- | --- | --- | --- |
| Tile | marked closed interval | `(a, x)` with support `[x, x + ℓ a)` | `(a, x) ↦ ([x, x + ℓ a], a)`. Lengths are bounded below, so tilings are locally finite, and "cover with disjoint interiors" is "each point in exactly one half-open tile" |
| Lengths | positive left eigenvector of `M` | `PscPerronLength`: `ℓ > 0`, `ℓ M = β ℓ` | Same equation, same column convention. All scalings are covered |
| Legal tiling | every finite patch lies in some `Φ^n(τ)` | `Legal`: the tiles meeting `(−R, R)` lie, after translation, in a supertile, for every `R` | Each window meets finitely many tiles, forming a patch; each patch lies in a window |
| Topology | tiling metric: small translation plus agreement on a large ball | `nhds_patch_basis`: the same, proved as a neighbourhood basis | Two small translations combine into one, at the cost of a slightly smaller ball |
| Action | `T ↦ T − t` | `translate t T = T − t` | Identical |
| Measure | the unique invariant Borel probability | existence and uniqueness are part of the predicate | Identical |
| Eigenfunction | `L²` eigenfunction of the `R`-action | nonzero `f`, one real `ω`, `f(T − t) = e^{iωt} f(T)` for each `t`, `μ`-a.e. | This is the Koopman equation in `L²`. `ω = 2πb` only renames frequencies |

## 3. Hypotheses

| Needed by | Condition | For ternary PIP |
| --- | --- | --- |
| #744 | a positive power of `M` | primitivity |
| #744 | irreducible characteristic polynomial; other roots `0 < abs(z) < 1` | irreducible Pisot; zero is not a root of an irreducible cubic |
| Barge | primitive, Pisot inflation | yes |
| Barge | no translation period | A periodic tiling has rational letter frequencies. These are a right `β`-eigenvector of `M`, so `β` would be rational, against irreducibility |

Neither side assumes a unit determinant.

Theorem S applies the result to `T(i, P)` and `T(j, Q) + <ell, w_0>`. Both are
in `LocalHull`: their patches lie in some `sigma^{rn}` image
([Theorem B](p1b-strict-zipper-periodic-pair-2026-10-02.md)), and legality is
translation-invariant (`legal_shift`). `Phi^r` has the same tiling space as `Phi`.

## 4. What would not match

- **Unit roof.** Constant tile lengths are not a Perron row for general
  `sigma`. Pure discrete spectrum of that suspension is a different statement.
- **Transposed incidence.** Lengths from the right eigenvector fail
  `perron_word_length`, so `geometryOfPerron` cannot be built from them.
- **The exact-agreement hull.** `S.Hull` with its own metric has a finer
  topology. #744 correctly uses `LocalHull`.

## 5. What stays open

- Independent review of #744 and of this note.
- The §2 dictionary is prose. No Lean theorem mentions Barge's `Ω`, `cr` or the
  maximal equicontinuous factor, so Theorem S's first arrow remains a written
  proof on literature imports.
- Theorem S's own inputs (Theorem B, Proposition F, Theorem R) and Proposition V
  keep their existing review status. They were not re-proved here.

So step (b) of
[Theorem E](ppvc-effective-depth-bound-2026-12-16.md#1-dependencies-and-trust-boundary)
has no known mismatch. Theorem E is still a mathematical corollary, not a native receipt.
