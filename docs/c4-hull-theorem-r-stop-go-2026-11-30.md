# Theorem E and Theorem R on the hull: source decision

**Status:** Source decision for the remaining Lean items of the roadmap's
[parity row](research-roadmap-2026-09-21.md):
1. the concrete twin and original-hull identifications;
2. the complete periodic range from Theorem E;
3. the signed-factor and dimension inputs of Lemma S+.

Starting revision: `main@e44cf979` with this branch's classification. No governed claim
changes.

## What each item needs

| Item | Mathematical content | Formalizable now? |
| --- | --- | --- |
| Complete periodic range (Theorem E, Theorem R items 1–3) | the [twin-endpoint](c4-nonunit-twin-endpoint-2026-11-21.md) and [residue](c4-nonunit-rank-two-residue-2026-11-21.md) deductions: seam tilings, left/right branch existence, the periodic rays, the endpoint step, and the graph step | **Yes, on the actual hull**, from named twin and eventual-range inputs |
| Concrete twin | Barge, [arXiv:1301.7094](https://arxiv.org/abs/1301.7094), Lemmas 13–14 and Theorem 17, through the [trivial-stack](c4-nonunit-trivial-stack-2026-11-21.md) Theorem T: coincidence rank, the stack relation `≈_s`, regional proximality and the overlap space | **No.** None of coincidence rank, `≈_s` or regional proximality is defined in Lean. It stays the input structure `Twin`. |
| Lemma S+ inputs | the dimensions of `H¹(Ω; ℚ)` and `H¹(Ω_p; ℚ)` and the signed factor `hₙ r̄ = (X + 1) q̄₁` ([rank-two wall note](c4-rank-two-wall-2026-11-16.md), §7) | **No.** Lean has no tiling cohomology (Anderson–Putnam or Barge–Diamond) to state them in. The algebraic consequence `cube_zero_of_signed_factors` is already proved. |

## Inputs kept named in the Lean statement

- **`Twin`:** an involution without fixed points that commutes with inflation, carries exact
  right- and left-asymptotic pairs to such pairs, and never pairs two tilings with a vertex
  at the origin. These are (T1) with (R3), and Corollary V.
- **`EventualRange`:** every periodic letter lies on an eventual edge (Lemma 7(2) of the
  [(F)-class note](c4-geometric-f-class-2026-11-16.md)), and the cycle bound
  `|L| + |R| ≤ |E|` (Theorem H3 with Lemma 7(3)).

## Decision

**Proceed** with item 2 on the actual hull. Prove both orientations of Theorem E and Theorem R
items 1–3, with the parity conclusion through the classification. **Defer** items 1 and 3, for
the reasons above.
