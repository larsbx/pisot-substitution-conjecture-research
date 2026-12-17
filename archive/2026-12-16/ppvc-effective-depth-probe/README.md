# Probe behind the effective vertex-coincidence depth note — 2026-12-16

Exploratory provenance for the comparison table of
[`docs/ppvc-effective-depth-bound-2026-12-16.md`](../../../docs/ppvc-effective-depth-bound-2026-12-16.md) §5.
It is **not canonical code and not a certificate** (AGENTS.md): it uses
floating-point conjugates (`sympy.nroots`, `numpy`) for the radii, the
overlap test and the bounds `N_box`, `N_vol`.

What it does, per specimen: build the Proposition V box graph from the start
radii `R_m`, compute first offset-zero depths by reverse BFS, the cycle
vertices by Tarjan SCC, and the two counts of Lemma 2.

Model check: its recurrent counts and `K_V` (Tribonacci 14/3, golden pump
716/15, cube 1,166/17; plastic `K_V = 14`) agree with the values pinned by
`kernel/tests/test_vertex_coincidence.mojo` and §§3, 5.4 of
`docs/p1b-vertex-coincidence-box-2026-10-02.md`.

## Replay

```sh
cd archive/2026-12-16/ppvc-effective-depth-probe
sha256sum -c SHA256SUMS
python3 -I box_bound_probe.py | diff - box_bound_probe.out
```

Recorded with Python 3.13.18, sympy 1.14.0, numpy 2.5.3 (about 4 minutes).
The exact follow-up belongs in `kernel/` (see the note's non-claims).
