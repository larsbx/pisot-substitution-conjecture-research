Warning: truncated output (original token count: 230684)
Total output lines: 3767

# Side-notes ledger

**Status:** live, append-only working ledger. It records side findings so that
no session re-spends cycles on them: refuted mechanisms, redirected routes,
specimens already settled by the literature, withdrawn figures, finite
observations, and tooling pitfalls. It changes no claim status; each entry
points to the note or receipt that carries the evidence. Policy:
`AGENTS.md`, "Record side findings".

Entry format: date · finding · evidence locator. Add entries at the end of the
right section; correct an entry by adding a dated correction under it, never
by deleting it.

## 1. Refuted or retired mechanisms (do not re-attempt)

- 2026-10-02 · One-step descent of the contracting size `q(t)` (or of
  `max_k |sigma_k(t)|/B_k`) as a local reason for boundary hitting: fails on
  234 of 1,166 recurrent vertices of the cube specimen. ·
  `p1b-vertex-coincidence-box-2026-10-02.md` §5.2
- 2026-10-02 · Endpoint hitting (first common vertex on the leftmost or
  rightmost chain): fails on the golden pump (8 of 716). · same, §5.2
- 2026-10-02 · First-hit depth ≤ contracting lower bound `m_0` + small
  constant: excess reaches 14. · same, §§5.2, 5.4
- 2026-10-03 · Ratio laws `K_V <= c / log(1/mu)` with `c = 3.2` or `4`:
  violated on images ≤ 4 (1,506 and 72 specimens). The existential form
  (Conjecture UH) stays open. · same, §5.5a
- 2026-10-03 · One-tile reduction (every recurrent vertex reaches a catch-up
  hit): false; 360 corpus specimens fail, 210 totally. · same, §5.6b
- 2026-10-04 · One-step M-adic valuation ascent as a local mechanism for T2:
  holds on none of the 210 (corpus) or 654 (total length ≤ 8) catch-up-free
  specimens; ascent depth reaches 25. · same, §5.6d;
  `kernel/valuation_ascent_census.mojo`
- 2026-10-04 · Universal noncoincident-cycle exclusion: retired earlier
  (flipped Tribonacci); formal carriers confirm that coincidence-free cycles
  are ubiquitous (13,260 on the corpus), realized or not. ·
  `formal-overlap-carriers-2026-10-04.md`
- 2026-06-13 (archive) · H3 letter-graph / affine-fixed-point trapped
  detector: transpose bug (offset matrix is `M`, not `M^T`) and wrong object.
  · `archive/2026-09-08/notes_2026_06/H3_LETTERGRAPH_BUG_2026_06_13.md`
- 2026-06-13 (archive) · Collar certification lemma `R(C) <= L_sigma`:
  refuted. · `archive/2026-09-08/notes_2026_06/COLLAR_LEMMA_REFUTED_2026_06_13.md`

- 2026-10-06 · Hub-guarded nonincrease of the physical cut potential `|i-j|`
  on target-free PIP occurrence transitions is false: replayed cycle
  `396,820` has hub word `1,1` and offset `0,1,0`; its first edge selects an
  actual interior child. The support is productive, so this is a local
  monovariant negative, not a strict component counterexample. ·
  `c4-ordered-hub-offset-negative-2026-10-06.md` §3;
  `evidence/ordered-hub-packets-2026-10-06/`

- 2026-10-12 · **Retired: predecessor contraction for full BPA closure.**
  The proposed parent-bound `beta * L(s') <= L(s) + D` from one selected
  child `s` of `sigma(s')` is invalid: Parikh-contact decomposition can
  distribute inflated parent mass among multiple children. Do not use it
  to infer finite reachable balanced-pair closure or G1. **Retain only the
  conditional K2 result:** a dominant length-two swap source and K2
  additivity imply that *if its reachable balanced-pair closure is finite*,
  some recurrent SCC has transition spectral radius at least
  `beta * |beta_2|`; finiteness is still an unproved hypothesis. ·
  `docs/k2-load-bearing-scc-salvage-2026-10-11.md` §§"Conditional theorem:
  load-bearing SCC under finite closure", "Retired proof pattern:
  predecessor contraction"
- 2026-10-12 · **Withdrawn box-walk radius-eight extremum.** The reported
  constrained exhaustive `n=3, L=3` maximum of 8 lacks a preserved
  family predicate, saturation proof, original program, run budget, and
  output; a plateau is not transition closure. Exact deterministic
  **single-specimen, aligned-prefix** replay on
  `sigma=(001,22,220)`, swap `01|10`, depths `0..9`, budget
  `30000` symbols per side, has radii `8` at depths 6–8 but `10`
  at depth 9, first attained at cut `9054` with defect `(5,5,-10)`.
  This refutes 8 for that observable only, not an undefined historical
  comp-set quotient. No `R*(3,3)` extremum or universal radius law is
  certified; further depth beyond the budget is not a saturation verdict. ·
  `docs/audit-2026-10-11-boxwalk-extremal.md` §4;
  `evidence/boxwalk-radius8-depth9.json`;
  `kernel/boxwalk_radius_probe.mojo`

- 2026-10-12 · **Progress-indexed radius hypothesis preserved.** The
  withdrawn radius-eight *global maximum* may instead have been a running
  maximum limited by inflation depth or enumeration progress; the original
  cursor, family, and stopping rule are unavailable, so this is an **open
  interpretation**, not a recovered exhaustive result. For the specified
  aligned-cut witness, the fully measured cumulative envelope
  `R_<=D=max_{d<=D} r_d` is `8` at `D=8` and `10` at `D=9`;
  it is nondecreasing **by definition** and is only a lower bound on the
  eventual radius. In a family scan the running maximum over completed
  specimens is likewise a lower bound until all specified jobs finish;
  neither progress plateau proves saturation. Progress-dependent
  `R_<=D <= f(n,L,D)` bounds or certified state-progress stopping
  criteria remain viable **research targets**, not established laws. ·
  `docs/audit-2026-10-11-boxwalk-extremal.md` §4,
  "Progress-dependent bounds remain a live possibility";
  `evidence/boxwalk-radius8-depth9.json`

- 2026-10-12 · **Do not revive the box-walk one-step shortcuts.**
  Spectral contraction to zero ignores affine prefix forcing; common-boundary
  gap `<= L`, child-box subset inclusion, a specimen-independent absolute
  radius, and one-step length/first-letter monovariants were rejected by the
  October 11 thread. The thread's raw counterexample runs are not preserved,
  so treat them as **unverified research negatives**, not individually
  certified disproofs. The sampled formulas `2(L-2)` and
  `(n-1)(L-1)`, and a depth-`<=5` saturation shortcut, remain unproved;
  the explicit depth-nine aligned-cut witness separately refutes any such
  proposed bound below 10 **when applied to that observable**. ·
  `docs/audit-2026-10-11-boxwalk-extremal.md` §§"Claims retracted or
  not to re-attempt", "Extremal-search reframing"


- 2026-10-15 · **Correction to box-walk reachability claim (2026-10-12 notes and PR #253).**
  The historical `box_walk_recurrence.py` zero-stuck count comes from
  reverse reachability to the *zero imbalance vector*, although a genuine
  diagonal child requires zero imbalance **before equal next letters**.
  Example `12|21` has a terminal zero return and no diagonal child.
  Projected vector edges collected across different occurrences can also
  splice nonrealizable paths; observed depth-wise edge plateaus do not prove
  substitution successor closure. “Every vector can reach zero” is therefore
  **not** a matched-origin or SCC-productivity certificate. Correct
  conditions: occurrence/address-compatible path lifting, target-aware
  equal-letter zero-return, complete finite successor closure and explicit
  seed/vertex quantifier coverage. Existential escape does not mean every
  infinite path must hit a target. No PSC/G1/SCC Producer claim changes. ·
  `docs/boxwalk-reachability-realizability-audit-2026-10-15.md`;
  `docs/audit-2026-10-11-boxwalk-extremal.md` (2026-10-15 correction)

- 2026-10-15 · **Scope of exact depth-nine radius witness.** The replayed
  `sigma=(001,22,220)` has characteristic polynomial
  `x^3-4x^2+4x-2` and a **complex** secondary pair. Its aligned-cut
  depth-nine radius `10` refutes a radius-eight bound *for that observable*
  but alone says nothing decisive about a proposed **real-secondary-only**
  radius bound or the unrecovered staircase/comp-set statistic. Do not
  transfer across observable, seed, or spectral regime. ·
  `docs/boxwalk-reachability-realizability-audit-2026-10-15.md`;
  `evidence/boxwalk-radius8-depth9.json`

- 2026-10-22 · **Class-A literal d=1-to-d=2 carrier transfer refuted uniformly.**
  The accepted 89-row strict-overlap carrier for `d=1, eps=+1` cannot be
  transplanted unchanged to `d=2, eps=+1`, for any integer `n>=4` (within
  the plus PIP domain `n>=0, 1<=d<=2n+11`). Its historical row
  `(top,bottom,s,y,a,b,A,B)=(y,y,0,-2,-1,0,0,0)` includes the formal state
  `(y,y,w)` with `w=(-n,n+2,-2)`. At the unique positive root of
  `P_2(n,h)=1-(n+1)h-(n+2)h^2-2h^3`, `h=1/(beta-1)`, monotonicity and
  `125 P_2(n,1/5)=88-30n<0` give `0<h<1/5`. The necessary strict-overlap
  margin is `T(w)+L_y=1-h-2n h(1+h)=-1+h+4h^2+4h^3<-76/125<0`:
  the tiles are disjoint, not boundary-touching. This retires the literal
  carrier transfer, **not boundary hitting**; it asserts neither seed
  reachability of the formal witness nor nonproductivity or a PSC
  counterexample. The accepted d=1 proof is unaffected; a d-dependent,
  sign-aware carrier remains the constructive target. Evidence: written
  all-parameter argument in `docs/class-a-residual-geometry-2026-10-22.md`,
  "A uniform obstruction to transporting the 89-row gap-one carrier";
  canonical `kernel/psc/class_a_residual_geometry.mojo`
  (`_check_d2_nontransfer_rows`), with the historical row in
  `kernel/psc/class_a_typed_carrier.mojo` (`template_rows`);
  independent sparse-polynomial oracle
  `oracles/python/class_a_residual_geometry.py` (`d2_witness`);
  `kernel/tests/test_class_a_residual_geometry.mojo` (exact native
  `n=4,d=2` strict-overlap refusal, invalid-sign and missing-row controls)
  and `tests/test_class_a_residual_geometry.py` (both-sign identities and
  corrupted-identity controls). Replay: the note's "Replay, negative
  controls and precise next obligation" and
  `.github/workflows/class-a-residual-geometry.yml`. No claim status changes.

## 2. Redirected routes (no lever there; see the decision)

- 2026-10-05 · The `CU` / one-tile route cannot reach #139, and Proposition LC
  says why in terms of objects rather than counts: a `CU`-failure *is* a
  prefix-vs-interior periodic pair, whose centre is a vertex of one tiling of
  infinite level and interior to every level tile of the other — hence
  **never** a common vertex, by construction. So these pairs are a forced,
  abundant family (10,584 on the corpus, on 2,760 specimens) that costs
  nothing: G1 holds on the whole standing corpus anyway. The genuine
  obstruction to #139 is the **interior-vs-interior** pair of Theorem B, where
  the centre is a vertex of neither tiling and a shared vertex elsewhere is
  open — `psc.periodic_pair` and PPVC. Spend #139 effort there. The leftmost
  chain's remaining use is Corollary LC5. ·
  `p1b-leftmost-chain-periodic-pair-2026-10-05.md` §8b

- 2026-10-03 · Barge's (W) / beta-numeration monotonicity as a route to PPVC:
  it is a consequence of pure discrete spectrum, not independent of it. ·
  `p1b-vertex-coincidence-box-2026-10-02.md` §5.7 route check
- 2026-10-04 · Adelic coverage for T2 on the catch-up-free class: needs the
  multiplicity-one window property, which pure discrete spectrum gives; the
  class's arithmetic does not lower the bar. · same, §5.6e
- 2026-10-04 · Vertex-sheet alignment as a PDS-free lever: under SC_all a
  common vertex of two `Phi^r`-fixed tilings forces a common tile (Lemma VT),
  so it is tile coincidence. · same, §5.6f
- 2026-10-04 · Recoding a catch-up-free `|det M| = 2` substitution to a
  unimodular one on three letters: impossible, `|det M| = |N(beta)|` is an
  invariant of the Perron number. · same, §5.6e
- 2026-10-04 · Barge-class conjugacy for catch-up-free substitutions with one
  E letter and a length-1 image: powers provably never work (Lemma B); no
  rotation witness found (0 of 264 at total length ≤ 8). · same, §5.6g

- 2026-10-07 · A symbolic (Sellami-style) balanced-pair run over Theorem E's
  parameters, as a route to termination on the catch-up-free `|det M| = 2`
  class: the states are not parametric words. Maximal state length grows
  exponentially along lines (class A `(n, n − 1, n)`: 480, 2,124, 27,768
  letters at `n = 4, 5, 6`; class D `(1, 0, 0)`: 7,987). Work on the overlap
  graph, whose vertices are bounded. · `p1b-catch-up-free-ppvc-2026-10-07.md`
  §3; scratch `explore.py`

- 2026-10-07 · A one-step contracting trapping region as the finite
  candidate set for PPVC on a line of class B: finite but not constant (413 to
  593 lattice points for `q = 2..25` on `p = 2q + 2`, `r = q + 1`), while the
  true recurrent set is a constant 120 vertices. Use the swap-seed closure
  instead: pure discrete spectrum needs one seed, G1 needs the three, and
  neither needs a box. · `p1b-symbolic-line-2026-10-07.md` §2;
  `archive/2026-10-07/symbolic-line-probes/trap_float_probe.out`

- 2026-10-11 · Durand return-word derivation as a route into Barge's class
  for Theorem K's family: of the 130 primitive Pisot members with
  `|det M| = 2` and `|w_1|, |w_2| <= 4`, no derived substitution at any
  letter, nor its square, is in Barge's class or its mirror. Extends the
  2026-10-07 no-witness entry beyond powers and rotations. Archived probe with
  a float Pisot screen, not a registered claim; the splitting move
  `tau rho -> rho tau` is untested. ·
  `sadic-transfer-literature-gate-2026-10-11.md` §4;
  `archive/2026-10-11/return-word-barge-probe/`

- 2026-10-11 · Porting the S-adic Lemma S (swap walk bounded by the balance
  constant) to shrink PSC certificates: nothing consumes `D_sigma`. The box
  radii come from contraction on formal overlaps, and the seed graph is an
  exact closure. Zero gain by construction. Do not re-attempt. ·
  `sadic-transfer-literature-gate-2026-10-11.md` §6

- 2026-11-22 · GRH / effective Chebotarev as a lever on PSC: no open
  obligation consumes a bound on the least prime of prescribed splitting
  type. Chebotarev gives existence unconditionally; the solenoid's profinite
  fibre and `K_sigma` live at `p | det M` only; reduction modulo an auxiliary
  prime is a one-sided sieve. Stop; reopening criterion recorded. Correction
  of the session's informal framing: finite places do enter for nonunits,
  but only at the structural primes. ·
  `grh-chebotarev-auxiliary-prime-stop-go-2026-11-22.md` §§3, 6

## 3. Settled by the literature (do not target with new machinery)

- 2026-10-04 · Specimens with a power or common-prefix/suffix conjugate in
  Barge's 2016 class or its mirror have pure discrete spectrum, hence PPVC
  and G1: 1,248 of the 4,554 corpus specimens, 6,336 of the 24,486 of total
  length ≤ 8; in the catch-up-free class 78 of 210 and 174 of 654. List them
  with `pixi run barge-class-census [total]`. Rests on the imported Barge
  (2016) and, for PPVC, on Theorem S (unreviewed). ·
  `p1b-vertex-coincidence-box-2026-10-02.md` §5.6g

- 2026-10-04 · PDS ⇒ all-pairs prefix strong coincidence for irreducible
  Pisot substitutions: Akiyama–Lee 2014, Corollary 4.5; in the non-unit case
  the height-group step is Theorem R (repository, unreviewed), since Sing's
  2006 thesis is not retrievable (Bielefeld repository refuses access). Do
  not re-search; consequence FP ⟺ PDS. ·
  `pds-strong-coincidence-literature-gate-2026-10-04.md`

- 2026-10-07 · Theorem K's family has no power or rotation in Barge's PDS
  class or its mirror: the initial (and final) letters of `sigma^n` on
  `o, y, z` alternate `(y, o, o)` / `(o, y, y)`, never injective, never
  constant, no common first letter. Do not test Theorem K's members against
  `barge_witness` again. · `p1a-tail-literature-gate-2026-10-07.md` §3

- 2026-10-11 · Flow-to-symbolic: Sirvent–Solomyak 2002 Corollary 5.2 needs
  exactly PIP ("Pisot type") and no unimodularity, so every flow-PDS result
  here (Theorem Ω's 145,806 specimens, the 1,248 Barge-class specimens) is a
  symbolic `Z`-action result too. Primary text verified in the S-adic
  programme's gate §9. Do not re-gate Clark–Sadun or Barge–Kwapisz for this. ·
  `sadic-transfer-literature-gate-2026-10-11.md`

- 2026-10-11 · Brun composites (unordered, admissible, every dimension) with
  irreducible Pisot characteristic polynomial have symbolic PDS: S-adic
  Corollary B″, mirror Barge class. Do not run balanced pairs on them. ·
  `sadic-transfer-literature-gate-2026-10-11.md`

- 2026-10-07 · **Bounded `Z_2` closes the tails for every `Delta`.** With
  `Z_2 <= cap` the members' run patterns are finitely many and fully
  revealed (`w_1` or `u` beginning with `z`, at most `Z_2 + s` z-runs;
  `w_2` at most `cap`), symbolic in `Delta` and the run lengths; split by
  the value of `Z_2` (pieces above `cap` left out) each closes:
  `s = +1, Z_2 <= 1`: 24 patterns, 51 regions, 3 s; `Z_2 <= 2`: 60
  patterns, 748 regions, 45 s; `s = −1, Z_2 <= 2`: 20 patterns, 92 regions,
  2.5 s. Days of the open-tail run tree had not closed what this
  decomposition closes in seconds: decompose by the Pisot factor first.
  · `kernel/odd_letter_family_certificate.mojo` (`zcap_cover`, driver
  `2 zcap s cap budget`)

- 2026-10-07 · The Z_2-cap route, measured beyond cap 3. s = −1, Z_2 <= 4
  does not close: of its patterns, `zy | yzyzyz`, `zy | yzyzyzy`,
  `zy | yzyzyzyz` keep 9, 36 and 10 open regions after the finishers
  (Fourier-Motzkin bounds, implied equalities, point-by-point decision up
  to 2,000 points): the leftovers are finite boxes of up to ~18,000 points
  (`n2` in `[20, 42]`, `n4, n6 <= 27`), slices with large constants
  inherited from earlier carvings, where certificates found elsewhere do
  not extend. Cost per cap: 3 s, 45 s, 82 s for the closed caps, hours at
  cap 4. Witness shapes at `s = −1, Delta = −2`, `|w_1| <= 6` (scratch
  census of distinct members): `Z_2 = 2`: 24 members, 20 shapes; `Z_2 = 3`:
  186, 42; `Z_2 = 4`: 470, 86. The leading shapes at `Z_2 = 3` and `4` are
  the same level-3 paths (`w_1` read from its start, `w_2` from its end),
  so the bulk is uniform in `Z_2`, but the number of shapes grows with it:
  no finite named-path lemma covers all `Z_2` from this census. ·
  `kernel/odd_letter_family_certificate.mojo` (`zcap_cover`); scratch
  `zshape.py`

- 2026-10-07 · Unbounded `Z_2`: Lemma P1 is needed only **linearly**. At
  the McCormick corner `(floor, b_lo)` (`a = Z_2`, `b = |Delta| − 1`) it
  implies one affine form, `2 Y_2 >= Z_2 + 2 Delta − 8` (`s = +1`,
  `Delta >= 2`, `Z_2 >= 3`) and `2 Y_1 >= Z_2 + 3|Delta| − 4` (`s = −1`,
  `|Delta| >= 2`, `Z_2 >= 4`) (`z_floor_forms`). On that polyhedral region
  every non-crossing pair tested is coincident, PIP or not: exhaustive
  `|w_1| <= 9` (`s = +1`: 453 pairs; `s = −1`, `|w_2| <= 13`: in progress)
  holds only PIP pairs (non-PIP region points need longer words), so a
  seeded sample of the **non-PIP** part (seed 1, 150 draws each sign,
  `Z_2 <= 8`, `|Delta| <= 6`; seed 2, `s = +1`, 400 draws, `Z_2 <= 14`,
  `Delta <= 10`) found every pair coincident by level 4 (draw budget 200
  per wanted pair, not exhausted). Outside it, non-PIP pairs do fail (e.g.
  `w_1 = z^k y^3`, `w_2 = z^(k−1)`, `k >= 6`: no tile by level 7), so the
  quadratic is replaced, not dropped. Consequence: the open-tail cover needs
  no McCormick staircase; `2 zfloor s delta floor budget` runs it.
  · `kernel/odd_letter_family_certificate.mojo` (`z_floor_forms`,
  `cover_pattern_guided(z_floor=)`); scratch `lin.py`, `linsamp.py`
  Correction (2026-10-07): the `s = −1` exhaustive run "in progress" never
  started (launched from the wrong directory); the `s = −1` exhaustive figure
  is `|w_1| <= 7`, `|w_2| <= 11`: 1,395 region pairs, all PIP, all coincident
  by level 5. The seed-2 `s = −1` sample (400 wanted, `Z_2 <= 14`,
  `|Delta| <= 10`) was killed out of memory (10.5 GB: `first_tile` expands
  whole level-6 words), so it reports nothing; `s = −1` rests on seed 1 only.

- 2026-10-07 · Unbounded `Z_2`, the z_floor cover run: **what blocks is a
  product inside the certificates, not Lemma P1's staircase.** (1) The
  open-tail trees `2 zfloor 1 2 3 5000 8` and `2 zfloor -1 -2 4 5000 8`
  refine their roots and first children (open regions 12, 59 and 58, 184;
  10–30 min per pattern) and were stopped after ~1 h without a verdict. The
  root's open regions are opaque-tail regions with no certificate, so z_floor
  leaves §3i's doubly open chain where it was. Re-running the cells
  `(+1, 2)` and `(−1, −2)` after the cover-leak fixes
  (`2 cell ±1 ±2 30000 8 plain`) walks the same chain: no verdict after 70
  min. (2) Fully revealed patterns with every run length symbolic, so `Z_2`
  and `Delta` unbounded, under z_floor (scratch `zruns`, budget 5,000):
  `s = +1`, `Z_2 >= 3`, `Delta >= 2`: all 17 patterns with `u` of at most 2
  runs and `w_2` of at most 4 runs close (at most 28 regions, 7 s each)
  except `zy +y^(2+e) | zyzy`, with no verdict after 40 min. `s = −1`,
  `Z_2 >= 4`, `Delta <= −2`: 11 close; `zy | yz` and `zy | yzy` end with 1
  and 2 open regions, and `zy | yzyz` gave no verdict after 25 min.
  (3) The open region of `zy | yz` is `w_1 = z^a y^b`,
  `w_2 = y^(b+2+e) z^(a+1)`, `Delta = −2 − e`. Its witnesses
  `(y, z, −e_o) → (y, z, a e_z − (a+2) e_y) → (y, y, −4 e_o) → (y, y, 0)`
  have `M d = (−4, 2a − 2b + ae, −a)`: the `a b` terms cancel. So the
  level-3 positions `k` (in `y^b`) and `m` (in `y^(b+2+e)`) need
  `k − m = 2b − 2a − ae`. That product is Lemma P1's own:
  `f(−1) = ae + a − 2b + 2`, and `k − m = 2 − a − f`. The certificate is
  affine in `(a, b, e, q = ae)` but not in `(a, b, e)`, so lifting by run
  offsets only carves slices (polynomial line mode's "degree-2 part does
  not vanish"). This one family, with the level-4 offset `t` in `0..2`,
  verifies on 1,134 of the 4,913 members with `a <= 11`, `b < 80`, `e <= 8`
  (brute recomputation, scratch `qcert.py`). In line mode,
  `M (c_0 + lambda (e_z − e_y)) = M c_0 + lambda (0, −Delta, −s)` with
  `lambda` affine and `Delta = D ± e`, so every product a line certificate
  needs has the form `n_j e` (`e` included). **Next:** lift the cover by
  the coordinates `q_j = n_j e`. Lemma P1 then becomes exactly affine, so
  no McCormick wedge is left; certificates become affine; regions are
  polyhedra in `(n, q)` whose real points satisfy `q = n e`, under the
  envelope `q_j >= lo_j e + lo_e n_j − lo_j lo_e`. Do not spend more budget
  on z_floor trees or on fixed-`Delta` cells with opaque tails. ·
  `experiments/z2-route/` (`zruns.mojo`, `onepat.mojo`); scratch `qcert.py`;
  `kernel/odd_letter_family_certificate.mojo` (`cover_pattern_guided(z_floor=)`)

- 2026-10-07 · **The q-lift closes the `s = −1` tail leaf `zy | yz`**
  (`Delta = −2 − e <= −2`, `Z_2 >= 4`): `2 qlift -1 -2 4 5000 zy 0 yz 0`
  ends with 104 regions, 35 certified (20 by polynomial paths lifted over
  `(n, q)`), 6 cut, 34 without a real member, **0 open**, in ~50 s; the
  plain z_floor cover of the same leaf leaves 1 open region of 16. Three
  things were needed besides the lift itself, each a finding: (1) the
  point search must reach the path at all: with offset bound 3 it cannot
  pass `(y, y, −4 e_o)`, and with the line offset bounded it cannot pass
  `(0, −(a+2), a)` once `a > 3`, so the q-lift searches with bound 4 off
  the line and the line position free (`search_witness_line(line_cap=)`);
  (2) the lift must not solve a line coordinate to the point's constant
  (that pins `lambda = a` and carves the slice `a = const`, an endless
  staircase), and among lifts it prefers one whose end offset is zero over
  `(n, q)` (`lift_path_poly(lift=)`); (3) regions without a real point are
  settled exactly when `e` is bounded, by `search_point` on the forms with
  `e` fixed (`_point_search`). Beyond `zy | yz` no verdict after ~15 min
  (budget 5,000, runs stopped): `zy | yzy` walks a staircase in `a` (each
  lifted path carries a bound `a <= const`; 1,293 regions, 11 open so
  far), `zy | yzyz` reports regions open, mostly with no real point found
  (159 of 812 regions so far), and `s = +1` `zy +y^(2+e) | zyzy` (Delta >= 2,
  Z_2 >= 3) walks a staircase in one run length (187 regions, none open). ·
  `kernel/odd_letter_family_certificate.mojo` (`cover_pattern_guided(q_lift=)`,
  main mode `qlift`); `kernel/psc/product_lift.mojo`; `kernel/psc/poly_line.mojo`;
  `test_the_q_lift_closes_the_zy_yz_tail_leaf`

- 2026-10-07 · The q-lift measured, budget 5,000 per pattern, `timeout
  1800` per run (four runs side by side on 4 cores): **only `zy | yz`
  closes; nothing else reached a verdict.** `s = −1` (`Delta <= −2`,
  `Z_2 >= 4`): `zy | yz` closed (104 regions, 0 open, 49 s); `zy | yzy`
  timed out after 1,657 regions (354 line and 232 polynomial paths, 11 open
  with no real point), climbing a staircase that had reached `a = 191`;
  `zy | yzyz` timed out after 938 regions (103 polynomial paths, 1
  polynomial crossing, 161 open with no real point, 26 open with no
  certificate). `s = +1` (`Delta >= 2`, `Z_2 >= 3`): `zy +y^(2+e) | zyzy`
  timed out after 212 regions (206 paths, none open), a staircase of one
  region per value of one run length, which had reached 235. Sweeps
  (`zruns … 4 4 5000 1`, 36 patterns each, timed out): `s = −1` closed the
  first 12 patterns (11 one region or none, `zy | yz` in 48 s) and then
  spent the rest of the time on `zy | yzy`; `s = +1` closed the first 13
  and then spent the rest of the time on `zy +y^(2+e) | yzyz`. **The q-lift
  is not a uniform improvement.** The plain z_floor cover closed
  `zy +y^(2+e) | yzyz` in 3 regions, but under the q-lift it climbs a
  staircase (a 4-minute verbose run: 138 regions, 92 polynomial paths, 42
  open with no real point). The other 23 patterns of each sweep were never
  reached. · `experiments/z2-route/zruns.mojo` (optional `qlift` argument);
  `kernel/odd_letter_family_certificate.mojo` (main mode `qlift`)

- 2026-10-07 · The q-lift's staircases are gone and its no-point regions are
  refuted exactly; **`zy | yzy` now ends with 1 open region, and the q-lift
  closes 2 more `s = +1` patterns in the sweep.** Four additions, all under
  `q_lift` only (flag-off output byte-identical): (1) extent-aware lift
  selection: `lift_path_poly` ranks children by whether the state is affine
  over `(n, q)` and returns the complete lift with the largest `lift_key`
  (number of real probe points of the region, `probe_points`, where the
  carving forms and the zero end offset hold, then lowest offset cost);
  `_poly_carve` lets the tree lift compete with `solve_lift` by that key, and
  `_implied_equality` is substituted eagerly. The staircases came from lifts
  that copy a coordinate of the base point into an offset (pinning `a` in
  `zy | yzy`, one run length in `zy +y^(2+e) | zyzy`). (2) RLT cuts
  (`product_lift.rlt_forms`): `(e − lo_e) g >= 0` and `(hi_e − e) g >= 0`
  for every assumption `g` over `n` alone, expanded with `n_k e = q_k`.
  (3) An exact phase-1 LP (`psc/farkas_lp.mojo`, Bland's rule over
  `finite_exact.Q`) whose answer counts only through a Farkas vector checked
  exactly (`y >= 0`, `yᵀA <= 0`, `yᵀc < 0`), used where a region gets no
  base point; kernel Fourier–Motzkin keeps redundant rows and hits its
  4,000-row cap even on 3 live variables. (4) `_value_split`: a variable
  whose range is bounded by checked certificates is split into its values,
  an exact partition. Measured (budget 5,000): `sweep.sh`, r1 = r2 = 4, 300
  s per pattern, the two signs in parallel: `s = +1` (`Delta >= 2`,
  `Z_2 >= 3`) 30 closed by plain, 2 by the q-lift, 0 open, 4 timeouts
  (was 30 / 0 / 0 / 6); `zyz +y^(2+e) | yzyz` (q-lift 121 regions, 27 s)
  and `zyzy +y^(2+e) | yzy` (193 regions, 66 s) went from timeout to closed.
  `s = −1` (`Delta <= −2`, `Z_2 >= 4`) 25 plain, 1 q-lift, 1 open, 9
  timeouts (was 25 / 1 / 0 / 10): `zy | yz` closes in 42 regions, 10 s (was
  104, 49 s), and `zy | yzy` went from timeout to open. The other 69
  patterns kept their verdicts; every remaining timeout outside `zyz | yz`
  is killed inside the plain cover, so the q-lift never runs on it (this
  includes `zy +y^(2+e) | zyzy`, which the q-lift alone closes in 17
  regions, 3 s). Single runs (`2 qlift -1 -2 4 5000 zy 0 … 0`, `timeout
  1200`): `zy | yzy` 120 regions (49 certified, 46 line, 44 polynomial, 1
  crossing, 2 cut, 58 not member), **1 open**, 89 s, terminating; `zy |
  yzyz` timed out at 1,200 s at region #1293 with 14 open without a real
  point, 3 open without a certificate and 10 value splits traced. **Open:**
  `zy | yzy`'s region is LP-feasible over `(n, q)` with no bounded variable;
  at each fixed `e` it has `n_0 = 3`, `n_1` in `[2e + 11, 2e + 13]`, `n_4` in
  `[e − 1, e]` and no integer point for `e <= 60`, so it needs `e`-parametric
  integer reasoning (a split on an affine form such as `n_1 − 2e`, or
  `e`-parametric Fourier–Motzkin). `zy | yzyz`'s no-certificate regions hold
  real points; their liftable paths sit at depth 4–5, which the shared
  5,000-node point-path enumeration in `_poly_carve` never reaches (0 paths
  at 5,000 nodes, 401 at 2,000,000), so they need a larger or lazy
  enumeration (and `Q_OFFSET_BOUND` there). **Measured, not shipped:**
  splitting off the face `e = 0` first (`zy | yzy` 56 regions, 1 open, 28
  s, but `zy +y^(2+e) | yzyz` 2 → 117 regions and `zy | yz` 42 → 69);
  peeling `e = lo | e >= lo + 1` up to `lo = 8` (no extra closures, more
  regions); a value split from Fourier–Motzkin bounds (never fired: FM hits
  its caps); RLT without the LP (`zy | yzy` 216 regions, 4 open). Not
  proved: termination of the lift selection; it is measured. ·
  `kernel/psc/poly_line.mojo` (`lift_path_poly`, `lift_key`,
  `probe_points`); `kernel/psc/product_lift.mojo` (`rlt_forms`);
  `kernel/psc/farkas_lp.mojo`; `kernel/odd_letter_family_certificate.mojo`
  (`_poly_carve`, `_value_split`); `experiments/z2-route/sweep.sh`

- 2026-10-08 · **The q-lift closes `s = −1` `zy | yzy`** (`Delta <= −2`,
  `Z_2 >= 4`): `2 qlift -1 -2 4 5000 zy 0 yzy 0` ends with 121 regions (49
  certified, 44 polynomial, 2 cut, 59 not member), **0 open**, 91 s. The last
  region needed a value split whose probes carry their envelope
  (`_affine_value_split`): a probe `L >= h + 1` or `L <= h − 1` is refuted
  on the region plus the probe plus `_with_envelope` of that, by bound
  propagation or a checked Farkas certificate, for `L = n_k − c e`,
  `c` in `0..3`; the pieces `n_k := v + c e` (`q_k := v e + c q_e`, with
  `v + c e >= 0` kept) partition the real points. The previous round's
  diagnosis was off: on that region's polyhedron over `(n, q)` no form
  `n_k − c e` (`k` in `{0, 1, 4}`, `c` in `−1..3`) is bounded both ways,
  `n_1 − 2e` included, since `q` is free of `n e` there. What bounds it is
  the envelope of the probe (`n_0 >= 4` raises the McCormick floor of
  `q_0`): `n_0 >= 4` and `n_0 <= 2` are each refuted with their envelopes,
  so the split is the single value `n_0 = 3` (slope 0), and that piece is
  refuted outright. `zy | yz` (42 regions, 0 open, 12 s), `zy +y^(2+e) | zyzy` (17,
  0 open, 3 s) and the flag-off `zcap` runs (byte-identical) are unchanged.
  `zy | yzyz` still times out (`timeout 900`: region #1037, none open yet,
  3 value splits; the old cover reaches #1075 in the same time with none
  open either, so its open regions lie past where 900 s gets). The sloped
  forms (`c > 0`) are exercised by the seeded test only; no cover run has
  needed one yet. · `kernel/odd_letter_family_certificate.mojo`
  (`_affine_value_split`, `_affine_top`, `_refuted_with`, `_value_pieces`);
  `test_the_affine_value_split_partitions_the_real_points`,
  `test_the_affine_value_split_refutes_the_zy_yzy_region`,
  `test_the_q_lift_closes_zy_yzy`
- 2026-10-08 · **A deep lazy lift gives `zy | yzyz`'s no-certificate regions a
  certificate; the leaf still times out.** Under `q_lift` only (flag-off
  `zcap` output byte-identical): `_poly_carve` enumerates point paths with
  `Q_OFFSET_BOUND` (4) through a resumable `PointPaths` and lifts each as
  it comes (`_lazy_lift`): the first `solve_lift` that solves wins, else
  the best `lift_key`, stopping at the first whole-region lift
  (`whole_region_lift`: end offset lifts to zero, carving forms hold at
  every probe point). The ordinary pass keeps 5,000 nodes and 40 paths; a
  region past the peel limit with no certificate gets one deep pass,
  2,000,000 nodes and no path cap, before it is reported open. Running the
  deep pass on every failed lift is ruinous: one `zy | yz` region spent
  175 s (1,320 paths, 155 s in `lift_path_poly`, ~117 ms a path) without a
  whole-region lift. At the four no-certificate regions of the
  `zy | yzyz` run (#1150, #1165, #1198, #1338) the deep pass certifies in
  7–8 s each, two carving nothing. Measured (`timeout` as given, 3–4 runs
  side by side; the lazy-lift branch alone, before the value split was
  merged): `zy | yz` 42 regions, 0 open, 11 s (unchanged); `zy | yzy`
  120 regions, 1 open (no point), 91 s (unchanged); `zy | yzyz` timed out
  at 1,800 s at region #1493 with 15 regions certified by the deep pass,
  none failing, 0 open without a certificate, 18 open without a real
  point, 33 value splits (at 5c43b85, 1,300 s: #1352, 4 / 15 / 16); `s =
  −1` `zyz | yz` timed out at 900 s at #581, 2 deep certifications, 0 / 13
  / 15 (at 5c43b85: #1053, 4 / 38 / 20; the runs diverge at #90, the
  first deep certification). Two of the deep lifts (#1463, #1472) carve
  slices `n_1 >= 67`, `n_1 >= 60`. Not tried: restricting deep line
  positions to anchors (the deep pass already finds its lift in seconds).
  What blocks `zy | yzyz` now is regions with no real point found. ·
  `kernel/odd_letter_family_certificate.mojo` (`_lazy_lift`,
  `_certify_at(deep=)`); `kernel/psc/poly_line.mojo` (`PointPaths`,
  `whole_region_lift`); `test_the_deep_lazy_lift_certifies_a_zy_yzyz_region`
- 2026-10-08 · Round 3 of the q-lift, measured in the sweep: **3 more
  patterns close, none opens; 3 `s = +1` and 8 `s = −1` patterns still time
  out.** Round 3 added the envelope-carrying value split
  (`_affine_value_split`) and the deep lazy lift (`_lazy_lift`), merged
  together (entries above), and `sweep.sh` now gives the two stages
  separate timeouts (`sweep.sh BIN s delta floor r1 r2 budget plain_secs
  qlift_secs`, through `zruns ... at i plain|qlift`), so a pattern whose
  plain cover times out still gets the q-lift; before, every timeout killed
  inside the plain cover never reached it. Measured (budget 5,000, r1 = r2 =
  4, 300 s plain then 600 s q-lift, the two signs in parallel, the full test
  suite running beside them for the first ~hour): `s = +1` (`Delta >= 2`,
  `Z_2 >= 3`) 30 closed by plain, 3 by the q-lift, 0 open, 3 timeouts (was
  30 / 2 / 0 / 4); `s = −1` (`Delta <= −2`, `Z_2 >= 4`) 25 / 3 / 0 / 8 (was
  25 / 1 / 1 / 9). The verdict changes, all to closed by the q-lift:
  `zy +y^(2+e) | zyzy` (timeout → q-lift 17 regions, 3 s, after the plain
  cover's 300 s), `s = −1` `zy | yzy` (open → 121 regions, 93 s; the value
  split) and `s = −1` `zyzy | zyz` (timeout → 7 regions, 2 s, after the
  plain cover's 300 s). The first and third come from the separate
  timeouts alone; the other 69 patterns keep their verdicts, and the
  region counts of every pattern closed in both sweeps are unchanged.
  **Open:** the 11 timeouts, every one killed in the q-lift as well: `s =
  +1` `zyzy +y^(2+e) | yzyz`, `| zyz`, `| zyzy` (plain and q-lift both
  killed); `s = −1` `zy | yzyz`, `zyz | yzy`, `zyz | yzyz`, `zyzy | yz`,
  `zyzy | yzy`, `zyzy | yzyz`, `zyzy | zyzy` (both killed) and `zyz | yz`
  (plain 45 regions, 1 open, 13 s; q-lift killed at 600 s). `zy | yzyz`
  alone (`timeout 1800`) reaches region #1215 with 1 region open without a
  real point; `zyz | yz` (`timeout 900`) reaches #563 with none open; what
  blocks both is time, then regions with no real point found. **Measured,
  not shipped:** the lazy lift without the value split reaches further in
  the same time (`zy | yzyz` #1493 against #1215 in 1,800 s) but leaves 18
  regions open without a real point (8 by #1215) and `zyz | yz` 13 by #581;
  the deep pass on every failed lift (one `zy | yz` region 175 s). The
  sloped forms (`c > 0`) of the value split still fire in no cover run. ·
  `experiments/z2-route/sweep.sh`, `zruns.mojo` (`at i plain|qlift`);
  scratch `/tmp/claude-0/r5/sw/sweep-{plus,minus}.txt` (against
  `/tmp/claude-0/r2/final/sweep-{plus,minus}.txt`)

## 4. Withdrawn or unreproducible figures

- 2026-10-04 · "1,764 formal producer-free cycles; maximum death radius 7;
  collar tested to 40" (`completion-ledger-2026-09-11.md` §V): no instrument
  exists in the repository or the archive. Superseded by the exact
  formal-overlap carrier census. · `formal-overlap-carriers-2026-10-04.md` §1

- 2026-12-02 · #675 rectangle padding figure 16502 withdrawn as executable
  evidence: original domain/count convention missing; replacement counts
  assignments on a declared domain, not distinct rectangles. ·
  `../archive/2026-12-02/even-incidence-rectangle/README.md` (Evidence).

## 5. Finite observations worth not recomputing

- 2026-10-04 · Formal carriers: 13,260 on the corpus (6,078 realized, 7,182
  unrealized), none closed, no nonproductive potential overlap; identical
  under three different seeding regions. Realization separates the escape
  mechanism (aligned and fast vs strict and slow), not productivity. ·
  `formal-overlap-carriers-2026-10-04.md`; receipts in
  `evidence/formal-overlap-carriers-2026-10-04/`
- 2026-10-04 · The §5.6b trichotomy holds on all 24,486 specimens of total
  length ≤ 8: no exception; every total Q1 failure is catch-up-free; P′ exact.
  · `p1b-vertex-coincidence-box-2026-10-02.md` §5.6c
- 2026-10-04 · The catch-up-free class is not confined to `|det M| = 2`: 84 of
  654 at total length ≤ 8 have another determinant (all 210 corpus members
  have `|det M| = 2`). · same, §5.6e
- 2026-10-04 · Lemma E (§5.6e) and Proposition C (§5.6b, from `main`) are the
  same statement; Proposition P″ (§5.6b) shows the M-adic centres of a
  periodic pair coincide, so the M-adic coordinate alone excludes nothing.
  Do not re-derive either. · `p1b-vertex-coincidence-box-2026-10-02.md`
- 2026-10-04 · `L` (per-carrier least offset-zero depth, max 12) and `K_V`
  (per-vertex greatest first left-aligned depth, max 17) are different
  statistics; do not compare them as equals. ·
  `formal-productivity-reduction-2026-10-04.md` §6

- 2026-10-04 · SC_all holds on 408,798 specimens of total length ≤ 10 and on
  the 135,990 with images ≤ 4 (exact, 11 and 3 minutes); deepest residual pair
  level 15 on `0 -> 1, 1 -> 2, 2 -> 10` on every domain. With the recorded
  PPVC runs this gives PDS on 145,806 specimens; the catch-up-free specimens
  without a Barge witness are settled one by one, only a uniform argument is
  open. Lemma A: on the catch-up-free `|det M| = 2` class an unmerged aligned
  pair has no interior offset-zero child. · `strong-coincidence-census-2026-10-04.md`

- 2026-10-04 · The two cube-image certificates behind Propositions 5.46/5.47
  were executed in Mojo, not just cited: all 15 seed-patch-overlap tests pass
  and the receipts reproduce 1,142 vertices, first-coincidence depth `D = 19`
  and first left-aligned depth `K' = 17`. The stated state bounds
  `2 beta^19 ell_max = 45,136,797,534` and `2 beta^17 ell_max = 4,198,004,819`
  recompute exactly in 60-digit decimal, and both integer floors are right.
  Do not re-verify. · `kernel/tests/test_overlap_seed_patch.mojo`;
  `audit-2026-10-04.md` §B.3

- 2026-10-06 · All four retained real-secondary packet SCCs and both controls
  have acyclic nonzero-physical-cut induced graphs; coherent defined hub phase
  also survives on the non-Pisot strict support. Neither finite property
  distinguishes PIP or gives balanced alignment. ·
  `c4-ordered-hub-offset-negative-2026-10-06.md` §§2,5

- 2026-10-07 · Only 70 of the 383 PIP members of Theorem E's classes with
  `p, q, r <= 11` have the characteristic polynomial of a three-letter
  simple-Parry β-substitution, a necessary condition for conjugacy to one;
  the other 313 cannot inherit Barge (2018) that way, and the 70 are not
  shown conjugate. · `p1b-catch-up-free-ppvc-2026-10-07.md` §3; scratch check

- 2026-10-08 · Theorem Ω's box automaton is **not** a faster exact decider
  than `coincidence_level` on Theorem K's members: on the `s = −1` leaf
  `zy | yz`, 3.9 s against 0.05 s at (3, 3, 0), 105.6 s against 51.9 s at
  (9, 7, 0), and no verdict within 180 s at (7, 9, 1), which
  `coincidence_level` decides in 58 s; 27,000–65,000 box states already at
  `a, b <= 9`. Use it as a cross-check for its stronger FP verdict, not to
  speed up member decisions. · `audit-finite-regime-advice-2026-10-08.md`;
  `experiments/z2-route/boxtime.mojo`

- 2026-11-20 · The plus-Class-A family `x -> x y^(n+d) x, c -> c y^n x,
  y -> x y^(n+1) c` is PIP for no `d >= 2n+12`: `chi(-1) = -(2n+12-d)`, a root
  at `-1` when `d = 2n+12` and a real root below `-1` beyond. The exact screen
  finds every `1 <= d <= 2n+11` PIP for `n <= 9`. All 70 upper members
  `n <= 6, n+5 <= d <= 2n+11` have complete S18 graphs in which every state
  reaches typed zero: at most 2,922 states and depth 9, about 18 s native for
  all 70. Do not search the upper strip beyond `d = 2n+11`. ·
  `class-a-plus-upper-small-members-2026-11-20.md`

- 2026-11-21 · A target-free carrier containing the initial marker
  state can omit a reachable target. The Lean closure counterexample
  isolates the successor check, and the literal-address correspondence
  makes that check sufficient for a prescribed ray pair. ·
  `c4-marker-reachability-2026-11-20.md`, Lean correspondence

- 2026-12-02 · #675 rectangle calibration: independent replay verifies 4686
  ternary detector/Magnus cases, 5200 binary word/morphism cases, 13200
  depth refreshes, 50625 rectangles and 831 identity loops; explicit new
  padding domain gives 67311 identity assignments and 49794 nonidentity
  controls. Odd incidence, small modulus, zero-abelianization commutator
  and cut-sign controls replay. Mojo driver/test proposed, native receipt
  pending (compiler unavailable); detector/contraction and normal-form
  Lean instantiations and geometry-to-RectangleOrigin remain open. No
  Theorem R(4), H3/H4, C4 or PSC promotion. ·
  `../archive/2026-12-02/even-incidence-rectangle/README.md` and
  `replay.expected.txt` in that archive.

- 2026-12-03 · Literal signed-run binding after #683: positive-length runs by construction, reconstruction by prepend induction, reducedness implies adjacent distinct labels, unit evaluation respects append and powers. Independent bounded replay enumerates 9,331 signed ternary words through length five (4,687 reduced including empty, 4,644 refused), 135,727 contiguous partitions, 14,058 two-sided generator unit checks, 4,686 literal matrix bindings and nonzero corners. Twenty Lean endpoints proposed, not compiled locally; free-group quotient binding, leading coefficient and tensor/hull composition remain open. No claim promotion. · `archive/2026-12-02/padded-obstruction/LiteralRunBindingDraft.lean`, `check_literal_binding.py`, `literal-binding.expected.txt`.

## 6. Tooling pitfalls

- 2026-10-04 · `pkill -f PATTERN` inside a shell command whose own text
  contains PATTERN kills that command. Kill by PID from a separate command.
  (Hit again the same day: `pkill -f 'scratchpad/scc'` killed its own shell.)
- 2026-10-04 · `/usr/bin/time` is not installed in the cloud container; time
  runs with `date +%s` differences.
- 2026-10-04 · `cmd | tail -1 && next` tests `tail`'s status, not `cmd`'s:
  a failing governance audit then lets the commit through. Capture `$?`.
- 2026-10-04 · Editing a `require_contract` text makes the recorded receipts
  stale until `kernel/run_tests.sh` reruns; the coverage audit then fails
  locally (CI regenerates the receipts).
- 2026-10-04 · Prefer Mojo with `parallel_fold` to throwaway Python for any
  exact check; a Python-only computation is a defect under `AGENTS.md`.
- 2026-10-04 · Seeding the formal census from Proposition V's box takes 7
  minutes; the earlier `K_T` seeding took 107. Reuse the box graph.
- 2026-10-04 · Background jobs are capped at two hours; long oracle sweeps
  must be chunked or restricted to labelled samples.
- 2026-10-04 · The exact Python formal-overlap oracle is slow on specimens with
  two real contracting conjugates unless each `q(c)` is bounded tightly
  (binary search on exact signs): `1 5 20` takes 42 s, about 7 minutes before.
- 2026-10-04 · Estate layout on `main`: `mojo/` → `kernel/`, `scripts/` →
  `tools/` (Python censuses → `oracles/python/`), `src/psc_research` →
  `reference/psc_research`, `docs/evidence/` → `evidence/`, `tla/` →
  `proof/tla/`. A pixi env cannot be moved (absolute prefixes; `std` not
  found): keep `mojo/.pixi` and symlink `kernel/.pixi` to it, excluded in
  `.git/info/exclude`.
- 2026-10-04 · `p1b-vertex-coincidence-box-2026-10-02.md` §§5.6h–5.6i were
  §§5.6c–5.6d on `main`; the checksummed archive index still cites the old
  numbers. Do not edit the archive README (its `SHA256SUMS` covers it).

- 2026-10-04 · `tools/make_ledger.py` binds eleven generated claim surfaces to
  `WEEKLY = docs/completion-ledger-2026-09-14.md`, a frozen dated snapshot, so
  claims are validated against a superseded weekly ledger. Repointing `WEEKLY`
  to `completion-ledger-2026-10-02.md` is **not** a drop-in: the consistency
  check then fails on five anchors the newer snapshot does not carry
  (`ConcentrationAuxB`, `G1b2RenewalFiniteness` twice, `SpanRichProductivity`,
  and `OverlapProductivity` for want of a status label within 0 lines). Either
  give the new snapshot those anchors with status labels, or drop the WEEKLY
  bindings and rely on the live surfaces, which is arguably correct since a
  snapshot is not a proof source. Left at 09-14 deliberately rather than
  changing what eleven claims are checked against. · `tools/make_ledger.py`
  (`WEEKLY`); `audit-2026-10-04.md` §D.5
- 2026-10-05 · Vendored `madic_ball.mojo` (finite-math-kernels da41c27) now
  states that the generators of `M^k Z^n` are the *columns* of the row-major
  `M`; the row span is a different lattice. `psc/overlap_madic_filter.mojo`
  does not call `contains_exact` but solves `M^m x = d` with its own
  adjugate inverse of `qmat_pow(lift_square(incidence))`, where
  `incidence()[3*i + j]` counts letter `i` in `sigma(j)`; that is the column
  span, the one `d = M^m w` for Parikh vectors needs. Checked by reading the
  adjugate entry by entry; nothing changed. ·
  `kernel/finite_linear_algebra/madic_ball.mojo`;
  `kernel/psc/overlap_madic_filter.mojo` (`_inverse_lattice3`)
- 2026-10-05 · The vendoring checker moved to the vendored
  `tools/vendoring/check_vendored_sync.py`; the old `tools/check_vendored_sync.py`
  is gone. `CONTRIBUTING.md` (gate 7), `.github/` and `.forgejo/`
  `PULL_REQUEST_TEMPLATE.md` and `.claude/skills/steward/SKILL.md` still name the
  old path: they are rendered from `larsbx/agent-icm` and must be corrected
  there and re-rendered, not hand-edited here. Until then run the new path. ·
  `vendored.toml`; `tests/test_vendored_sync.py`
- 2026-10-05 · `mojo build kernel/pisot_polynomial_bench.mojo` needs `-I tests`
  as well as `-I .`: it imports `tests/polynomial_reference.mojo`. Without it
  the build fails to locate the module, before and after the re-vendor. ·
  `kernel/pisot_polynomial_bench.mojo` line 7
- 2026-10-06 · Python-oracle `_poly_gcd` can reuse exact immutable `Fraction`
  coefficients while retaining conversion for every other type, including
  subclasses: 4,800 gcd pairs and all 3,375 cubic screen results agree with
  `main@c2bd9a0`; median normalization time drops 0.477466 -> 0.031462 s,
  with a 6.4% full-screen gain on the shared-container run. Keep the exact-type
  guard and distinguish normalization-only from caller speedup. ·
  [poly-gcd-fraction-normalization-2026-10-06.md](poly-gcd-fraction-normalization-2026-10-06.md#benchmark-evidence)
  (source digests and replay in §Reproduce); `tests/test_pisot_screen.py`

- 2026-10-06 · `PacketGraph.expansions` has two entries per BPA state,
  indexed by `2*state_id + Int(sign == -1)`; indexing by state ID selects
  another state's factor row. The new ordered-hub golden regressions caught
  this during implementation before export. ·
  `kernel/psc/target_packets.mojo::_prepare`;
  `kernel/tests/test_packet_hub_analysis.mojo`

- 2026-10-06 · Claim coverage reads live passing receipts. Running governance
  or the full Python suite before `kernel/run_tests.sh` finishes can report
  uncovered claims from its incomplete receipt file. Complete the Mojo run
  first, then audit; the completed 60-file run and subsequent full checks pass.
  · `c4-ordered-hub-offset-negative-2026-10-06.md` §7

- 2026-10-06 · Cleanup decision: subtract unused Julia scaffolds, obsolete
  boundary-sync integration/task notes, the superseded architecture pointer,
  duplicate Python optimization advice and repeated workflow paths; the live
  automation protocol now follows the claim taxonomy and both proof routes. Ten
  remaining frozen-weekly status bindings now check the live proof ladder and
  roadmap, resolving the September 14 snapshot debt above; all 71 proof
  records and claim statuses stay unchanged. September 11/14 completion
  ledgers are preserved byte-for-byte at their new archive locators. ·
  `tools/make_ledger.py`;
  `archive/2026-10-06/status-snapshots/README.md`

- 2026-10-07 · `search_point` enumerates every value of a bounded domain, so
  on forms with large coefficients (the q-lift's tail-fixed forms) one node
  pushes thousands of boxes: 14 GB and an OOM kill. Pass `span_cap`.

- 2026-10-07 · `finite_linear_algebra.mat3.has_rational_root` evaluates `r^3`
  in unchecked `Int` for every divisor `r` of `det M`; safe at the audited
  column-sum bound 6 and at entries up to 64, not beyond. Any path that admits
  larger matrices must use `psc.pisot_screen.has_rational_root` (exact over
  `Q`, divisor pairs up to `sqrt |det|`), as `screened_perron_field3` now does.
  · `kernel/psc/perron_field3.mojo`

- 2026-10-07 · Run-position ranges in a symbolic overlap closure: the upper
  end is the largest `m` with `ell_A − t − m ell_y > 0`, which is (least `m`
  with `t + m ell_y − ell_A >= 0`) − 1, **non-strict**. Computing it with a
  strict inequality admits one invalid child exactly when `t + m ell_y = ell_A`
  identically, and on the class B line it produced 123 vertices (4 without a
  hit) instead of the exact 119. · `kernel/psc/symbolic_line.mojo` (`least_m`)

- 2026-11-20 · On a shallow clone (`git clone --depth 1`, the default of a
  fresh agent container) 30 provenance tests in `test_class_d_closure_rebind`,
  `test_class_d_integration_ci` and `test_source_pins` fail with a bare
  `CalledProcessError`, because they read pinned historical revisions. The
  failures are environmental; `git fetch --unshallow` makes all three files
  pass. Do not patch the `tools/check_class_d_*.py` checkers to report it:
  they are digest-pinned accepted sources, and editing them refuses the
  class-D acceptance packet (15 failures). `tests/conftest.py` names the
  shallow clone in the pytest header and summary instead; nothing is skipped.
  · `tests/conftest.py`

- 2026-11-20 · `git rebase` drops merge commits, including any work that only
  lives in one (an "evil merge"). `research/c4-periodic-ray-decision` (#576)
  carried the whole phase-aligned-ray change (`c4-phase-aligned-ray*.md`, the
  `c4_periodic_rays` kernel, test and oracle) inside its merge `e541fe8d`; a
  plain rebase silently lost it. Before rebasing a branch with merges, list the
  paths where each merge differs from its main-side parent and replay those as
  an ordinary commit; afterwards check that every file `main` never touched is
  byte-identical to the old head. · PR #576 rebase comment

- 2026-12-03 · Archived #681/#683 Lean replay first failed at a `/-!` module documentation command before imports (jobs 143941526497 and 143959449716); use ordinary comments before imports or move module docs after imports. Four header-only corrections proposed, without weakening audits; fresh Lean replay pending. #679's native research checks passed (run 47005255300). · `archive/2026-12-02/nonunit-galois-refresh/` and `archive/2026-12-02/padded-obstruction/`.

## 7. Review outcomes

- 2026-10-04 · Independent status audit (`audit-2026-10-04.md`) re-derived
  Propositions 5.46, 5.47 with Corollary 5, and Theorem B: all hold. Theorem
  B's realization does **not** breach the formal-recurrence firewall — it
  builds `Phi^r`-fixed tilings from *interior* occurrences, whose patches are
  allowed for `sigma`, and takes offset integrality from the cycle equation.
  The ledger's new set-of-sets `Requires` with existential discharge is sound
  and no route establishes anything from nothing. Two findings of that audit
  were self-corrected: the 2026-10-04 review *is* recorded (§7 here, not a
  standalone file), and `PDSImpliesRepoG1` *does* name its repository inputs
  in the record source, though they are not ledger nodes so the closure cannot
  track them. · `audit-2026-10-04.md` §§B, D.2, D.4
- 2026-10-04 · The four 2026-10-04 claims (`PDSImpliesRepoG1`,
  `PDSImpliesSeedwiseTermination`, `CoincidenceRankFibreTheorems`,
  `StrongCoincidenceFromPDS`) were on no prose status surface, so governance
  could not see drift on them; they now have rows in the claim/source map and,
  for the two repository claims, sections in the conjecture ledger and proof
  ladder. `PDS => G1` and the seedwise bridge were likewise absent from every
  headline surface and are now stated on README, the conjecture ledger, the
  proof ladder and the architecture note. · `tools/make_ledger.py` surfaces;
  `audit-2026-10-04.md` §D.3

  - *Correction 2026-10-05.* That list omitted
    `docs/research-roadmap-2026-09-21.md`, which the same audit counts as a
    headline status surface (§D.5) and which stayed synchronized only through
    2026-10-02. It now carries a 2026-10-05 synchronization block for both
    results, plus the planning consequence that by Corollary 5 the
    strict-zipper branch (#139) alone suffices for G1, so G1b-2 (P2) is the
    least load-bearing of the three routes. The dated
    `completion-ledger-2026-10-02.md` snapshot stays frozen by design. ·
    `audit-2026-10-04.md` §D.5 correction

- 2026-10-05 · **Theorem E proved**: on the catch-up-free `|det M| = 2` class,
  any two distinct letters fixed by the first-letter map are eventually
  coincident, so case (i) of #138's aligned template is eliminated on the whole
  class. Three things worth not rediscovering. (1) `p, q, r` sit only in the
  bottom row of `M`, so `det M`, `f(1)` and `f(-1)` are all **affine** in them,
  and `|det M| = 2` is a linear Diophantine condition that fixes one
  parameter. (2) The Pisot necessary conditions `f(1) < 0`, `f(-1) < 0`
  (Lemma P1) predict every line's PIP range *exactly* — e.g. B's line
  `(n, 0, 1)` has `f(-1) = n - 12`, which is why it stops at `n = 11` — so no
  witness lemma is needed on the lines, only on the 2-dimensional bulk. (3) The
  bulk falls to three explicit witness lemmas, each a one-step cancellation of
  a small Parikh discrepancy by offsets that differ by one inside the next
  blocks. The remainder is 27 explicit substitutions, all decided coincident
  at levels 3-7. · `p1a-a1-prime-2026-10-05.md` §3b;
  `kernel/tests/test_a1_normal_form.mojo`

- 2026-10-06 · Prefix transfer: `sigma^(n+1)(i)` begins with
  `sigma^n(h(i))`, so coincidence propagates *backwards* along the pair map
  `H({i,j}) = {h(i),h(j)}`, and all-pairs strong coincidence holds iff every
  `H`-cycle of distinct pairs contains a coincident pair. Do not re-derive the
  per-pair cases by search: on the catch-up-free `|det M| = 2`, `|O| = 2`
  class the `H`-cycles are a seven-row table, and only the swap family
  (`h` swaps the odd letters) is not closed by Theorem E, Lemma T,
  Barge–Diamond, or the two-lemma Proposition Y. Its sweep needs level-4
  witnesses on infinite lines (`(n+1,0,n)` in ending `(x,x,x,c)`), so Theorem
  E's level-2/3 lemma style will not suffice there. Reversal preserves `M` but
  not coincidence levels (swap ending `(x,c,x,x)` is class D reversed, with
  different levels). · `p1a-a1-prime-2026-10-05.md` §3c;
  `kernel/tests/test_a1_normal_form.mojo`

- 2026-10-06 · **Theorem H / Corollary H1 proved**: strong coincidence for
  every pair on the catch-up-free `|det M| = 2` two-odd-letter class. Worth
  not rediscovering: (1) *constant-offset* witness paths suffice — every
  `gamma_l` along the path is a parameter-free vector, so `M gamma` is affine
  and validity on a whole cone is affine identities plus coefficient-sign
  inequalities (`psc.cone_witness`); (2) with that, every bulk quadrant of the
  swap family is **one** cone, and the level-4 infinite lines are cones too —
  hand-found lemmas were the bottleneck, not the mathematics; (3) the search
  re-finds Theorem E's L_D with the lemma's own position `p + 3`, so the
  machinery should be tried first on any new linear-exponent family. It does
  not reach the `|O| = 1` sub-class as it stands: there the images `o w o`
  carry arbitrary two-letter words `w`, not one run. ·
  `p1a-a1-prime-2026-10-05.md` §3d;
  `kernel/tests/test_swap_family_certificate.mojo`;
  `p1a-swap-family-literature-gate-2026-10-06.md`

- 2026-10-06 · One odd letter needs no new machinery except in one row: the
  images are a non-`o` letter or `o w o`, so `h` is `o` on every long image and
  prefix transfer closes every pair unless `sigma(o)` is a single letter (or
  two images are short, which forces a letter 3-cycle and Barge–Diamond). None
  of the 18 one-odd-letter corpus specimens is in that row, so the open family
  of Theorem K has **no corpus member**; a census of it must be built from
  scratch, over patterns of runs in `w_1, w_2`. · `p1a-a1-prime-2026-10-05.md`
  §3e; `kernel/tests/test_swap_family_certificate.mojo`

- 2026-10-06 · Theorem K's family (`sigma(o) = y`, `o w_1 o`, `o w_2 o`):
  `det M = 2(Z_1 − Z_2)`, and every witness found starts
  `(o, y) -> (y, w_1[0], −e_o)`. When `w_1` begins with `z` the crossing of the
  Parikh walks of `w_1` and `w_2 + e_y` gives level 3 through the two final
  `o`s (Lemma Φ2), so only non-crossing pairs remain. **Do not retry the
  letter-by-letter pattern tree** on them: with opaque tails and relational
  splits its open leaves still grow (34, 237, 969, 4,083 at depths 6, 9, 11,
  13); the non-crossing witnesses depend on `delta = pi(w_1) − pi(w_2)`, so
  the next decomposition should split on `delta` and on the walk. ·
  `p1a-a1-prime-2026-10-05.md` §3f;
  `kernel/tests/test_odd_letter_family_certificate.mojo`

- 2026-10-06 · Delta split of Theorem K's family: `f(−1) = (1 + Z_2)(Y_2 − Y_1 − 1)`
  when `Z_1 = Z_2 + 1` and `f(1) = (Z_2 − 1)(Y_1 − Y_2 − 1)` when
  `Z_1 = Z_2 − 1` (exact), so the sign of `Y_1 − Y_2` is fixed by `s`. Most
  witnesses sit at **common points** of the walks of `w_1` and `w_2 + e_z`
  (`t = 1` always is one): a matched step needs a factor of Parikh `±delta`, an
  unmatched one a meeting of `w_2` with `w_1 + delta`. That closes
  `delta = e_z` (Theorem Φ) but leaves a growing residue elsewhere (87 at
  length 7, 265 at 8). The parametric cone search on residue run families
  works only with `Delta` fixed. Next: split on `Delta` together with
  relational run-length splits. · `p1a-a1-prime-2026-10-05.md` §3g;
  `kernel/tests/test_odd_letter_family_certificate.mojo`

- 2026-10-06 · Run-shape cover of Theorem K's residue: whole shape families
  close (Theorem Ψ; 29 cells at length 8) once three things are in place —
  exact `Delta` cells (with `Delta` free, `delta` is not constant), the
  quadratic Pisot forms `f(1) = Z_2(Delta − 1) − 2Y_2 − Delta − 3` /
  `f(−1) = Z_2(|Delta| − 1) − 2Y_1 − |Delta| + 3` as cuts (they kill the
  `Delta`-tails), and a **line mode** allowing offsets affine along
  `e_z − e_y` (some witnesses pass through `(b + 1)(e_z − e_y)`). Value
  splits alone just push an open region outward (`a >= 11`): when a cell
  will not close, look for a non-constant offset, not a deeper split.
  Many-run shapes still exceed a 600-region budget. Tooling: never
  `pkill -f` / `pgrep -f` a pattern that also appears in the running shell's
  own command line — it kills that shell (happened twice). ·
  `p1a-a1-prime-2026-10-05.md` §3h; `kernel/tests/test_odd_letter_family_certificate.mojo`

- 2026-10-06 · Induction on runs for Theorem K's residue: run patterns with
  an opaque tail close as whole infinite families (unboundedly many runs);
  over six `delta` cells 60 of 84 run-tree leaves close, and the cell
  `(s, Delta) = (+1, 1)` is settled up to `zyz* | zyz*`, `zyz* | yzy*`
  (Theorem Ξ). **Refining a doubly open pattern does not converge**: one
  revealed run moves the openness to the other word (open regions 104, 74,
  96, 44, 107 down the chain in cell `(+1, 1)`), so do not spend more budget
  or depth there. The residue is mostly **single excursions**: only common
  point `t = 1` (51 of 87 at length 7, 170 of 265 at 8). Next: a witness
  argument inside an excursion. Tooling: a scratch driver `kernel/_*.mojo`
  was once committed by mistake; check `git status` for it. ·
  `p1a-a1-prime-2026-10-05.md` §3i; `kernel/tests/test_odd_letter_family_certificate.mojo`

- 2026-10-06 · Excursion route for Theorem K's residue. **A lockstep
  one-counter reading is the wrong model**: the level-2 state is
  `(w_1[t], w_2[t−1], (1−h)(e_z−e_y))`, but closures compare the walks at a
  lag `c (Delta + s)` (`M(e_z − e_y) = −delta`). What works is **Lemma X**
  (monotone paths crossing at their endpoints meet; weak end allowed when a
  letter follows), which reads endpoints only and so crosses opaque tails,
  plus **Lemma Φ5′** (`s = −1`: `w_2` ends in an explicit suffix of length
  `2 − Delta` with two `z`). Ablations (exploratory): without the Φ5/Φ5′
  suffix the revealed runs a certificate needs grow with length (to 7 at
  30–40); without lagged cuts `s = −1` climbs to 5–6; extremum cuts of `h`
  are a marginal aid. With them (kernel `reveal_census`) the need is at most
  2 runs through length 10 exhaustively and at most 4 in seeded samples at
  lengths 40–60. **Blind splitting does
  not uniformize** the per-point certificates: open regions 44 → 533 → 994 as
  the budget grows 300 → 3,000 → 20,000, while every one of 11,664 tested
  points has an opaque-tail certificate. Next: a certificate-guided
  partition (lift a point certificate, carve its validity polyhedron). Do not
  spend more budget on relational/value splits. Tooling: `grep` without
  `--line-buffered` hides a long driver's progress until it exits. ·
  `p1a-a1-prime-2026-10-05.md` §3j; `p1a-excursion-route-literature-gate-2026-10-06.md`;
  `kernel/tests/test_odd_letter_family_certificate.mojo`

- 2026-10-06 · Certificate-guided partition (exact integer decomposition
  `impose_nonneg` + lifted base-point certificates) closes what blind
  splitting could not: Theorem Λ, the whole cell `(+1, 1)`. **Base points
  must be generic**: from the origin, certificates carve slices
  (`n_0 = 0`) and the cover peels one value at a time; with every variable 2,
  they exploit accidental equalities (`2 n_0 = n_3 + n_6`), and one carve split
  into 8,307 + 35,040 regions. Distinct primes `2, 3, 5, …` fixed both
  (`zyz* +y | yzy*`: 18,396 regions → 2,833). Drop duplicate carving forms.
  Tooling: never `pkill -f` a scratch binary; kill by the PID that `ps`
  lists. · `p1a-a1-prime-2026-10-05.md` §3k;
  `kernel/tests/test_odd_letter_family_certificate.mojo`

- 2026-10-06 · Regions that carry their own inequalities (`GuidedRegion`,
  `Prover` in `psc/cone_witness.mojo`) replace decomposition in the guided
  cover. Pitfalls met on the way, each now a regression: the verifiers' end
  tests asked the offset to be *identically* zero, which a carved region
  never makes it (they now ask the prover for `= 0` on the region); a form
  tightened by its gcd (`tighten`, Chvátal–Gomory, same integer points) is
  only re-provable with a multiplier (`f − 2 T >= 0`), so the prover reads
  multipliers off coefficient ratios; the base-point walk into a region
  overflowed `Int` and lifted a certificate at a garbage point (now capped,
  and a carve whose inside misses its own base point raises). Complements of
  carves are mostly *empty*, and often only through three assumptions at
  once; pairwise sums missed them and the raise-only walk found no point, so
  they were reported open (412 of them in `zyz* +y | yzy*`). Sums of up to
  three assumptions, integer bound propagation (`propagate_bounds`) and a
  local search on total violation took that pattern to 0 open (3,536
  regions). **Finite observation, not to repeat:** in the symbolic tail cell
  `s = +1`, `Delta = 1 + e`, point-wise McCormick quadrants do not converge:
  with `a_0 = 2, b_0 = b(p)` the base points climb `e ≈ 23, 701, 22397,
  716669` (×32 per step), and once points are walked into regions the cuts
  step `e` by one (slopes 23, 24, 25, …). For fixed `Z_2` the non-PIP set
  `(Z_2 − 1) e >= 2 Y_2 + 4` is a half-space, but over all `Z_2` it is not
  polyhedral, so finitely many cuts always leave wedges holding non-PIP
  points with `Z_2, e` both unbounded: a finite tail cover needs
  certificates valid on those non-PIP points too, not finer cuts.
  Certificate-before-cut (`cut_first = False`) does not converge at 5,000
  regions either (PIP-side base points reach `n ≈ 400`, beyond the offset
  bound). · `p1a-a1-prime-2026-10-05.md` §3k;
  `kernel/tests/test_odd_letter_family_certificate.mojo`

- 2026-10-06 · Theorem K's tail cells, what the obstruction is and is not.
  **Not the mathematics:** in a seeded sample (seed 1, 400 draws,
  `|w_2| <= 10`, `Delta <= 12`; `xlev`, scratch) of `s = +1` non-crossing
  members, every coincidence level is `<= 5`, and `<= 4` for `Delta >= 4`;
  members per `Delta` settle at about 63. Past a threshold depending on
  `(u, w_2)`, the shared tile's path is the same for every `Delta`, its
  `o`-side digit counted from the *end* of `y^Delta` (e.g. `zyzy y^Delta |
  zyy` at level 3 for all `Delta >= 2`), so the certificate is affine in
  `Delta`. **Not hidden Pisot constraints:** for `s = +1`, `f(1) < 0` is the
  whole Pisot condition (exact `pisot`, 5,680 of 5,680 points of
  `Y_2, Z_2 < 30`, `Delta < 30`), and 3,100 of them have `Z_2, Delta >= 2`.
  **It is the cover:** line mode works in fixed-`Delta` cells because
  `M (e_z − e_y) = (0, −Delta, −s)` is constant there; with `Delta = 1 + e`
  symbolic a variable line coefficient makes `M gamma` quadratic, which line
  mode refuses, and point-wise lifting from small-`e` base points carves
  `e`-bounded slices. Uniform McCormick corners `(k, 0)` cut `{Z_2 >= k,
  (k − 1) e >= 2 Y_2 + 4}` with no staircase but leave wedges. Also: the
  non-tail cells never fell back to a non-member base point (now they do),
  and carve complements were mostly empty (dropping implied forms and empty
  complements took `zyz* | yzy* +zzz` from 15,612 regions to 3,441). ·
  `p1a-a1-prime-2026-10-05.md` §3l.5; `kernel/odd_letter_family_certificate.mojo`
  (`search_point`, `mccormick_forms`, `_new_forms`)

- 2026-10-06 · Polynomial line mode (`psc/poly_line.mojo`) for the tail
  cells. Pitfall: lifting a point path by the *search's* candidate menu (run
  offsets anchored 0–2 from either end) found no candidate in all 15
  quadratic cases (s = +1 tail, 3,000 regions): states agreed, offsets did
  not. Building candidates from the point's own step (its offsets anchored at
  either end, or solved to hold a coordinate) gives polynomial certificates,
  some on a whole region uncarved. Open: most lifts end with an offset whose
  degree-2 part does not vanish, i.e. the certificate holds on a slice, which
  a finite cover cannot use. Also: the fixed cell `(+1, 2)` does not close
  (15 of 20 leaves, 8 revealed runs), so fixed `Delta` is not a way around
  the tail either. · `kernel/tests/test_poly_line.mojo`

- 2026-10-06 · Lifting is linear algebra once the segments are fixed: the
  letters are then determined and the end offset is linear in the run
  offsets, so "affine offsets with `gamma_L = 0` identically, agreeing with
  the point" is one exact system over Q (`solve_lift`). It answers
  definitively where candidate menus only fail to find: in `zyz +yy | zyz`
  (cell `(+1, 2)`, every run revealed) the base point's first path has
  **no** such offsets, while other paths at the same point do
  (`enumerate_point_paths`); open regions 2 → 1, one certificate covering a
  whole region uncarved. The remaining one is a boundary slice (`n4 = 0`)
  whose 40 enumerated point paths all fail; Lemma X closures are not yet
  solved linearly. · `kernel/psc/poly_line.mojo`; `kernel/tests/test_poly_line.mojo`

- 2026-10-06 · Two cover leaks, each closing `zyz +yy | zyz` (cell
  `(+1, 2)`, every run revealed: 2 open → 0, 81 regions → 51, 62 s → 4 s).
  (1) With `Delta` fixed, Lemma P1's form is *affine*, and the cover never
  split by it: it certified member base points and cut only at non-member
  points, so a region whose members are finite (here 3 points,
  `f = n3 + n5 − 1`) ran out of peels. Now `{f >= 0}` is cut once and the
  rest carries `f <= −1`. (2) A region whose assumptions pin every
  occurring variable is one substitution, but counted as live and never
  reached exact decision; propagated bounds with `lo = hi` are now
  substituted. Also: Lemma X closures solve linearly too
  (`solve_crossing_lift`). Tooling: an unset shell variable sent a build to
  `/olf20` and four logs to `~` (left for the user to delete; the safety
  check blocks the removal). · `kernel/odd_letter_family_certificate.mojo`
  (`_affine_pisot_form`, `_pin_fixed`); `kernel/psc/poly_line.mojo`

- 2026-10-06 · s = −1 tail cell, `zy* | zy* +[z*]` at 1,500–3,000 regions,
  never closing. The McCormick cut at corner `(2, b(p))` walks `b` down one
  unit per cut (69, 68, 67, …): 636 of 1,500 regions were cuts. Uniform
  corners `(k, 0)` did not help (1,001 cuts, 359 open), certificate-before-
  cut was worse (996 open). Descending from a feasible point to a member
  (coordinate descent on Lemma P1's `f`) cut the cuts to 63 but left 464
  regions with no certificate. Their base points have one y-run in the
  thousands (n2 = 2,134), forced by large constants that earlier cuts left
  in the region's inequalities, beyond the search's offset bound; smaller
  candidate points change nothing there. Not reached by point heuristics:
  the tail needs certificates (or cuts) that do not inherit those
  constants. · scratch `xt m`; `kernel/odd_letter_family_certificate.mojo`
  (`pisot_carve_forms`, `_descend_to_member`, `_base_candidates`)

- 2026-10-06 · Witness shapes of `s = +1` non-crossing members at large
  `Delta` (scratch census, digits read structurally: in `u` from its start,
  in `y^Delta` from its end, in `w_2` from its start). **Sampling pitfall:**
  rejection sampling repeats members; a "dominant" level-4 shape inside
  `y^Delta` (72% of 300 draws at every `Delta` in 6..20) is one family:
  its Parikh condition is `(M^4 − Delta M^3 − 3 M^2 + (Delta − 4) M − 2) e_y = 0`,
  i.e. `chi` divides that quartic, i.e. `w_2 = z`, `u = zz`. Counting
  *distinct* members (all with `|w_2| <= 6`, `Delta = 8`): 37 members, 15
  shapes, no shape a majority. The leading ones are uniform in `Delta` and
  affine in run lengths, e.g. `u = zzy^k z`, `w_2 = zy^k z` at level 3 with
  the `o`-side position `k − 1` from the end of `y^Delta`, which is the
  form `solve_lift` finds; so the tail's obstacle is the cover, not missing
  certificates. For `s = −1`, `Delta = −6`, `|w_1| <= 5`: Lemma P1 forces
  `Y_1 >= 4`, so all 28 members have `w_1 = zyyyy` and `w_2` = two `z` in
  `y^10`; 11 shapes, all level 4, reading `w_2`'s `z` by position from its
  end (the x-block), again affine. · scratch `shapes2.py`, `shapes3.py`

- 2026-10-06 · Tooling, measured: the guided cover's tail regions cost
  ~2 s each (300 regions: 9m51s), and neither the candidate search's
  degree, nor its node budget, nor string-keyed polynomials were the cause
  (each change: same 9m40s–10m13s, identical results). A stack sample with
  `gdb -p PID -batch -ex bt` showed it at once: exact RREF over `BigZ`
  rationals (a gcd per product) in the linear lift, on systems that are
  mostly inconsistent. Screening mod two primes below 2^31 first: 42 s,
  identical results. Sample before optimizing. · `kernel/psc/poly_line.mojo`
  (`_consistent_mod`)

- 2026-10-05 · Tooling: a test pinned an unscreened parameter tuple and the
  exact `coincidence_level` refused it ("the powered characteristic polynomial
  is reducible"). Screen before deciding; the refusal is the procedure failing
  closed correctly, not a bug. · `kernel/tests/test_a1_normal_form.mojo`

- 2026-10-05 · On the catch-up-free `|det M| = 2` class the surviving aligned
  template is an explicit normal form: the odd set of Proposition C is exactly
  the bad edge, `O = {x, c}`, so `sigma(x) = x y^p s_x`, `sigma(c) = c y^q s_c`,
  `sigma(y) = t y^r s_y` with the four endings in `{x, c}`. The lemma behind it
  is worth keeping: `|O| <= 2`, because all three letters odd forces every
  image to have length exactly two, hence every column sum 2, hence Perron root
  the rational number 2, contradicting irreducibility (checked independently:
  no nonnegative 3x3 matrix with all column sums 2 is PIP). Two consequences:
  the 18 catch-up-free corpus specimens with `|O| = 1` cannot carry case (i) of
  the template at all, and the alternating template forces `sigma(a) = b` or
  `sigma(b) = a` as a single even letter, landing in the §5.6g one-E-letter
  sub-class. · `p1a-a1-prime-2026-10-05.md` §3a

- 2026-10-05 · Exploratory sweep of that normal form at three budgets,
  `p, q, r <= 5`, `<= 8`, `<= 11`: 174, 420 and 766 PIP members with
  `|det M| = 2`, A1′ witnessed on **every** one, coincidence level at most 7
  throughout. The finding worth not recomputing: **the tail does not move.**
  The level-4 to level-7 counts are identical at all three budgets (8, 2, 2, 2)
  while only levels 2 and 3 grow, so the hard cases do not scale with the
  parameters. The 14 members of level >= 4 are the same 14 every time, form 7
  mirror pairs under `x <-> c`, and all have `p, q, r <= 3`; the deepest has
  `sigma(x) = xyc`, `sigma(c) = cx`, `sigma(y) = cyc` with its first shared
  tile at position 311. The method is cheap because equal Parikh prefixes have
  equal length, so the search is one pass with two integer counters. Not a
  verdict: a member outside the range is uncovered, and the cap column is
  reported separately (zero on all three). Now ported:
  `kernel/a1_normal_form_census.mojo` decides each member with the canonical
  exact `coincidence_level`, so a negative is a verdict and the driver raises
  on one, and it reproduces the probe cell for cell at bounds 5 and 8. The
  regression pins **two** bounds on purpose, so that the tail claim itself is
  guarded. The probe is kept as provenance with its output and digests. ·
  `p1a-a1-prime-2026-10-05.md` §3a; `kernel/tests/test_a1_normal_form.mojo`;
  `archive/2026-10-05/session-probes/`

- 2026-10-05 · A1′, the obligation Theorem C leaves, is the **residual** half
  of all-pairs strong coincidence: under its hypothesis `h^n(x) = x != c =
  h^n(c)` for every `n`, so the pair is never merged and its witness is
  strictly interior. So A1′ inherits the strong-coincidence census: **0
  failures on all 408,798 PIP specimens**, residual level at most 15. Worth not
  attempting: there is no sharper finite test, because A1′'s hypothesis
  presupposes a bad edge and no verified specimen has one — a specimen
  satisfying it non-vacuously would refute SC_all and PSC. ·
  `p1a-a1-prime-2026-10-05.md` §2

- 2026-10-05 · On the catch-up-free `|det M| = 2` class, **A1′ and T2 are the
  same statement**, so #138's aligned branch and #139's strict-zipper branch
  converge. Mechanism: Theorem C's template gives `h(x) = x`, `h(c) = c`, hence
  `h(x) != h(c)`, so Lemma A's contrapositive forbids any offset-zero child of
  `(x, c, 0)` other than its leftmost, which is itself; a coincidence must
  therefore arrive through a nonzero-offset return, and by Lemma P every such
  return is a simultaneous birth, which is T2's object. Covers all 210
  catch-up-free corpus members (all of determinant 2) and 570 of 654 at total
  length <= 8. · same §3

- 2026-10-05 · Why A1′ is not a corollary of the Barge-Diamond import, in one
  line to stop the question being reopened: BD Theorem 1 produces **one** of
  the `d(d-1)/2` pairs, and neither of its two cases can be aimed at a
  prescribed pair. For `d = 2` there is only one pair, which is exactly why the
  two-letter case is a theorem; for `d = 3` the two bad edges are left open and
  A1′ asks for the aimed version on one of them. · same §4

- 2026-10-05 · #138's aligned branch has **one** surviving obligation, not
  two. Theorem C: passing to `sigma^2` squares the first-letter map, a fixed
  bad edge is permuted by it so the square fixes the edge pointwise, and in the
  alternating-E template the square is the identity — so all three
  sub-templates become the case where both letters of a bad edge are
  `h`-fixed. Every hypothesis transfers (`sigma^2` is PIP because `beta^2` is
  still cubic; the good pair survives by raising the level; a `sigma^2`-child
  is a `sigma`-grandchild). Certificate: 36/36 viable endpoint/good-edge
  placements, with `h o h` fixing at least two letters always. The surviving
  statement in classical form: two distinct one-sided fixed points of a PIP
  substitution, anchored at a common point, share a tile. ·
  `p1a-template-collapse-2026-10-05.md`; `kernel/psc/hub_selector.mojo`

- 2026-10-05 · Stop/go on that surviving obligation: it is a **special case of
  the open ternary strong coincidence problem**, not a corollary of the
  Barge-Diamond import. BD 2002's Case 1 (maximality) produces two eventually
  coincident segments that start at the same point — exactly the aligned
  configuration — but the pair it hands over is whichever maximality gives, and
  the argument cannot be aimed at a prescribed pair; that is why `d >= 3` is
  open. Negative control worth keeping: eventual coincidence is stable under
  raising the level but is **not** transitive (two witnesses decompose
  `sigma^n(j)` at unrelated positions), so any proposed proof that would also
  give transitivity is wrong or is a major result. Also recorded:
  Akiyama-Gaehler-Lee settle PSC by exhaustive search for every three-letter
  substitution of incidence trace at most 2 — a finite-domain fact worth
  pairing with this repository's own trace condition
  (`kernel/psc/degree2_sieve.mojo`), not a mechanism. ·
  same note §4

- 2026-10-05 · Proposition LC verified exactly on the whole standing corpus:
  10,584 terminal leftmost cycles over 4,554 specimens, every one sign-constant
  and prefix-vs-interior, no capped box graph, no failed replay, longest
  `r = 39`; 10,128 cycle equations replayed over Z and 456 past the exact
  integer range, reported uncomputed. Two sharpened corollaries: terminal
  cycles come in **mirror pairs** of opposite sign, so their number is even
  (LC4 — the catch-up-free counts are 2, 4, 6, 8, 10, never odd); and a box
  graph with **no** terminal cycle has `Z(s) = ∅` for every seed, giving
  finiteness for that substitution by Proposition 5.47 (LC5), which covers
  1,794 of the 4,554. LC5 is a cheaper certificate, not a new finite-domain
  result — the Proposition V census already certifies the whole corpus — and
  it is one-directional and useless for the uniform statement, since all 210
  catch-up-free specimens have cycles. ·
  `p1b-leftmost-chain-periodic-pair-2026-10-05.md` §§8–8a;
  `kernel/leftmost_chain_census.mojo`

- 2026-10-05 · The leftmost child is a *function* on nonzero-offset vertices,
  so `CU` is the complement of the basins of its terminal cycles, and every
  such cycle is a prefix-vs-interior periodic pair with constant offset sign
  (Proposition LC). Worth not rederiving: the sign is preserved by every
  leftmost step, so the catching side's child index is always 0 and its letters
  follow the first-letter map `a -> sigma(a)[0]`; at most three letters are
  periodic for it, so the prefix side of every cycle is one of at most three
  tilings. This gives Lemma P back in one line. It does **not** give T1: the
  reachability half is still a pointwise hitting problem. ·
  `p1b-leftmost-chain-periodic-pair-2026-10-05.md`;
  `kernel/psc/leftmost_chain.mojo`

- 2026-10-05 · Stop/go on the leftmost-cycle route: Siegel-Thuswaldner's
  zero-expansion graph (Def. 5.1 of *Topological properties of Rauzy
  fractals*) is the same principle — a finite graph whose nodes all lie on
  infinite paths decides whether 0 lies in a tile — so claim no novelty for it.
  The decisive hypothesis boundary: their Proposition 5.2 is for primitive
  **unit** Pisot substitutions and its proof uses unimodularity at the step
  "`gamma_{l+1} ∈ pi(Z^n)` by the unimodularity of `M`", which is exactly the
  `M^{-1}`-integrality that Proposition LC(4) must carry explicitly as
  `ab(Q) ∈ (I - M^r) Z^A`. Their graphs are in the contracting representation
  and are not functional, so no sign invariant and no prefix-vs-interior
  dichotomy there. Geometric property (F) is the right dictionary entry for a
  resolved carry. · same note §5

- 2026-10-05 · Finite observation worth not recomputing: Tribonacci
  `0 -> 01, 1 -> 02, 2 -> 0` has **no** terminal leftmost cycle at all — every
  nonzero-offset vertex reaches a catch-up — which is the expected unimodular
  behaviour (Lemma P is void). The smallest witness in the other direction is
  `0 -> 1, 1 -> 12, 2 -> 022`, with two cycles of length `r = 1`,
  `ab(Q) = e_0` and `w_0 = (0, 1, -1)`; it is checkable by hand and is pinned.
  The catch-up-free `1 -> 22, 2 -> 012` specimen's cycles have `r = 15`, where
  `M^r` is already past the exact 64-bit integer range, so its offsets are
  reported as uncomputed rather than assumed. · `kernel/tests/test_leftmost_chain.mojo`

- 2026-10-05 · The closure behind `PDSImpliesRepoG1` tracked only the Barge
  import; its five repository inputs were named in the record `source` field
  but were not ledger nodes. Three are now nodes — `ReturnModuleFullRank`
  (Theorem R), `PeriodicPairOneFibre` (Proposition F) and
  `StrictZipperPeriodicPairForm` (Theorem B with Lemma C and Corollary B′) —
  and the closure stays complete. The trap worth not re-finding: manuscript
  Proposition 5.47 must **not** be added as a dependency, because the existing
  `G1HalfCoincidenceRoute` node bundles the half-coincidence bound with its
  open all-seed premise, so requiring it would make an unconditional
  implication read as conditional on an open gate. Splitting that node into
  premise and mechanism is the only way to model 5.47's role, and it was not
  attempted here. · `tools/make_ledger.py`; `audit-2026-10-04.md` §D.4
  resolution

- 2026-10-05 · The three manuscript statements tagged
  `\Status{Theorem}, conditional only on its hypothesis` (Theorem 5.38,
  Propositions 5.46/5.47) now read `\Status{Conditional}` with the open
  hypothesis named. Carried as audit debt since 2026-09-20; it was always only
  a taxonomy inconsistency, since every generated surface already classified
  them as conditional. · `audit-2026-09-20.md` §5, `audit-2026-09-27.md` §G.1,
  `audit-2026-10-04.md` §D.6

- 2026-10-05 · Tooling pitfall: `claim_governance`'s promotion check reads a
  proving phrase within 120 characters of any claim alias, and its
  `negating_context` list does not contain "none". A section-closing
  disclaimer of the form "None of the above is proved" therefore *triggers* a
  promotion finding against a claim name a few lines above it. Write the
  disclaimer without a proving phrase ("nothing here discharges an open
  premise; X remains open") rather than relying on the negation list. ·
  `tools/claim_governance/checks/promotion.py`, `claim_governance.toml`
  `[promotion]`

- 2026-10-04 · Independent adversarial audit (no counterexample found) of
  Lemma C, Theorem B, Corollary B′, Proposition F, Theorem R, Proposition V,
  Theorem S, the mass lemma, Lemmas E, VT, B, the Barge-class lever,
  Proposition FP, Corollary FP′ and the region argument. All hold as
  corrected; fifteen findings applied in the notes (dated corrections). The
  one open item: the hypotheses of the imports behind Theorem S (Barge 2013
  Thm 4(5),(6); Barge 2015 item (3)) are recorded but not audited in any gate.
  Do not cite "Barge 2013 Thm 4(3)" (not recorded) or BK Lemma 5.12 for
  "no common tile ⇒ cr ≥ 2" (wrong direction). Theorem S implies "PDS ⇒ G1 for
  the all-seed automaton", which manuscript Open Problem 4.24 declines to
  assert; flag it at review. · `p1b-vertex-coincidence-box-2026-10-02.md`
  §5.1, §7; `p1b-strict-zipper-periodic-pair-2026-10-02.md`;
  `p1b-periodic-pair-fibre-literature-gate-2026-10-02.md` §6
- 2026-10-04 · The Theorem S import gap is closed: Barge 2013 Thm 4 (Pisot
  family) and Barge 2015 §1 items (2)–(3) (primitive, non-periodic, Pisot
  inflation) assume neither unimodularity nor irreducibility, so every PIP
  substitution qualifies. Do not re-audit. ·
  `coincidence-rank-imports-literature-gate-2026-10-04.md`
- 2026-10-04 · `PDSImpliesRepoG1` promoted to repository-proved (Theorem S
  route; audited; human review pending) and manuscript Proposition
  `prop:PDS-implies-G1` added; the coincidence half of Open Problem 4.24
  stays open. · `tools/make_ledger.py`; manuscript §4.8
- 2026-10-04 · Pre-existing false positive on `main`: `tools/audit_manuscript.py`
  flags `docs/psc-motivation-2026-10-02.md:58`, where "PSC is closed" appears
  in a list of formulations to *avoid*. Not caused by this branch. ·
  `tools/audit_manuscript.py` (psc-closed-premise rule)
  *Fixed 2026-10-04:* the rule now reads a Markdown list together with its
  colon-terminated lead-in paragraph and accepts "avoid" as negation; an
  affirmative list ("Results:" / "- PSC is closed.") still fails. ·
  `tests/test_audit_manuscript.py`
- 2026-10-04 · Former manuscript Open Problem 4.24 answered in full: pure
  discrete spectrum gives termination with coincidence from every seed,
  legal or not (Theorem `thm:seedwise`; ledger `PDSImpliesSeedwiseTermination`,
  with imported `StrongCoincidenceFromPDS`). Dated notes that still call 4.24
  open (`audit-2026-09-20.md`, `bsw-import-literature-gate-2026-09-21.md`,
  `overlap-finiteness-and-coincidence-density-2026-09-13.md`) are history, not
  status. · manuscript §4.8; `formal-productivity-reduction-2026-10-04.md`

- 2026-10-05 · Vendoring review caught shared machine-integer and governance
  defects beyond green consumer CI. FMK #63 repairs checked products and
  signed-minimum GCD refusal, exact support-based primitivity, alternative-route
  closure and executable-source coverage. All twelve packages now match landed
  commit `360bc90c27893900d30718e42d61d14ce255e530`; the boundary-synchronization
  wrapper propagates upstream refusal. ·
  <https://github.com/larsbx/finite-math-kernels/pull/63>; `vendored.toml`;
  `kernel/psc/boundary_sync.mojo`
- 2026-10-06 · PSC's substitution application and powers now come from the
  vendored `Substitution.apply` / `apply_n`: the second `apply_substitution`
  in `oa_overlap_types` and `one_tile._power` are deleted, and
  `legal_tower.apply_substitution_n` and `dumont_thomas.power_substitution`
  delegate. The alphabet-generic callers keep the trusted (unvalidated)
  constructor; the alphabet-3 callers keep `bpa.sigma3`'s abort, at depth 0
  still unconsulted. `periodic_pair._image` stays: its word cap refuses
  mid-construction, which `apply_n` cannot. Claim receipts and the full Mojo
  test log are byte-identical before and after. · `kernel/psc/legal_tower.mojo`;
  `kernel/run_tests.sh`
- 2026-10-06 · `pisot.is_primitive(Mat3)` now delegates to the vendored
  `integer_matrix.is_primitive` (Boolean support powers). The old body
  multiplied real powers `M^1..M^5` with unchecked `Mat3.__mul__`, so a
  matrix with entries large enough to wrap could be misjudged; on every
  matrix whose fifth power fits a machine integer (all incidence matrices
  here) the verdicts agree, as `test_boundary_sync` already pinned. The
  vendored test raises only on a dimension mismatch, impossible for a
  `Mat3`, so the view aborts there. `periodic_pair._checked_mat_mul` is
  replaced by the checked `integer_matrix.matmul`: it raises exactly when
  the old one did, though in a contrived case with two overflowing entries
  the message may name addition where the old named multiplication, or the
  reverse (loop order i,k,j against i,j,k). · `kernel/psc/pisot.mojo`;
  `kernel/psc/periodic_pair.mojo`
- 2026-10-06 · The 2026-10-04 session-probe replay pointed `MOJO_DIR` at the
  retired `mojo/`; repointed to `kernel/`. All five Mojo probes compile
  unchanged against the current APIs and reproduce the archived results
  (vc_try radii 29,17,18 / 61,337 states / 716 recurrent; closure 276 + 72;
  diagonal 1,080,828 / 1,153,308 of 1,154,040, 180/30; direct 4170 of 4344,
  29,712 vertices), compared against the README index (the archived
  `rerun_*.out` files were never committed; the fresh ones carry new
  timings and were not written back). ·
  `archive/2026-10-04/session-probes/probes/rerun.sh`
- 2026-10-06 · `psc.real_root_sign` now builds its Tarski query on the
  vendored `qpoly` (`normalize`, `derivative`, `mul`, `remainder`, `neg`,
  `evaluate`, `variation_difference`); its `poly_trim`, `poly_deriv`,
  `poly_mul` and `poly_rem` are deleted. `tarski_query`, `count_real_roots`,
  `isolate_real_roots` and `sign_at_isolated_root` stay: `qpoly` has no Tarski
  query and isolates only the largest root. One semantic difference: the old
  helpers raised on a rejected rational, `qpoly` aborts (via `q_is_zero`), so
  `tarski_query` now checks its inputs are accepted and raises first; accepted
  rationals stay accepted under every operation used. Runtime unchanged:
  13,530 `sign_at_isolated_root` calls take 15.7 s on each side;
  `overlap_contracting_census` 615/615 s before, 647/614 s after;
  `vertex_coincidence_census` 791/647 s before, 855/700 s after (run-to-run
  noise is about 20%), output byte-identical. · `kernel/psc/real_root_sign.mojo`;
  `kernel/tests/test_overlap_contracting.mojo`
- 2026-10-06 · `psc.pisot` and `psc.pisot_screen` take the derivative,
  negation, gcd and Cauchy root bound from the vendored `qpoly`;
  `poly_derivative`, `cauchy_bound` (`3 + max floor|p_k/p_n|`, a looser
  bound than `qpoly.root_bound`'s `1 + max |p_k|/|p_n|`; only ever an
  enclosing interval, so no count changes), `pisot_screen.poly_gcd` and
  `int_cauchy_bound` are deleted. Kept local after measurement: `poly_eval`
  (unrolled; `qpoly.evaluate` is the reference algorithm, about 15% slower
  in `pisot_polynomial_bench`), `poly_degree` (`qpoly.degree` copies),
  `poly_rem` (keeps length, returns the dividend for a zero divisor where
  `qpoly.remainder` aborts; `test_pisot_polynomials` pins it) and
  `sturm_chain` of `p` itself: `qpoly.sturm_chain` passes to the squarefree
  part first, and an all-`qpoly` `is_pisot_charpoly` ran about 17% slower on
  the 3,375 monic cubics with `|c_i| <= 7`. The two chains differ only for
  non-squarefree `p` with a root at a count endpoint, outside Sturm's
  hypothesis: the plain chain gives `-1` on `(-1, 1]` for `(x - 1)(x + 1)^2`.
  `is_pip` tests irreducibility first, and the `is_pisot_charpoly` verdicts
  agree on all 3,375 cubics. The chain is now built once per cubic rather
  than once per count: `test_census_library` 13.3/14.0 s to 8.5/8.2 s,
  `census.mojo` 91/98 s to 84/88 s. Claim receipts and the full Mojo test log
  are byte-identical before and after. · `kernel/psc/pisot.mojo`;
  `kernel/psc/pisot_screen.mojo`
- 2026-10-06 · Tooling pitfall: `tools/verify_all.sh` and a `uv tool`
  `pytest` fail `manuscript source integrity` when `pypdf` is missing from
  that interpreter. That is the pinned dev dependency (`pyproject.toml`), not a
  manuscript defect; install `pypdf==6.19.0` into the interpreter that runs
  it. · `tests/test_check_manuscript_source.py`
- 2026-10-06 · Symmetry, endpoint maps, Barge class, bounded BPA, Dumont-Thomas,
  return lattices and the strong-coincidence automaton moved to the vendored
  `substitution_dynamics` over an explicit alphabet; only the Perron-field
  reserve and the C4 A..G names stay here. Pitfalls met: `psc.symmetry.word_key`
  renders arbitrary integer lists (cycle lengths, counts), so it stays the
  plain decimal concatenation rather than the package's bracketed letter key;
  pruning-independence makes the shortest coincidence witness, minimised
  sizes and coaccessible counts reproducible under any sound bound, which is
  how the package regressions pin this repository's outputs. Two orbits of a
  self-map of d letters that meet do so within d - 1 steps (exhaustive,
  d <= 6). · finite-math-kernels `tests/substitution_dynamics/`
- 2026-10-06 · Owner decision: the vendored `prolongable_points`
  (`substitution_dynamics/dumont_thomas.mojo`, finite-math-kernels
  `d61bcf8`) reports each letter at its minimal prolongable power only (its
  first return under the first-letter map), as its docstring says, not again
  at every multiple of its period up to `|A|`. Tribonacci now has one
  prolongable point `(1, 0)` instead of `(1, 0), (2, 0), (3, 0)`;
  `test_oa_overlap_types` pins that. In `oa_type_inclusion_census` and
  `oa_failures_probe` only the `"points"` field of 17 of the 22 per-specimen
  JSON lines drops (3 -> 1, 5 -> 3, 6 -> 2), where the dropped powers were
  duplicates giving the same fixed-point word; union types, witnesses, every
  CI-pinned summary line and the claim receipts are byte-identical. The
  per-specimen lines are recorded nowhere in the repository. ·
  `kernel/tests/test_oa_overlap_types.mojo`; `kernel/oa_failures_probe.mojo`

- 2026-10-06 · Repository-wide PSC research audit confirms the canonical
  status is coherent after #153: PSC and `OP_seed`/#84 remain open, and no
  accidental PSC promotion was found. Highest-priority review debt is the
  October 4 PDS => PPVC/G1 => all-seed-termination chain, whose live surfaces
  still say human review pending. Research priority is narrowed to seed-strength
  #84 plus an occurrence-compatible adelic coverage/alignment theorem for #139;
  #9 should supply only portable ordered-factorization lemmas. PR #223's
  Dumont–Thomas streaming regression is resolved at the current FMK pin;
  PR #221 should not merge unchanged because its side-notes entry is missing
  and its base predates the current vendoring state. No claim status changes. ·
  `audit-2026-10-06.md`
- 2026-10-07 · Dated correction to the October 6 PSC audit entry: PR #221 was
  rebased, supplied its required benchmark/ledger locator, revalidated, and
  merged at 00:45:58 UTC as `f09627e377abae49e5a4bf13694cb0e15f11ed36` after
  green current-head workflows and a no-findings review. Its tooling finding
  is resolved; the October 6 snapshot and prior ledger entry remain intact.
  No mathematical claim or review status changes. ·
  [October 7 follow-up](audit-2026-10-06.md#7-follow-up-2026-10-07);
  [PR #221 evidence](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/221)
- 2026-10-07 · Specimens already settled by the literature: Tribonacci,
  Kol(3,1), the two Sirvent–Solomyak ternary examples, the Arnoux–Rauzy
  product `σ₁σ₂σ₃`, and the three circulated Rauzy-fractal examples
  `12,31,1` / `12,23,312` / `123,1,31` all terminate with coincidence on the
  all-seed `B_sigma`; six of them lie inside the 145,806-specimen
  finite domain. The circulated `123,1,1132` has `det M = 0` and is not PIP.
  The Sirvent–Solomyak count of 260 pairs of length 194 is not reproduced
  under the `(ab,ba)` seed convention (257 / 137); it stays unconfirmed until
  checked against the paper's full text. No claim status changes. ·
  [motivations note](motivations/ternary-literature-context-2026-10-07.md);
  `kernel/tests/test_ternary_literature_specimens.mojo`
- 2026-10-07 · Adversarial audit of Proposition V and Theorem E found no
  disproof and no failing proof step. An independent oracle reproduced every
  computational input: the Theorem E class enumerated to image length 5 stays
  in the normal form and is coincident; the 27-member residue was reproduced;
  the Proposition V radii hold with margin ≥ 2. Four presentation fixes were
  applied to the A1′ note: "position" means prefix length, L_BC's dead
  `r = q = 0` clause was removed, two endings have det divisible by 4, and
  §3b.7 line ranges are now explicit. The dead clause stays in the kernel's
  `lemma_witness`, where it is unreachable. No claim status changes. ·
  `audit-adversarial-prop-v-theorem-e-2026-10-07.md`,
  `archive/2026-10-07/session-probes/`
- 2026-10-07 · Correction to the entry above: the dead L_BC clause is now also
  removed from `lemma_witness` in `kernel/a1_normal_form_census.mojo`.
  `tests/test_a1_normal_form.mojo` passes unchanged (453 named witnesses,
  27-point residue), which confirms the clause never fired. ·
  `kernel/a1_normal_form_census.mojo`
- 2026-10-07 · The 145,806-specimen PDS statement does not need Theorem B,
  Lemma C, Proposition F, Theorem R, Theorem S or Proposition V(2): step 1 of
  Proposition V (cycle vertices lie in the box, a geometric series) with
  Proposition FP turns the recorded box verdicts and SC_all into formal
  productivity, and FP gives PDS both through Lee–Moody–Solomyak overlap
  coincidence and through Theorem 5.38. It also certifies termination with
  coincidence from every swap seed, so the 120 budget-exhausting cube-family
  specimens need no direct `B_sigma` build. The swap-seed graph misses box
  cycle vertices (38 on the cube specimen), so it cannot replace the box on the
  literature route. A fresh re-derivation of Lemma C, Theorem B, Proposition F,
  Theorem R and depth-note Propositions 1/4 found no error. ·
  `pds-certificate-from-the-box-automaton-2026-10-07.md`
- 2026-10-08 · The 145,806-specimen PDS statement is promoted to the claim
  ledger as the finite-domain theorem `BoundedPureDiscreteSpectrum` (claim
  map row "Finite-domain pure discrete spectrum"). The proof-dependency
  ledger is unchanged, because the claim is finite-domain, not a universal
  implication. ·
  `pds-certificate-from-the-box-automaton-2026-10-07.md` §§5, 9;
  `claim_governance.toml`
- 2026-10-08 · PR #228's Python oracle `_poly_rem` now caches the exact
  leading reciprocal and nonzero divisor terms for degree >= 4; small divisors
  retain dense division after setup overhead was measured. Independent dense
  quotient/convolution checks cover 4,800 rational pairs (324 cached-path
  cases); all 3,375 cubic caller results agree. Recorded sparse degree-12/32
  workloads improve 3.19×/7.43× in elapsed time; no uniform dense or whole-screen
  speedup is claimed. The unrecorded "14s to 8s" figure is withdrawn and the
  PR's incorrectly dated `2024-05-18` `.jules/bolt.md` entry is removed.
  The tracked Markdown-link guard requires a removed file's deletion to be
  staged before replay. No mathematical claim status changes. ·
  [scope, regression and replay](poly-rem-sparse-rational-2026-10-08.md);
  [pinned benchmark](../evidence/poly-rem-sparse-2026-10-08/benchmark.json)
- 2026-10-08 · Seed strength buys no slack in truth: for each PIP `sigma`,
  one productive swap seed ⟺ every seed ⟺ FP ⟺ PDS (Theorem 5.38 forward,
  Corollary FP″ back), so do not look for a seed that avoids an obstruction.
  The object does depend on the seed: on 444 of 4,554 standing specimens the
  three seeds reach different recurrent parts, and none is ever empty. The
  census domains are closed under reversal, so the prefix SC census already
  gives two-sided SC on 408,798 specimens. Class B lines with slope 3 and
  `r = q − 1` leave PIP (a second eigenvalue of modulus 1, or above it). ·
  `p1-seed-strength-2026-10-08.md`
- 2026-10-08 · Class B swap-seed graphs are constant on sectors of the
  `(q, p)` plane bounded by slopes `1, 3/2, 2, 5/2, …` (74 / 226 vertices for
  `r = q + 1`; 123 / 171 / 217 for `r = q − 1`), with sectors accumulating at
  slope 3; along `p = 3q + 11 − d`, `d` fixed, the graph grows linearly in `q`
  (`d = 0`: 2,655 → 4,893 vertices for `q = 8 → 28`). Do not look for a finite
  symbolic graph on the top layer: it needs an index variable. Scans are
  scratch exact-kernel runs at `q = 12, 20, 21, 28, 40`. ·
  [cone note §1, §5](p1b-symbolic-cone-2026-10-08.md)
- 2026-10-08 · Retired for two parameters: the parametric Sturm–Tarski sign
  reader of `psc.symbolic_line`. Its sequence entries need not keep one sign
  on a 2D region even when the query does; the cone engine brackets `beta`
  between certified rational functions instead. On Theorem L's line the
  bracket method certifies from `q >= 6`, where Sturm needed `q >= 52`. ·
  `kernel/psc/symbolic_cone.mojo`
- 2026-10-08 · Tooling pitfall: Pólya's multiplier cannot certify a
  polynomial whose top form vanishes on a ray of the orthant (e.g.
  `(s1 − s2)^2 + s1 + 1`, or a one-variable polynomial lifted by
  `1 + u + v`); the region reader lifts only by the coordinates that occur. ·
  `kernel/tests/test_symbolic_cone.mojo`
- 2026-10-08 · Rauzy representability of the closed claims: of the 47
  closed repository-proved claims (44 ledger nodes with complete closure plus
  three hand-ledger claims), 11 are natively statements about adelic Rauzy
  pieces, 2 partly, and 34 not: they use degree ≥ 2 subword or free-Lie
  invariants that the Parikh map erases, or stay on `Z^A` without reaching
  the projection (factoring through ℓ is necessary, not sufficient). The shortest PDS route and
  the #139 frontier lie on the Rauzy side. This is an interpretive map; it
  moves no claim status. · `rauzy-representability-2026-10-08.html`
- 2026-10-08 · Correction to the 2026-10-08 `BoundedPureDiscreteSpectrum`
  entry above ("the proof-dependency ledger is unchanged"): the two notes' proved results are
  now proof-dependency (TLA+) nodes. Box note: `BoxCycleContainment` (Lemma Ω1),
  `BoxAutomatonCertificate` (Theorem Ω), the open gate `FormalProductivity`,
  the import `OverlapCoincidenceCriterion` (LMS 2003 Lemma 6.9 + Thm 4.7, LS
  2012 Thm 4.3), and consequences (a), (b), (c) as `PDSFormalProductivityRoute`,
  `PDSFormalProductivitySeedRoute` and `G1FormalProductivityRoute`; the last
  is a fourth alternative establishment of canonical G1. Leftmost note:
  `LeftmostChainCycleStructure` (Lemma S, Proposition LC, Corollary LC4) and
  `LeftmostChainG1Certificate` (Corollary LC5). Routes (b), (c) and LC5 cite
  Theorem 5.38 and Propositions 5.46/5.47 for their mechanism but do not depend
  on those nodes, which bundle the weaker open seed gates (the D.4
  resolution). New model `MCLedgerFormalProductivityGateAssumed`: FP with the
  two imports reaches G1 and both PDS routes, and leaves PDS, SCC Producer and
  every seed gate unestablished; all 15 TLC models hold. No status of PSC, G1
  or any gate changes. ·
  `tools/make_ledger.py`; claim-map rows from "Cycle vertices lie in the box
  automaton" and "Leftmost-chain cycles are prefix-vs-interior pairs"
- 2026-10-08 · Review of the two notes before promotion, from the statements:
  Lemma Ω1(1) needs the map `w -> (<ell, w>, (sigma_k <ell, w>)_k)` to be
  invertible over `R`, not only injective on `Z^3`; it is, since it factors as
  a Vandermonde matrix of the distinct conjugates of `beta` times the rational
  coordinate matrix of `ell`, which is invertible by `Q`-independence. Ω1(2)'s
  bound uses `|1 - sigma_k(beta)^p| >= 1 - mu_k^p` and
  `sum_{n<p} mu_k^n <= (1 - mu_k^p)/(1 - mu_k)`. Theorem Ω's descent needs every
  non-coincident overlap to have a child, which holds because the sub-tiles
  of each image cover their tile up to finitely many points. In Proposition LC
  claim 5, "the composite fixes `c = 0`" follows directly from the definition of
  the leftmost child (each edge maps the parent's left region end to the
  child's), so Lemma C step 1 is not needed, and the M-adic-centre remark
  (Proposition P″(a)) is not load-bearing. `LeftmostChainCycleStructure` thus
  has no ledger dependency. Corollary LC4's involution maps the leftmost child
  to the leftmost child because it translates the region by `-t`. Corollary
  LC5 uses Lemma Ω1(2) for "terminal-SCC vertices lie in the box", and needs
  each `Z(s)` vertex to have a child, which holds because it is not a
  coincidence. No error found. ·
  `pds-certificate-from-the-box-automaton-2026-10-07.md` §§3–4;
  `p1b-leftmost-chain-periodic-pair-2026-10-05.md` §§3–4, 8a
- 2026-10-08 · Two two-parameter engines agree on class B's wedge `q < p < 2q`:
  `psc.symbolic_cone` (Theorem C) and the line engine generalised to
  `Q[s, d]` (commit `5ee3f0f`, not merged). They were written separately
  but share `psc.symbolic_line`'s primitives: support primitivity, offset-zero
  reachability, and the exact Sturm reads at sample points. Every shared
  vertex count matches. The second engine also showed where the Sturm chains break
  inside a region:
  - along `d^2 ≈ 8s`, where the conjugate pair turns from real to complex;
  - along the irrational ray `d/s = (1 + sqrt 5)/2`, through a leading
    coefficient.

  Rouché (`|c_2| > 1 + |c_1| + |c_0|`) decides PIP there with three sign reads
  and no bracket. ·
  `p1b-symbolic-cone-2026-10-08.md` §4;
  `archive/2026-10-08/class-b-wedge-crosscheck/`


- 2026-10-08 · Reconcile #236/#237 after #241 merged at `33a1b8b`: keep
  its Ω1/Ω/LC grouping and formal-productivity model, retain both independent
  review notes, add separate Meyer/import and per-specimen box-PDS evidence,
  and preserve the open uniform gates. LC's prefix object is a right-infinite
  ray; zero child indices are on the later-starting side. The census completion
  gate now raises on caps and refuted sign/shape or integral replays; 456 long
  offsets remain uncomputed. Source-inventory and compiled Lean audit are
  separate: root `PscVerif.lean` proofs must be inventoried, and a dependency
  at its pinned HEAD with tracked edits must refuse verification. Seven added
  negative cases reproduce these P2 defects on #237 and pass after repair. ·
  [reconciliation and source mapping](proof-ledger-reconciliation-2026-10-08.md);
  `tests/test_proof_bank.py`; `kernel/tests/test_leftmost_chain.mojo`
- 2026-10-08 · LC claim 5 fixes the region end directly by the definition of
  each leftmost child; its prose proof now states this, matching #241's review
  and dependency-free cycle-structure node, without invoking Lemma C. ·
  `p1b-leftmost-chain-periodic-pair-2026-10-05.md`, Proposition LC proof step 5
- 2026-10-08 · Current-head review of the reconciliation found an additional
  dependency gap: hiding untracked files lets an injected Lean source pass at
  the correct HEAD. Pin verification now rejects nonignored untracked files;
  two additional negative controls reproduce the gap before repair, while
  ignored build-cache artifacts remain usable. · `tests/test_proof_bank.py`;
  `tools/make_proof_bank.py`
- 2026-10-08 · The ignored-file review extends dependency refusal beyond
  ordinary Git status: a local Git exclusion can hide an injected Lean source.
  Ignored files are now enumerated separately; source/configuration inputs and
  ignored files outside the declared build-artifact paths refuse verification.
  Four new negative controls cover ignored Lean and cache-adjacent TOML inputs
  in both pin-check modes. The thirteen root/pin negative cases pass. ·
  `tests/test_proof_bank.py`; `tools/make_proof_bank.py`
- 2026-10-08 · Git status alone also hides tracked edits marked
  assume-unchanged or skip-worktree. Dependency verification now compares
  actual tracked bytes, file types and executable modes with HEAD's tree,
  without changing the index. Four negative controls reproduce these flag
  bypasses; all seventeen root/pin cases pass, as do the real nine manifest
  checkouts. This is source/pin verification, not a compiler or proof receipt. ·
  `tests/test_proof_bank.py`; `tools/make_proof_bank.py`

- 2026-10-08 — A fresh pinned Lake build exposed normal ignored outputs outside the initial cache allowance: `.lake/build/ir/**/*.setup.json`, `.lake/build.barrel`, and `.lake/build.barrel.trace`. Permit only those generated paths in addition to the existing caches; dependency regressions now carry these real output shapes while still refusing all source/configuration injections. Local Lean startup required a scratch-only shim mapping its own numeric `/proc/<pid>/exe` lookup to the identical permitted `/proc/self/exe`; no compiler, kernel, or dependency source was changed.
- 2026-10-08 — During integration validation, #236 was independently rebased to `3eb62008d39aa3a531b27980615972e0d5b80a44`. Compare that current head as well: retain its two added vertex-test claim declarations and reconciled-baseline metadata, keep the explicit Meyer import and partial Lean spectral locators, and preserve #241's direct leftmost-child fixed-end proof. No new mathematical premise is discharged. Evidence: `docs/proof-ledger-reconciliation-2026-10-08.md`, `kernel/tests/test_vertex_coincidence.mojo`, and `tests/test_ledger_generation.py`.
- 2026-10-08 — Current-head review reproduced another source-integrity bypass: Git replacement refs make a pinned HEAD and clean status expose an altered tree. Disable replacement objects for every dependency inspection. Two real replacement-commit controls fail before the repair and pass afterward; nineteen root/dependency negative cases now cover the original P2s and follow-up findings. Evidence: PR #237 discussion 4225106073, `tests/test_proof_bank.py`, and `tools/make_proof_bank.py`.
- 2026-10-08 — The root-module repair did not alone make all valid Lean headers visible: `nonrec`, `public`, other pinned declaration modifiers and multiline headers/attributes could omit named proofs. Inventory the complete pinned modifier vocabulary and balanced attributes across line breaks. Six failing-before/passing-after controls require each proof in the source bank and reject its omission from an audit receipt; all twenty-five inventory/dependency negative controls pass. Evidence: PR #237 discussion 4225149030, Lean v4.34.0-rc2 `Parser.Command.declModifiers`, and `tests/test_proof_bank.py`.
- 2026-10-08 — Compact scoped Lean commands can put a theorem after `open ... in` or `set_option ... in`, beyond the supported source-header grammar. Detect every otherwise unaccounted theorem/lemma header and refuse inventory rather than silently omit it. Two additional negative controls reproduce the omission before this guard; twenty-seven inventory/dependency controls now pass. Evidence: `tests/test_proof_bank.py`, `tools/make_proof_bank.py`.
- 2026-10-08 — Private Lean proof names are internally mangled, so direct source-name comparison rejected valid private theorems/lemmas. Audit replay now emits Lean's native `privateToUserName` normalization alongside the unique compiled name and origin module. Reconcile source proofs by module/name while retaining raw declaration/theorem counts; support identical private helper names in distinct modules and refuse ambiguous claim bindings. Reproduced the original missing-name failure and added private theorem/lemma compatibility plus missing-module controls. Evidence: PR #237 discussion 4225196994, `proof/PscVerif/ProofBankAudit.lean`, and `tests/test_proof_bank.py`.
- 2026-10-08 — Final review raced with main's merge of #244 at `d98e027f8f22400fd827fbce8635d3f6a8ea2e6d`. Integrate its class-B cross-check documentation and archived logs byte-for-byte, preserve both independent append-only side findings, and regenerate the source inventory. Its shared-primitives and provenance-versus-proof boundary stays explicit; no PSC/G1/PDS premise changes. Evidence: `docs/proof-ledger-reconciliation-2026-10-08.md`, `archive/2026-10-08/class-b-wedge-crosscheck/README.md`.

2026-10-08 — Current-head cache review: source pins do not attest ignored compiled dependencies. Lean verification now discards caller compiled caches/configuration, clones and byte-checks fresh pinned dependencies, and uses a fixed upstream Mathlib source-hash cache in an empty temporary directory before compiling PSC and replaying its axiom audit. A forged-artifact/metadata and environment-override regression fails against the prior dispatcher; compiler and upstream cache trust remain explicit. No mathematical claim status changes.

2026-10-09 — Current-head compiler-selection review: inherited Elan environment/directory overrides outrank lean-toolchain files. Verification now invokes every Lake command through the explicit checked-in Elan toolchain and refuses mismatched Lean/Lake executable versions before building. Four negative controls reproduce the override/version mechanisms; no mathematical claim status changes.

2026-10-09 — Main advanced to 8d91e48 through #245 during final review. Reconciliation retains its Rouche-first symbolic-cone certificate, Jury fallback and regression, with the changed Mojo test rerun and its actual receipt refreshed. Canonical ledger nodes and Lean sources are unchanged; governed inventories are regenerated on the new main.

2026-10-09 — Current-head review found compiler overrides also affected provisioning. Setup now forces the exact checked-in Elan toolchain, refuses Lean/Lake version mismatches and clears inherited Lean/Lake/cache configuration before cache preparation. Four failing-before/passing-after setup controls cover both overrides and version probes. Development setup grants no formal audit credit; the Lean README routes verification to the isolated complete audit and preserves partial formalization boundaries.
- 2026-10-08 · The line certificate is not class-B specific: on 32 lines of
  Theorem E's classes A (slope 2), C and D it certifies boundary hitting from
  every seed (Theorem L″), and every refusal met was a line outside the
  Pisot class. Class A at slope 1 is different: its seed graph grows linearly
  in `n` (235 → 915 vertices for `n = 3 → 20` at `p = n + 1`), so the
  constant-graph method cannot reach it. Do not rerun it there with a larger
  budget; it needs vertex families indexed by a run position. ·
  `p1b-boundary-hitting-progress-2026-10-08.md` §§3–4
- 2026-10-08 · Two-parameter certificates need three changes from the line
  method, each forced by a concrete failure on class D. (1) Per-entry Sturm
  signs fail: the PIP test's last Sturm entry is the discriminant, which
  changes sign on a parabolic region `b ≲ √(2a)` along an edge. Use instead
  `χ(−1), χ(1), χ(2) < 0`, which is equivalent to Pisot when `|det M| = 2`.
  (2) Sturm–Tarski entries for realness signs change sign along irrational
  rays (slopes `2√2`, `(3 ± √17)/2`), which no rational split avoids. Read
  `sign h(β)` from a nonvanishing norm `det h(M)` plus one sample point. (3)
  Coefficient positivity alone misses forms like `a² − ab + b²`, so add a
  Pólya multiplier. Separately, a whole class-D cone cannot be one wedge,
  because a run-position bound changes regime along `3r = 4q`. Split it at
  the Farey directions `(1,1), (3,4), (2,3), (1,2)`. The same norm reading
  also helps lines that lie beside such a ray. A boundary line on
  `3r − 4q = −9` has threshold 196 by Sturm entries (about 5 h of exact
  finite part) but 4 by norm. Certify wedge edges in norm mode. ·
  `p1b-boundary-hitting-progress-2026-10-08.md` §4b

2026-10-09 — Isolated #247's parameter-algebra refactor (`a3f1b15`) against
#246's pinned pre-refactoring head (`e068c4c`). Both earlier engines inherited
noncanonical `t`-polynomial keys for trailing zero terms; the shared module's
key contract now strips that padding, with a failing-before regression.
Independent monomial evaluation, specialized Euclidean division, denominator
boundaries and three killed coordinate-reversal controls guard the conversion
`(s1, s2) = (b, a)`. Direct replay agrees on the asymmetric 74-vertex class-B
graph (including edges and hitting decisions) and the 105-vertex class-D wedge
(corner `(1, 0)`, 1818 sign reads). This records computational preservation;
#246's separate mathematical review and Corollary W1 acceptance boundary are
unchanged. Evidence: `kernel/tests/test_param_poly.mojo`,
`kernel/tests/test_symbolic_cone.mojo`, `kernel/tests/test_symbolic_line.mojo`,
and the scoped review on PR #247.


2026-10-10 — PR #250 Python-oracle matrix unrolling preserves the exact
integer map: each output is the same three products in the same order;
81 matrix-unit pairs and asymmetric signed, zero/identity, 256-bit boundary,
rational and seeded mixed-entry regressions guard indexing and nonmutation.
The pinned original full module and revised module differ in AST only at
`mul`; all 4,554 ordered corpus entries agree at warm-up and every timed run.
Seven alternating full-corpus pairs on Python 3.12.14 / AMD EPYC 9V74,
one CPU affinity, give median 2.6361 s before and 1.7996 s after (31.73%
elapsed reduction on this shared host). The original ~7.9/~4.8 s and 40%
claim lacks preserved context and is not independently reproduced; historical
2024-05-18 dates and broad polynomial optimization claims from `.jules/bolt.md`
are unverified for this experiment. Remove that competing log; no polynomial
algorithm changes or new mathematical claims are made. Evidence:
`tests/test_pip_matrix_mul.py`, `oracles/python/pip_mul_benchmark.py`
(replay from repository root with Python and the pinned git history), and
`evidence/pip-mul-2026-10-10/benchmark.json` (machine context, raw wall/CPU
samples, source/replay digests and ordered-corpus digest).

2026-10-10 — PR #250 replay correction: fresh review found that Python `-O`
stripped `assert` provenance guards. Replace them with explicit exceptions;
optimized-mode negative controls reject unrelated source drift and a corrupt
matrix kernel without emitting a report. The first `benchmark.json` remains
verbatim and names its original replay digest; the corrected replay under
`python -O` is separately preserved as `benchmark-guards-r2.json`, with its
new replay digest and optimization level. Its seven-pair medians are 2.5266 s
before / 1.7929 s after (29.04% reduction); performance is host/run-dependent,
not a fixed 40% promise. Pin both recorded outputs in the packet's
`SHA256SUMS`, as required by the recorded-data integrity guard. Evidence:
`tests/test_pip_mul_benchmark_guards.py`,
`oracles/python/pip_mul_benchmark.py`,
`evidence/pip-mul-2026-10-10/benchmark-guards-r2.json`.

2026-10-10 — PR #250 CI replay-test correction: Actions uses a shallow
checkout, so negative-control tests must not request the pinned historical
module through git. Stub the baseline read with the local source, then inject
an unrelated AST node or a zero matrix kernel; both optimized-mode refusal
paths remain exercised without history. The actual benchmark intentionally
requires the pinned baseline history and continues to fail if it is absent.
Evidence: `tests/test_pip_mul_benchmark_guards.py` and failed Actions job
`114294069121` (515 other tests passed; two history-dependent controls failed).

- 2026-10-12 · governance: independent human review is a final validation gate,
  not a research-progress gate. `human review pending` is non-blocking
  validation debt: repository proof development, provisional dependency use,
  and closure construction continue; truthful status labels remain mandatory,
  and the assembled closure chain receives independent review afterward.
  Machine source: `claim_governance.toml [review_policy]`; synchronized human
  surfaces: `README.md`, `AGENTS.md`, `docs/README.md`,
  `docs/research-roadmap-2026-09-21.md`, and
  `docs/verification-architecture.md`.

2026-10-13 — Nakaishi arXiv:2401.07771v1 §13 Proposition 5 equates first simultaneous C×C entry with first second-coordinate C entry along N_i, despite a positive-measure early second-coordinate-only event at N_0; the measure partition used against Proposition 4 is unproved as written. This is a source-audit objection, not a PSC counterexample or final refutation. The paper's mixing / special-cylinder / Garsia separation mechanisms remain research leads for exact occurrence-compatible #139 hitting, contingent on repaired conditioning and non-unit adelic transfer; no theorem import or status promotion. Evidence: `docs/nakaishi-2024-first-entry-audit-2026-10-13.md`, arXiv:2401.07771v1 §§12–13, eqs. (24), (29), Proposition 5.

2026-10-13 — PR #258 validation repair: all four failing jobs (python-tests,
source-provenance, lean-proofs, exact-kernels) refused a stale proof-bank input
digest after the review-policy edit. The Lean job stopped before compilation;
exact equivalence, Mojo regressions and census checks passed. Regeneration changes
only the claim_governance.toml digest, preserving claim statuses, dependency edges
and named Lean proofs. Preserve both append-only entries when merging main.
Evidence: Actions runs `38294266656`, `38294266627`,
`proof/proof-bank.json`, `tests/test_review_policy.py`.

2026-10-14 — Ω/G1 continuation: complete-box offset-zero reachability,
all-potential-overlap offset-zero reachability and cycle boundary hitting
are equivalent by Ω1 finite descent. Their direct G1 sufficiency uses
Proposition 4, without SC_all, leftmost-cycle exclusion or spectral imports.
Derived all-level symbolic bound: `2 L^(K+2)`, with `K` the maximum
all-seed first-half-coincidence depth; box recurrent depth cannot replace
it. This assembles existing implications and does not discharge universal
hitting or promote G1/PSC. Human review remains non-blocking validation
debt. Evidence: `docs/bpa-termination-by-overlap-depth-2026-10-02.md` §7;
`docs/research-roadmap-2026-09-21.md`, October 14 synchronization.

2026-10-14 — Exact class-D residual cover: below `r=q-1`, each
determinant-two branch is a complete unimodular quadrant. For `p=q+s`,
`a=q-r-2`, `b=3r-2q+2s+2` are nonnegative exactly on the residual PIP
region; `chi(-1)=-b-1`. The infinite `b=0` edge is the nearest Pisot
boundary and cannot be omitted from a core certificate. This is parameter
coverage, not a hitting certificate; no sampled grid or class-level closure
is claimed. Evidence: `docs/p1b-boundary-hitting-progress-2026-10-08.md`
§4d; updated `docs/proof-ladder.md` and live roadmap §12.

2026-10-14 — **Correction/refinement of 2026-10-13 Nakaishi source audit (do not delete the earlier entry).** The exact §12/§13 measure identity is `sum_{k=1}^j m(tau2(x,omega)=N_k on Z) = s_j - m(E0) + m(E0 intersect H_j)` with `E0 = {omega in Z: T^N0 omega in C}`, `H_j = union_{k=1}^j {omega in Z: T^Nk omega in C}`. Since `m(E0)=alpha^(-L)m(Z)>0` and joint recurrence on the paper's selected fibre gives `m(E0 intersect H_j) -> m(E0)`, the purported contradiction with Proposition 4 reduces to an identity; no proof of universal tiling/PDS follows from this step. Stop direct import of the weak-mixing-to-cancellation step; independent algebraic control of *early-only then joint* returns is the missing repair. This does not refute PSC or disqualify other source lemmas. Evidence: `docs/nakaishi-2024-first-entry-audit-2026-10-13.md` section 'Exact corrected stopping-time partition (2026-10-14 continuation)', arXiv:2401.07771v1 §§12–13, equations (23)–(25),(29), Propositions 4–5.

2026-10-14 — Mixing-SFT negative control and Theorem 3 transfer gate: reconciled the distinct original #261 countercalibration with main's corrected stopping-time partition. In the primitive full two-shift with C=[11], Z=[1], x=0(110)^infinity, the exact conditional H_j masses are 1/4, 7/16, 37/64 for j=1,2,3 while the defective early-subtracted formula gives 0,1/8,7/32; all 4,32,256 finite tails were independently recounted. Under actual source hypotheses the intersection term tends to m(E0), and conditioning on Z minus E0 changes both limits equally. A valid replacement via source Theorem 3 needs (i) positive-measure algebraic nonvanishing support, (ii) O_(d+1) shrinking-scale membership at the same joint times, and for PSC #139 (iii) a realized occurrence-labelled affine target witness. No such bridges are proved; the full-shift control is not a Pisot-substitution counterexample and general PSC stays open. Evidence: docs/nakaishi-2024-first-entry-audit-2026-10-13.md section 'Additional independent calibration and repair criterion', arXiv:2401.07771v1 §§8–13, Definition 9, Theorem 3, Proposition 5; original pre-reconciliation PR #261 preserved at archive/pr261-before-main-reconciliation-2026-10-14.

2026-10-14 — Nakaishi Theorem 3 radius/source mismatch and exact-diagonal salvage. In arXiv:2401.07771v1 PDF p.16 Definition 9, the Archimedean radius of O_(d+1) contains c^(1/d), while the proof (p.17 Eq.16 and p.18) requires c^(1/(n−1)), c=(1−alpha^(−1))/M in (0,1). At times d>=n the printed tube is strictly larger; O_1 has undefined exponent. No direct import of Theorem 3 as printed. Corrected-tube/zero-distance pointwise use is conditional on the source's Garsia and tail estimates, and yields the integral certificate sum_(k<d) M^k(pi(p_k)−pi(q_k))=w from a *synchronized exact-diagonal* pair by irreducible spectral injectivity. This yields unscaled ancestor-prefix equality, not automatically #139's M^d w_PSC equality; the special cylinder enforces same ancestor, and exact Fibonacci/Tribonacci fixtures guard scaling and word order. Scale-matched shrinking-target limsup lies in the exact diagonal; weak mixing alone cannot supply infinitely many such hits off it. The open bridge is a realized occurrence-labelled affine-offset transport (or an independent proof avoiding Nakaishi). Source/evidence: docs/nakaishi-2024-first-entry-audit-2026-10-13.md, section 'Theorem 3 radius and pointwise address audit (2026-10-14 continuation)', arXiv:2401.07771v1 §§9–13, Definition 8–9, Theorem 3, Eq.16; docs/p1b-adelic-prefix-difference-cylinder-2026-09-21.md. No universal claim promotion.

2026-10-14 — Nakaishi reverse-address affine transport: in the repo's forward child-offset convention, reversing a legal source depth-d ancestry gives u_d=M^d u−W_d, W_d=sum_(k<d) M^k(pi(p_k)−pi(q_k)); exact source polynomial cancellation W_d=w_src is not the fixed-PSC boundary hit unless w_src=M^d w_PSC and the ordered occurrence chain is actually realized. For the genuine non-unit PIP substitution a->aaab, b->ab (M=[[3,1],[1,1]], charpoly X^2−4X+2, det=2), legal source SFT pairs with one second-a prefix at level d−1 and identical empty-prefix tails from d onward lie on the exact full-adelic diagonal and synchronously revisit the special cylinder for every t>=d, yet their fixed displacement w_src=M^(d−1)e_a is outside M^t Z^2 for every t>=d (M^(-1)e_a=(1/2,−1/2)). This rules out arbitrary source-diagonal-to-integral-PSC-offset transport, NOT a transport lemma under extra realized tiling/overlap conditions or PSC itself. Needed next: a geometric source-to-overlap realization bridge that forces the correct M-adic residue and *prescribed* fixed offset, plus legal occurrence/endpoint replay. Evidence: docs/nakaishi-2024-first-entry-audit-2026-10-13.md 'Exact reverse-address affine transport and a non-unit obstruction'; docs/p1b-adelic-prefix-difference-cylinder-2026-09-21.md §7 control 5; arXiv:2401.07771v1 §§3,6,9–10. All universal PSC/G1/#84/#138/#139 claims remain OPEN.

2026-10-12 — Mercat–Akiyama (arXiv:1810.03500v1) provides a unit-Pisot interior-language/PDS equivalence and effective automata construction (Thms 3.3/5.12, Cor. 5.14), plus already-proved ordered families and an everywhere-directive S-adic positive example. A zero-language automaton (Thm 5.21) does not extend the spectral equivalence to non-units. Redirect prospective #139 connection to a unit-only occurrence-preserving calibration before any adelic extension; no new PSC or PDS claim. Gate: `docs/mercat-akiyama-interior-language-gate-2026-10-12.md`.

2026-10-14 — PR #254 integration after #253: preserve all current-main ledger
entries and both distinct salvage results. Clarify that the conditional K2
argument counts child occurrences with multiplicity and retains raw-pair
orientation signs; for complex conjugates its dominant real subspace is a
plane. The finite-closure hypothesis remains open and the predecessor
contraction remains retired. Regenerate the proof inventory without changing
claim statuses or named Lean proofs. Evidence:
`docs/k2-load-bearing-scc-salvage-2026-10-11.md`,
`tests/test_defect_intertwiner.py`, `tests/test_boxwalk_radius_probe_oracle.py`.

2026-10-15 — Nakaishi-to-PSC realized-ancestry shortcut refuted in a seed-patch overlap (stronger than the previous SFT-only negative control). For sigma(a)=aaab, sigma(b)=ab, beta=2+sqrt(2), lengths ell=(1,sqrt(2)-1), the initial ab/ba swapped patches contain an interior (a,a,e_b) overlap S. The ordered child pair (top second a, bottom first a) maps S to itself exactly because M e_b-e_a=e_b, so it is a realizable recurrent nonzero-offset path of arbitrary duration. Along r repetitions W_r=sum_(k<r) M^k e_a=(M^r-I)e_b and W_r is outside M^r Z^2 since e_b is outside M Z^2 by parity. Yet S is productive: top third a / bottom first a maps it to T=(a,a,-e_a+e_b), and top first a / bottom third a maps T to coincidence (a,a,0); all overlap interiors are exact from 0<sqrt(2)-1<1. This *does not* exhibit a closed bad SCC or refute PSC. A proof must use the all-children, child-closed nonproductive hypothesis (and the exact orientation/offset) rather than realization plus an arbitrarily chosen recurrent path. Existing M-adic valuation-ascent failures and affine-pump negative controls remain in force; this one specifically audits the Nakaishi realization-transfer shortcut. Evidence: docs/nakaishi-2024-first-entry-audit-2026-10-13.md (2026-10-15 realized loop); docs/p1b-adelic-prefix-difference-cylinder-2026-09-21.md negative control 6; docs/research-roadmap-2026-09-21.md live P1b boundary.

2026-10-15 — Infinite ternary non-unit PIP good-edge family: for every k>=3 and 2<=h<=k, sigma(a)=a^k b c^h, sigma(b)=ab, sigma(c)=a has M=[[k,1,1],[1,1,0],[h,0,0]], det=-h and irreducible Pisot cubic X^3-(k+1)X^2+(k-1-h)X+h (root brackets (-1,0),(0,1),(k,k+2), with k+1 not a root). The actual swap-seed overlap S=(a,a,e_b) self-loops under top second a/bottom first a, giving W_t=(M^t-I)e_b outside M^t Z^3 for every t>=2 because M^-1 e_b=e_b-e_c but M^-2 e_b is nonintegral. Yet a DIFFERENT labelled child pair (top first c, bottom last a) reaches (c,a,0) at depth one and the common first a/a child reaches tile coincidence (a,a,0) at depth two, uniformly in both parameters. This is a scoped one-vertex constructive family theorem plus an infinite bad-path/good-exit calibration, not a closed nonproductive SCC, not universal BH/PDS and not a novelty claim for general pump failures. Scratch exact SymPy matrix/root-sign calibration passed at (k,h)=(3,2),(4,2),(4,3),(6,5),(8,8), with 2<=t<10 residue checks; the full family follows the displayed symbolic proof. Larger k/h exceed the audited Mojo cubic screen's length-six input precondition and must not be sent through it unchanged. Evidence: docs/nakaishi-2024-first-entry-audit-2026-10-13.md (infinite ternary family); docs/p1b-adelic-prefix-difference-cylinder-2026-09-21.md negative control 7; live P1b roadmap. #139/#84/#138/G1/PSC remain open.

2026-10-16 — Correction to 2026-10-15 ternary good-exit family: The local exact one-vertex self-loop / two-step good-exit theorem remains valid, but **the entire family is already PDS by prior art**. All substitutions a->a^k b c^h, b->ab, c->a (k>=3, 2<=h<=k) begin with a and have distinct terminal letters c,b,a. Word reversal is therefore injective on initial letters and constant on final letters; primitivity/irreducible Pisot and nonperiodicity transfer. Barge, DCDS-A 36 (2016), Theorem 3.13 (arXiv:1403.7826) yields flow PDS with no unit restriction, and mirror conjugacy preserves it. For the substitutive Z-action the *existing* imported Sirvent–Solomyak 2002 Corollary 5.2 supplies flow-to-symbolic transfer on irreducible Pisot substitutions. This prior-art route is already governed by BargeClassFlowPDS and BargeClassSymbolicPDS and tested by psc.barge_class. The October 15 result is a nonresolving-selected-path vs productive-alternative-child calibration, NOT novel family PSC/PDS coverage; no universal #139 or depth bound follows. Do not spend the next cycle trying to close PDS for this mirror-Barge family; move to non-Barge residual classes. A new exact Mojo test checks the direct mirror-class witness for (k,h)=(3,2) and (6,5), without screening the latter's oversized image through the cubic legacy classifier. Evidence: docs/nakaishi-2024-first-entry-audit-2026-10-13.md October 16 correction, docs/sadic-transfer-literature-gate-2026-10-11.md §§2–3, kernel/tests/test_barge_class.mojo. Append-only correction; retain 2026-10-15 research record; general PSC/#84/#138/#139 remain OPEN.

2026-10-16 — **Audit-priority attainment checkpoint.** For the box-walk/extremal audit (#253), exact `R*(3,4)` and extremizer structure remain **not obtained** (bounded depth-nine, complex-secondary `L=3` aligned-cut negative control only). For the K2 salvage (#254), finite reachable closure / bounded-K2 substitute / a closure-free truncation theorem remain **not obtained**; the load-bearing SCC spectral conclusion is conditional. For the matched-origin/path-lifting audit (#269), exact target semantics and finite occurrence-aware target-packet Mojo receipts already exist, but a complete sound lift/closure/coverage theorem for the proposed box-walk and universal productive SCCs is **not obtained**; finite diagnostic progress is partial. New PR #270 supplies a distinct *single-vertex* uniform two-parameter family good exit, not all-children closure. These are degrees of **the stated mathematical priorities**, not of audit-document merge completion; no PSC/G1/#84/#138/#139 status changes. Evidence: `docs/audit-priority-attainment-register-2026-10-16.md` (priority quotations, scoped attainment, blockers, next receipts).

2026-10-16 — Class-D Barge power/rotation stop theorem: for every p,q,r>=0, the substitution x->x y^p c, c->c y^q x, y->c y^r c has first-letter map f=(x,c,c) with f^n=f for all n>=1, and last-letter map g=(c,x,c), g^n=(c,x,c) for odd n and (x,c,x) for even n. All powers have two distinct first letters (x,c), two distinct last letters (c,x or x,c), and noninjectivity at both ends; thus no power belongs to Barge's initial-injective/final-constant class or its mirror. Every power has zero common-prefix AND common-suffix length, so the repository's allowed maximal common-word rotations cannot change this. The negative result is uniform across class-D determinant-two PIP residual quadrants, including both pending b=0 boundaries and b>0 interiors; it rules out only this imported theorem route, not arbitrary conjugacies, PSC, #139, or the pending class-D certificates of PRs #263/#266. The proof is exact endpoint algebra, with a new canonical Mojo regression on sample powers 1..3, not a depth-limited claim. Contrast PR #271's already-PDS direct mirror-Barge ternary family. Evidence: docs/p1b-class-d-barge-power-rotation-stop-2026-10-16.md, kernel/tests/test_barge_class.mojo, docs/sadic-transfer-literature-gate-2026-10-11.md. Next: finish occurrence-labelled boundary coverage rather than repeat Barge witness searches.

2026-10-16 — Class-D certificate reconciliation (PRs #263/#266): integrated the *distinct* b=0 evidence contracts without overwriting sealed packets or later main research. PR #263's complete occurrence-aware directed-support templates certify (as scoped execution-backed candidates) the minus boundary p=3a+5,q=3a+6,r=2a+4 for a>=4, 145 vertices/781 edges/max offset-zero depth 4 and finite a=0..3, and the plus boundary p=3a+3,q=3a+2,r=2a for a>=7, 718 vertices/4326 edges/max depth 6 and finite a=0..6. PR #266's independent 145-row upper-cover/selected-occurrence spine handles the minus line already from a>=2: 6 offset-zero targets, 139 affine whole-image selected child paths, exact rank descent <=4, 18779 exhaustively classified symbolic child candidates. Full directed support differs at a=2 (779 edges) from a>=3 (781 edges), so it must NOT be treated as a constant graph from a=2. Reconciliation preserved both sources/evidence as originally sealed; verified independent spine's 145 labels, ranks and 139 selected child edges against full support at a>=4, plus independent exact integer replay of all 139 chosen occurrences at a=2,3,4,8,12 (695 checks, zero discrepancies). The exact residual PIP parameter inversion is s=p-q=±1, d=q-r>=2, a=d-2>=0,b=r-2d+2s+2>=0; the two boundary lines cover b=0 only. Previously certified W1 handles r>=q-1. **Both b>=1 quadrants remain OPEN and neither PR proves full class-D PDS/G1 or general PSC**. Integration-head Mojo, provenance, policy and generated proof-bank checks still need completion; earlier green PR263 receipts and failed historical PR266 CI are not equivalent to a green integrated head. Evidence: docs/p1b-boundary-hitting-progress-2026-10-08.md §§4e–4m; evidence/class-d-minus-template-2026-10-14/, class-d-plus-template-2026-10-14/, class-d-target-spine-2026-10-14/; tests/test_class_d_certificate_agreement.py; original #263/#266 branches. No claim status promotion.

2026-10-16 — **Positive-b literal-spine-transfer no-go.** On the minus class-D residual, increasing the positive-b parameter by one changes the incidence matrix by the rank-one integer update e_y(1,1,1). For an offset w, the child under an unchanged occurrence pair therefore changes by (sum w) e_y unless the chosen prefix occurrences themselves move with b. The sealed minus b=0 145-row target-aware spine contains the nonzero-rank state (c,y,−2,4,−3) choosing FIRST/FIRST indices on both sides. Since sum w=−1 and both prefixes remain zero, its selected child shifts by −b e_y at b>0 and cannot remain the same fixed target. This is an all-b *algebraic failure of that literal edge transport*, not a claim that the state is geometrically reachable on every interior member or that BH fails there. Thus 139 affine a-only edges must not be relabeled a two-parameter theorem; a valid interior proof must track b-sensitive occurrence indices and provide all-child cover and descending paths. Evidence: docs/p1b-boundary-hitting-progress-2026-10-08.md §4m and tests/test_class_d_certificate_agreement.py. Both b>=1 quadrants remain OPEN.

2026-10-16 — Reconciled #267/#275 as alternative integer-Horner rational-root optimizations, with canonical BigZ Mojo, exact Python subclass fallback, deterministic equivalence and paired benchmarks against main@f6e181d. Python cubic root checks measured 3.29× (not a reproduced universal sixfold claim); full screen control 1.01×. The original Mojo signed abs(Int.MIN) skips divisors and gives a false negative for [-2^63,1]; unsigned magnitude/quotient bounds now avoid this and d*d overflow, with a direct witness regression. The 2024 dates and broad speed claims in both proposed .jules/bolt.md files are unverified and are not imported. Tooling lesson: exclude disposable scratch scripts but retain intentional reproducible benchmarks; no parallel ledger. Evidence: docs/rational-root-optimization-2026-10-16.md, tests/test_rational_root.py, kernel/tests/test_rational_root.mojo, evidence/rational-root-2026-10-16/.

2026-10-16 — Consolidation validation also reproduced main@f6e181d's unrelated class-D agreement-test failure: full_oracle.report() emits tuple vertices but the stored JSON loads list vertices. Normalize only the test's generated report through JSON before exact equality; the oracle, certificate bytes and mathematical assertions are unchanged. The same main had one missing generated proof-bank opening from #276; tools/make_proof_bank.py restores it. Evidence: tests/test_class_d_certificate_agreement.py and regenerated docs/proof-bank.md/proof/proof-bank.json.

2026-10-16 — Correction to the initial #267/#275 consolidation above: #278 review found immediate complementary-divisor visits can regress high-degree small-root inputs (x-2)(x^(n-1)-2520) by creating huge intermediates at ±5040 before reaching root 2. Retain ascending Python divisors; canonical Mojo defers complements until all smaller divisors. Revised degree-5,000 Python / degree-128 Mojo controls and paired measurements are in evidence/rational-root-2026-10-16-r2/; the original evidence packet is preserved but superseded. The selected Python cubic-grid gain is 2.61×, full-screen control 0.96× (unchanged code/noise); the initial 48.84× large-root speed claim is withdrawn for this selection. The final Int.MIN test uses [-2^63,2^63-1,1], root 1, to avoid a multi-billion-step full divisor search. Evidence: docs/rational-root-optimization-2026-10-16.md and the revised regression/benchmark programs.

2026-10-19 — **Project progression acceptance convention.** For continued PSC
proof development, a result that is mechanically sufficient at its exact
recorded scope (proof/certificate complete, hypotheses preserved, required
exact replay/CI receipts present) is implicitly project-approved and may be
load-bearing without waiting for a separate human-review event. This is an
operational interpretation of the existing non-blocking review policy, not a
claim that independent human review occurred. Keep finite-domain, conditional,
family-scoped and universal quantifiers unchanged; independent human review
remains final validation. Evidence/status surfaces: `AGENTS.md`, `README.md`,
`docs/README.md`, live roadmap, proof ladder and claim/source map.

2026-10-19 — **Issue #9 closure clarification.** Issue #9 was closed
`completed` on 2026-10-07, but its thread contains no theorem-bearing closure
argument and its preceding canonical notes explicitly left C4/Part (b) open.
Interpret the closure as completion/routing of that research track, not proof
of C4. The surviving obligations are word-level: occurrence/address-compatible
realizability, ordered hub-residual words across actual interior children, and
alignment/coverage strong enough to force the good edge. Algebraic quotient
compatibility, a projected zero, or one replayable path is insufficient. Keep
G1 extraction separate: C4 is about a supplied finite strict SCC; G1 is the
separate global finiteness/extraction problem. Canonical locations:
`docs/c4-good-edge-system-bridge.md`,
`docs/target-aware-bpa-diagnostic-2026-10-02.md`, successor #84/#138/#139.

2026-10-19 — **Post-#277 class-D status correction.** PR #277 merged the
distinct class-D `b=0` certificate systems and their occurrence-agreement
checks. Both infinite boundary lines are therefore available as scoped,
mechanically certified inputs for project progression. The exact residual
class-D target is the two positive-`b` interiors
`s=±1, a>=0, b>=1`. Do not call these determinant-two domains "unimodular
parameter quadrants"; use **integral affine parameter quadrants**. The recorded
rank-one update refutes literal transport of the sealed `b=0` occurrence
spine into `b>0`, so the next certificate must be genuinely two-parameter.
General #139/#84/G1/PSC remain open. Evidence: merged PR #277,
`docs/p1b-boundary-hitting-progress-2026-10-08.md` §§4e–4m,
`tests/test_class_d_certificate_agreement.py`.

2026-10-19 — **PR #283 executed refusal audit.** With available Mojo 1.1.0 (8189361e), both complete positive-b drivers refuse their first integer-affine run fit (plus -808/-1408/-1007; minus 811/1412). After explicit-copy compile repairs, the sealed-cover checkers refuse at minus row 1 and plus row 0 on auxiliary polynomials that change sign on every shifted quadrant; both rows nevertheless have positive geometric margins by the exact Perron identity beta(d-2)=2D+2s/beta. No escaped child was reached, so no carrier enlargement is justified. Plus row 12 changes actual realness along b=a versus b=10a, ruling out its classification by a fixed real subcover on a single quadrant. Preserve caps/exact arithmetic and the literal-spine negative control; proceed by clipping/chambers or conditional upper-cover arguments, not larger corner guesses. Pinned pixi environment could not be installed; GitHub jobs observed queued. Evidence: docs/p1b-class-d-positive-b-wedge-2026-10-19.md section 10; evidence/class-d-positive-b-audit-2026-10-19/; kernel/tests/test_class_d_positive_b_obstructions.mojo. No claim promotion or merge-as-proved.

2026-10-19 — **PR #283 base validation findings.** The audit found unchanged-base claim-governance status-anchor drift (docs/proof-ladder.md:17, DensityToPDSBridge), stale proof-bank.json, and malformed/trailing manuscript content rejected at line 1357. These are distinct from positive-b mathematical refusals; generated ledger/math catalogue, vendoring and Markdown checks passed. Evidence: docs/p1b-class-d-positive-b-wedge-2026-10-19.md section 10 and evidence/class-d-positive-b-audit-2026-10-19/run-context.json. No gate waived.

2026-10-19 — **PR #290 recurrent-contract correction.** Unrestricted cyclic-carrier inclusion is false, but both independently replayed 56-specimen swap-seed grids have no escaped recurrent labels (127 or 129 recurrent vertices). Genuine formal U/Ubar/V/Vbar cycles do not by themselves establish seed reachability. Replace carrier-only rejection by exact typed classification, explicit exceptional exits and replayable unexplained labels; distinguish the noncarrier zero targets (x,x,0) coincidence versus (c,x,0) noncoincidence/BH target. A six-edge affine control recovers v=2u+7 and v<=u on ONE parameter pair; exact guard rows 0+5 give -7-u<0. This refutes that walk, not CycleSum-. Canonical Mojo plus independent Python receipts and unchanged-base governance/manuscript blockers: `evidence/class-d-minus-reduction-repair-2026-10-19/`; derivation and narrowed literature decision: `docs/p1b-class-d-minus-recurrent-carrier-2026-10-19.md` §§9–11 and `docs/class-d-minus-cycle-literature-gate-2026-10-19.md`. CycleSum-, universal #139/#84 and PSC stay open.

2026-10-19 — **PR #290 unbounded shared-guard family and baseline repairs.** The documented six-edge k=2 negative control extends to sums (-k,k-1,-k,k-1,-k,k) for every integer k>=2. Exact symbolic occurrence guards 0+5 cancel k and v to -7-u; for every even k=2t each edge separately has an integral witness, so edgewise parameter reselection creates artificial cycles with unbounded sums. This excludes one itinerary family and any shared-valuation walk containing its contradictory guard pair, not every higher-sum cycle. CycleSum-, universal #139 and PSC stay open. The earlier manuscript failure was two identical 183,857-byte tail injections into A1-prime expressions; a hash-recorded reconstruction preserves all unique text. Fixed status vocabulary, test syntax and contract; registered the existing two-obstruction assembly with both universal premises still open. Canonical symbolic Mojo receipts, independent finite calibrations, TLA+ models and reconstruction: `evidence/class-d-minus-continuation-2026-10-19/`; proof and scope: recurrent research note section 12. Pinned pixi replay still blocked by package tunnel failure; no validation gate waived.

2026-10-19 — **Seed qualification is essential to CycleSum-.** Cyclic scalar reconstruction forces m_n=2s_(n-1)+eta_(n-1) and x_n=2s_(n-2)+eta_(n-2)+delta_x,(n-1). Applying it to the LAST/RUN, RUN/LAST two-cycle yields U_k=(y,c,-2k,4k,-3k) and its mirror. On a=2k-1,b=1, every integer k>=2 gives one shared-parameter legal occurrence cycle with strict real interior geometry and |sum|=k; canonical symbolic Mojo proves -1/2<t<0 without a parameter cut. Thus shared guards plus realness cannot exclude all higher-sum formal cycles. Complete independent Mojo/Python seed graphs at k=2,3,8 have 139 states and omit both vertices; this is finite nonmembership, not uniform seed exclusion. Redirect the universal proof to a seed-preserved constraint or an address/predecessor obstruction. Keep the conditional 1971-state result, universal #139 and PSC unchanged. Evidence: `evidence/class-d-minus-high-sum-control-2026-10-19/`; derivation, qualifier definitions and stop/redirect: recurrent note section 13 and the appended literature gate.

2026-10-20 UTC — **Uniform minus seed carrier discharges the seed-qualified CycleSum premise.** The correlated Perron region 0<X,Y<1, 10X>7Y, 10-10X>3Y follows from beta*X=2a+4-2/beta and beta*(1-X)=b+2+X+2/beta. Canonical exact Mojo proves all real swap seeds and all real occurrence children stay in the sealed 145-label carrier throughout a>=2,b>=1: 9 seeds included, 3 nonreal; 12,255 child candidates partition into 1,218 carrier, 9,034 geometry exclusions and 2,003 guard exclusions. No child sum premise or parameter cap is assumed. Independent Fraction vertex enumeration agrees. This proves seed-qualified CycleSum and scoped minus BH via the existing ranked descent; unrestricted formal-cycle RC remains false. The coarse box leaves 148 apparent child escapes/19 labels and a seed obligation; direct norm-sign search on the strengthened margins refuses on an auxiliary polynomial, so exact Perron identities supply the region instead. Coarse-box and deleted-target mutations refuse. Universal #139/#84/PSC remain open; pinned CI and independent human review remain pending. Derivation and receipts: recurrent research note §14; `evidence/class-d-minus-seed-cover-2026-10-20/`.

2026-10-20 UTC — **Issue #139: entire minus class-D boundary hitting.** The omitted a=0,1 strips are exact lines (p,q,r)=(n+6,n+7,n+5) and (n+9,n+10,n+7), n=b-1>=0. Locked-compiler certificates give thresholds 42/72, 140/137 symbolic vertices, all 42/72 finite-prefix members PIP and hitting, and exact graph agreement at threshold and threshold+5. The native four-component aggregate replays b=0, both strips, the uniform core carrier, rank descent and conditional geometry. Combined with the existing r>=q-1 wedges, this covers all PIP minus class D. The installed minimal Mojo 1.1.0.dev2026090805 compiler/std/runtime were hash-checked against the lock-matched archive; the seed-carrier regression also passes there. Fixed five inherited copy/type errors in the selected-spine source without changing formulas. Full Pixi/CI and independent human review remain pending. Plus components are completed separately in #293; universal #139/#84/PSC remain open. Evidence and current next obligations: `docs/p1b-minus-boundary-strips-2026-10-20.md`; `evidence/issue139-minus-strips-2026-10-20/`.

2026-10-19 — **Post-#289 chamber execution.** The merged complete driver passes low wedge 0 and then refuses at low wedge 1 on an auxiliary polynomial with opposite signs along u=v and u=4v; the actual query -4-(5+2u+2v)beta-(3u+4v)beta² is strictly negative. The high wedge's first query factors as (beta-2)((u+2)beta+2)>0. Exact coefficient fallbacks repair these reader failures without changing the lattice cover, caps or child relation. All six explicit interface lines and five low cores have local receipts; full boundary/high outcomes and source variants are in the execution manifest. Mojo 1.1.0 was used after locked provisioning failed; original CI remains queued. No carrier extension or family/universal promotion is inferred. Evidence: docs/p1b-class-d-chamber-execution-2026-10-19.md; evidence/class-d-chamber-execution-2026-10-19/.

2026-10-19 — **Chamber audit governance reconciliation.** Base main also lacked a contract declaration in test_symbolic_line_empty_blocks.mojo and used an unrecognized imported-bridge label in proof-ladder.md. Add the declaration after its assertions and use the existing [IMPORTED theorem] vocabulary; neither changes mathematical status. Regenerate the stale proof inventory. The unchanged manuscript source still fails at line 1357 and receives no waived integrity credit. Evidence: the chamber audit provenance log and final validation manifest.

2026-10-19 — **Inherited class-D line pin drift confirmed.** The full symbolic-line regression expects q0=18 for D (n+1,n,n+3), but untouched main@85fafd3 and the chamber repair both compute q0=21 (97 vertices, 20 finite PIP members, one non-PIP). This is a reproducible base mismatch, not a new coefficient-fallback failure. Preserve the pin and report the red regression pending a separately justified reconciliation; no missing contract receipt is credited. Evidence: evidence/class-d-chamber-execution-2026-10-19/base-class-d-pin.log and symbolic-line-regression.log.

2026-10-19 — **Concurrent frontier reconciliation during chamber execution.** Preserve main@c0c5f9d (PR #292 documentation). Issue #139 / open PR #290 now use uniform recurrent-carrier inclusion RC- as the sufficient minus obligation; full child closure is stronger and is not asserted necessary. Open PR #291 owns the Mojo integer-squeeze certificate. The chamber execution contribution stays on the plus closure route and does not duplicate either active investigation. No new uniform minus or PSC conclusion follows from the finite SCC calibration.

2026-10-19 — **Final chamber execution boundary.** Under explicitly unpinned Mojo 1.1.0, all six cores and six interface lines pass, and 67/69 distinct boundary lines (71/73 strip obligations) pass. Low-1 v=13,14, with coefficients (4,69,4,68,3,53) and (4,74,4,73,3,57), time out at 1200 seconds; isolated retries lose the execution session without a verdict. High core (7,0) and all seven strips pass by recorded component replay. No aggregate receipt, pinned replay or family promotion exists. Preserve these exact two outstanding lines; the first observed reader obstructions were not escaped children. Evidence: final table and run-context.json in the chamber execution packet.

2026-10-19 — **Chamber continuation: recover the pinned Mojo compiler and resolve the two slow strips.** Full Pixi provisioning still fails on a conda-forge dependency, but the lock-matched `mojo-compiler` and `mojo-python` archives download directly and verify against their locked SHA-256 digests. The exact compiler/runtime is Mojo 1.1.0.dev2026090805 (34562fa1). Low-1 v=13,14 were finite-prefix execution-cost gaps, not additional mathematical obstructions: the tails have 164 vertices and thresholds 53,56. An exact monotone occurrence-interval sweep preserves ordered children (1,096-state differential plus 16 existing seed-overlap regressions) and completes both lines including every finite-prefix member and both graph cross-checks. The old q0=18 class-D test still returns21 with the pinned compiler; the gate is not waived. PR #290 subsequently refuted RC- using productive U/Ubar/V/Vbar cycles; the current open minus premise is CycleSum-, separate from plus certification. Evidence: `evidence/class-d-chamber-continuation-2026-10-19/`, `docs/p1b-class-d-chamber-execution-2026-10-19.md`. No universal #139/#84/PSC promotion.

2026-10-19 — **Pinned regression follow-through.** Replaying tests after the inherited class-D pin failure exposes the second historical norm-line pin mismatch (6 obtained, 4 expected). Untouched merged #289 with the pinned compiler reproduces both 21/18 and 6/4 mismatches. Do not attribute them to the chamber fallback or interval sweep, and do not credit the full symbolic-line suite; the final norm-product test passes independently. Evidence: `evidence/class-d-chamber-continuation-2026-10-19/pinned-baseline-pins.log`, `symbolic-line-suffix.log`, `norm-property-only.log`.

2026-10-19 — **Complete same-source plus component replay.** All six wedge calls (including all 73 returned strips, 69 distinct lines) and all six explicit line calls return zero under the lock-matched compiler/runtime. The canonical low-strip map and seven high-strip formulas reconcile exactly. The duplicate serial aggregate was manually interrupted (exit130); no aggregate marker is synthesized. Full Pixi/CI validation and inherited regression/manuscript gates remain separate integration debt, with no governed theorem promotion. Evidence: `evidence/class-d-chamber-continuation-2026-10-19/coverage-reconciliation.json`, component logs, and `docs/p1b-class-d-chamber-execution-2026-10-19.md`.

2026-10-20 — **Inherited clipping pins reconciled without changing coverage.** The parent of PR #288's clipping commit reproduces thresholds18/4 under the locked nightly; merged #289 reproduces21/6. The clipping endpoint queries enlarge sufficient sign thresholds, not the parameter domain. Complete line certification plus exact transition vertex-set checks at n=18,19,20 and n=4,5 justify the two updated pins; the full symbolic-line regression now reaches every contract. Preserve both historical receipts and avoid claiming a replay of every other pin. The pin edit leaves the aggregate binary byte-identical. Evidence: `docs/class-d-chamber-validation-2026-10-20.md`, `evidence/class-d-chamber-validation-2026-10-20/`.

2026-10-20 — **Reuse the independently located source reconstruction, with hash checks.** PR #290 commit 5e9391d repairs two identical manuscript-tail injections and the malformed show-your-work regression string. This branch verifies the original, duplicated-block and corrected hashes and reproduces that source byte for byte; no unique manuscript text or archived PDF is removed. Integrity and provenance now pass. The repair is not a review of the mathematical arguments. Evidence: the validation packet's `manuscript-reconstruction.json`, `manuscript-integrity.log`, and `provenance.log`.

2026-10-20 — **Correction to earlier RC- diagnosis.** PR #290 at 00c0cb8 clarifies that its 56-specimen complete seed grid has no escaped recurrent labels. Formal productive exceptions refute unrestricted carrier inclusion; those formal cycles alone do not establish seed reachability. Seed-qualified CycleSum- remains open, and real-interior shared-parameter formal cycles can have unbounded sums. Earlier entries asserting an observed seed-qualified RC- counterexample were too strong. The plus work supplies neither that counterexample nor the missing minus lemma. Locator: PR #290 and `docs/class-d-chamber-validation-2026-10-20.md`.

2026-10-20 — **Restore the missing conditional completion record, without satisfying its premises.** A broader governance regression finds the existing two-obstruction claim-map row unregistered (189 other tests pass). Reuse the three-record registration from PR #290 commit 5e9391d: universal aligned coincidence and universal boundary hitting stay open; their assembly stays conditional. Generate the surfaces and two-premise TLA+ model from `tools/make_ledger.py`; regression checks reject inference from either premise alone or from existing scoped class-D lines/wedges. The repaired focused suite passes (73 passed, one optional TLC mutation test skipped). No plus/minus family or universal premise is promoted. Evidence: `evidence/class-d-chamber-validation-2026-10-20/integrity-governance-tests.log` and `ledger-governance-repaired.log`.

2026-10-20 — **Concurrent minus proof advanced during the serial plus replay.** PR #290 at 3b16b5447aa9b3ecdecfdabb5033a381580f230e now records a uniform seed-carrier proof supplying CycleSum- for a>=2,b>=1, the a=0,1 strips, and a native complete-minus-residual receipt. Its existing-wedge assembly covers the PIP minus branch. Source inspection verifies the gated aggregate call sequence and committed exit0, all 335 source hashes and 16 evidence hashes; this plus session does not rerun or import that proof. Earlier open-CycleSum entries describe the prior frontier. Both contributions still distinguish local locked-runtime evidence from full Pixi/CI integration, and neither supplies universal #139/#84 or general PSC. Evidence: `evidence/class-d-chamber-validation-2026-10-20/minus-cross-reference.json` and PR #290's `evidence/issue139-minus-strips-2026-10-20/`.

2026-10-20 — **Native plus aggregate completed.** One uninterrupted lock-matched Mojo run returns exit0 after 3564 seconds and emits the native whole-domain marker only after all six wedge cores, 73 strips (69 distinct lines), six interfaces and 952 finite-prefix PIP obligations complete. Log identities match the earlier same-binary component campaign exactly. The old exit130 aggregate is preserved as interrupted; no receipt is synthesized or relabelled. The native max-vertices field covers only cores/interfaces, while line graphs reach 465 vertices. Full Pixi provisioning still fails and dedicated CI remains queued, so no governed plus-family promotion is made. The latest separate minus result is recorded in PR #290; universal #139/#84 and general PSC remain open. Evidence: `evidence/class-d-chamber-validation-2026-10-20/aggregate.log`, `aggregate-reconciliation.json`, and `docs/class-d-chamber-validation-2026-10-20.md`.

2026-10-21 — **Scoped class-D assembly and actual CI failure.** Reconcile merged #293 with #290: exact inverse lattice maps, complete positive-b strips and b=0 boundaries, common bottom-minus-top overlap convention, strict geometry, and offset-zero versus equal-letter coincidence semantics. The new native minus aggregate and plus b=0 replay pass with the locked compiler; the immutable plus aggregate is reusable only after all 47 imported local source files and its exact log/exit match. A separate open integration gate prevents the assembly from establishing universal #139, A/C obligations or PSC. Historical CI run 39352929916 successfully installed locked Pixi but failed later on the inherited line pin and pytest's missing repository-root import path; preserve that distinction from this session's full-install proxy failure. Evidence and derivation: `docs/class-d-assembly-audit-2026-10-21.md`, `evidence/class-d-assembly-audit-2026-10-21/`.

2026-10-21 — **Class-D CI publication repair.** Actual head 2e7d88f fails because new *.log receipts were ignored, full-suite jobs shallow-checkout the historical provenance revisions, five inherited packets lack checksum manifests, and nested chamber checksum paths are ambiguous to the generic guard. Publish the exact existing receipt bytes, preserve original checksum metadata while correcting paths, pin every packet and enforce Git-tracked evidence in regression. Replace the six already-refusing whole-quadrant/fixed-real-carrier CI attempts with the complete native minus/plus residual certificates, retaining obstruction controls and actual full aggregate acceptance. No mathematical source or status is changed. Failures and repair validation: `evidence/class-d-ci-repair-2026-10-21/`.

2026-10-20 — **Two-obstruction length-window interface.** The standard cyclic-vector argument makes d ordinary inflated-length observations injective on Parikh defects when the incidence characteristic polynomial is irreducible. For ternary PIP, inherited same-position common blocks at levels 0,r,2r already imply balanced prefixes; automatic block inflation is therefore not a missing proximality proof. A productive PIP fixed-ray control has drift (0,-1,-3), and a nonzero algebraic defect has observations (0,0,-1). The new exact Mojo address reader verifies supplied boundary paths while keeping equal-letter coincidence separate; rank-deficient reducible controls and malformed addresses refuse. Neither existence question is closed. Local unpinned runtime success and failed pinned download are recorded separately. Evidence: docs/two-obstruction-moment-interface-2026-10-20.md and evidence/two-obstruction-moments-2026-10-20/.

2026-10-20 — **Original chamber CI finally executed.** Run 39292497570 at pre-repair head 30dc38d passes the lattice partition and fails its aggregate on an exception byte-for-byte identical to the archived low-1 sign-reader refusal. PR #293 already addresses that reader obstruction and has a separate native local aggregate receipt; its head53a4021 run39356406683 remains queued at this inspection. No new chamber/carrier change is indicated. Evidence: evidence/two-obstruction-moments-2026-10-20/original-chamber-ci.log and original-ci-reconciliation.json.

2026-10-21 — **PR #295 conflict reconciliation.** Merge main@d91969e into the length-moment branch, retaining both independently appended side-note histories. Regenerate the proof inventory after combining the status notes. The length-moment implementation, its tests, and the October 20 evidence packet remain unchanged; historical runtime and CI observations remain historical. The universal #138/#139 premises remain open.

2026-10-21 — **Merged class D now passes complete CI.** PR #290 merged as 4996d21. All 64 checks on head a9457d9 succeed, including the last general one-tile census; the tested PR merge, accepted head and main merge have identical tree c325aa5. Full locked Pixi provisioning and fresh full plus/minus/assembly/calibration receipts discharge the separate integration gate at this exact source scope. Preserve the earlier false/pending snapshots and local proxy failure; human review remains pending. The ledger now establishes scoped determinant-two class D without an assumption, while Python and TLA firewalls keep universal #139/#138, G1 and PSC open. Historical class-D next-work items are superseded; A/C and uniform hitting remain. Evidence: `evidence/class-d-integration-accepted-2026-10-21/`; provenance: `tools/check_class_d_integration_ci.py`.


2026-10-21 — **Class-A fixed-depth obstruction beyond accepted class D.**
On A `(p,q,r)=(n+1,n,n+1)`, the explicit A_n=(c,y,n,-n,0) is seed-reachable
in 2n steps and recurrent for every n>=4. A polynomial eigenvector and the
contracting root alpha>1-2/n give n/10<L(A_n); the actual occurrence descent
A_n->B_n->...->B_0->coincidence gives L(A_n)<=n+2. This refutes the historical
parameter-independent K proposal, not BH, and supplies a usable variable-rank
family. Complete graphs n=1..24 hit; the independent Q(beta) oracle matches
all 835 vertices and 17,178 ordered occurrences at n=18. Arbitrary-n all-state
coverage and the remaining A/C domains are open. Class-D #298 acceptance is
unchanged; independent human review of the new written argument is pending.
Locators: `docs/p1b-class-a-run-index-2026-10-21.md`,
`kernel/psc/class_a_run_index.mojo`, `evidence/class-a-run-index-2026-10-21/`.
2026-10-21 — **Human-review policy made operational.** Clarify `AGENTS.md`'s existing post-closure review policy: exact mechanically sufficient results may support continued authorized work and integration once their proof/replay/CI/governance requirements pass, without a separate human-review event. Missing evidence remains a blocker; pending human review remains truthful nonblocking validation debt. Preserve accepted source scope and historical receipts. This changes no mathematical claim or CI requirement. Policy: `AGENTS.md`, Review gate; `claim_governance.toml [review_policy]`.

2026-10-21 — **Class-A integration follow-through.** The first PR #300 dedicated locked replay passed, while both general jobs failed because the historical class-D provenance auditor rediscovered its workflow scope from the growing current checkout. Bind that enumeration to accepted head a9457d9 instead, preserving every original source hash and receipt; added unrelated workflows cannot reopen the gate, while missing/changed accepted sources still refuse. Expand the class-A workflow trigger to the full kernel and independent reference tree. Preserve both side-note histories when merging main. This repairs integration only and proves no new mathematical assertion. Locators: `tools/check_class_d_integration_ci.py`, `tests/test_class_d_integration_ci.py`, `.github/workflows/class-a-run-index.yml`.

2026-10-21 — **Class-A rectangular run-index carrier refuted uniformly.** Even strict real geometry plus |x|<=n+1, |y|<=2 and |sum(w)|<=1 is not child-closed: V_n=(x,c,-n-1,n+4,-2) has the actual (0,3) child W_n=(x,y,-n,n+3,-1), whose sum is 2, for every n>=4. With h=1/(beta-1), normalized lengths (1+h+h^2,1,1+h) give four strictly positive margins and an exact polynomial proof. Complete seed graphs at n=4,18 omit both formal witnesses; no uniform seed exclusion or BH failure follows. A complete cover needs typed coordinate correlations. Canonical Mojo, independent calibration and proof: `docs/class-a-cover-obstruction-2026-10-21.md`, `kernel/psc/class_a_cover_obstruction.mojo`, `evidence/class-a-cover-obstruction-2026-10-21/`.
2026-10-21 — **Rauzy fractals on the 2-torus, exactly.** For a unimodular PIP σ the projection along `v` onto `H = {Σx = 0}` sends the stepped line to the discrepancy vectors `D_n = p_n − n f`, and `D_n mod H_Z = −n(f₀,f₁)`: the toral rotation is the frequency vector, so the whole picture needs only certified `⌊2⁴⁰ f_i⌋` (Sturm–Tarski in Q(β); an iteration hint cut the frame from ~560 ms to ~50 ms) and integer enclosures — no floats. The finite lift profile shows 2–3 lifts on boundary cells even for Tribonacci (`1:3957 2:47 3:1` at 8192 points, 64-grid), so it is a diagnostic and never a covering-degree certificate; non-unimodular specimens are refused (solenoid, not torus). Finite observation: specimen #3742 (`122/201/12`) shows no single-lift cell at all once n ≥ 16384, on 8-, 16- and 32-grids, so this sampler cannot resolve its tiles — resolution-limited, not evidence of covering degree ≥ 2. Kernel: `kernel/psc/rauzy_torus.mojo`; evidence: `evidence/rauzy-torus-2026-10-21/`; note: `docs/rauzy-torus-stop-go-2026-10-21.md`.

2026-10-21 — **Class-A/main integration reconciliation.** PR #303 passed all 63 checks and merged into #300 with an identical source tree. Merge main #304 while preserving both appended histories. Its only Pixi changes register two new Rauzy-torus task names; the accepted runtime/dependency configuration and every pre-existing task remain identical. Preserve the archived class-D manifest/hash checks and accept only this general additive task-table extension, with controls rejecting any accepted task, environment or lock change. No mathematical source in either class-A investigation or accepted class D is edited. Locator: `docs/class-a-integration-2026-10-21.md`.

2026-10-21 — **Lift histogram sized for the encoded window.** Codex's finding on merged PR #304 is real: `LiftProfile.histogram` allocated `Histogram(LIFT_SPAN)`, so a torus cell met in `LIFT_SPAN = 256` or more distinct lifts, which the `256 × 256` window permits, raised on a valid profile and could abort the census driver. The histogram capacity is now `1 + max(profile.lifts)` (at least 1), capped by the encoded `LIFT_SPAN²` bound. Ordinary specimens avoid scanning 65,537 unused slots, while the full 65,536-lift case is admitted. The end-to-end regression invokes `LiftProfile.histogram()` at 255, 256, 257 and 65,536 lifts, with duplicate, empty-profile and malformed-input controls. `Histogram.line` still lists only occurring keys, so the historical archived diagnostic outputs (maximum lift 5) are unaffected by capacity. Original PR #306 named/corpus replay receipts belong to its initial head; new-head Mojo/CI and corpus replay remain required before integration.

2026-10-22 — **Class-A line (n+1,n,n+1): boundary hitting for every n>=4, by uniform carrier closure and an affine potential.** The 89-row typed carrier of PR #307 is forward closed for every integer n>=5 (no conservative clip is needed from n>=8): with h=1/(beta-1), n h(1+h)=1-h-h^2-h^3 turns every margin into an integer polynomial in h whose sign on (0,1/(n0+1)] an exact Sturm count decides, and run positions, child labels and carrier rows are affine in n and the row index, so the nine first/run/last segment pairs, a y'-window of width 11 and the gaps between carrier intervals exhaust every ordered child. A 155-piece potential X=a n+b j+c with depth=floor(X/3) on the exact graphs n=8..24, 8 offset-zero targets and 221 chosen descent occurrences strictly lowers X at every member, giving first-hit depth <= 2n+9 for n>=8; n=4..7 are exact finite certificates. First-hit depth itself is not affine on a row (period-three plateaus), and raising the potential of a piece with no incoming descent is not a control: the valid controls lower a potential or raise a child's. The data-driven generator is not evidence; the two independent verifiers are. Concurrent PRs #308 and #309 proved the geometry and the forward closure of the same carrier independently (Bernstein-coefficient certificates); the closure here is an independent second proof by Sturm interval signs, and the descent is the new step. Other A regions, the C residual d>=4 and universal #139 remain open; human review pending. Locators: `docs/class-a-carrier-closure-2026-10-22.md`, `kernel/psc/class_a_carrier_closure.mojo`, `kernel/psc/class_a_carrier_descent.mojo`, `evidence/class-a-carrier-closure-2026-10-22/`.

2026-10-22 — **Tooling pitfalls met while packaging the class-A closure.** (a) The claim-governance status scanner matches only the synonym keys of `claim_governance.toml [status.synonyms]` (`repository-proved`, `[PROVED]`, …), not the bare class word `proved`; a `**Status:** proved (…)` line therefore satisfies nothing, which is why PR #307's typed-carrier proposition was still reported unlabelled, now repaired to `repository-proved`. A `**Status:**` line within the first ten lines declares a file-level status. (b) `tools/make_proof_bank.py` records statement line numbers computed on the masked text, so in a note with fenced code blocks the recorded lines and quoted headings drift (several entries of `docs/class-a-carrier-closure-2026-10-22.md` quote prose lines); the inventory is deterministic and regenerated, not hand-edited. (c) `tests/test_claim_governance.py` reads `kernel/build/claim-receipts.tsv`, which `kernel/run_tests.sh` rewrites from empty, so it fails while the Mojo suite is mid-run.

2026-10-22 — **Merged #308/#309 Mojo modules do not compile under the locked compiler.** `kernel/psc/class_a_uniform_closure.mojo` and `kernel/psc/class_a_uniform_geometry.mojo` landed on main (8827b9c) while their CI was still queued; `Mojo 1.1.0.dev2026090805` rejects fifteen implicit copies of `Affine`, `Segment` and `List[Int]` values ("does not conform to 'ImplicitlyCopyable'"), so the kernel suite and both dedicated workflows are red on main. Ported the minimal repair on the class-A descent branch: `Affine` and `Segment` declared `ImplicitlyCopyable` (two plain-`Int` and two-`Affine` records), one `^` transfer of the returned list, two explicit `.copy()` of carrier rows; no logic changes. Both tests and the driver then pass with their printed receipts unchanged. Independent of this, the merged #309 statement agrees with the Sturm-interval closure certificate of this branch.


2026-10-22 — **Theorem Ω historical sufficiency audit reconciled on PR #235, not accepted as new human review.** Preserve the October 8, 9, and 11 immutable packet histories, exact cardinality oracle (135,990 images<=4, 24,486 total<=8, overlap 14,670, union 145,806) and five independently replayed exact representative box graphs. The historical refinement makes Minkowski full-rank, the signed realized-overlap embedding, the substitution-power fixed tiling and coincidence padding, and Clark–Sadun flow-to-symbolic transfer explicit. Newer main already records a Sirvent–Solomyak transfer, which is not silently replaced. Historical CI evidence is scoped to its recorded revisions; current-head CI and governed statuses must be checked separately. Human mathematical review stays pending and is nonblocking research-validation debt under AGENTS.md, not a claim of independent acceptance. Locators: `docs/audit-theorem-omega-2026-10-08.md`, `docs/audit-theorem-omega-2026-10-11.md`, `evidence/omega-box-audit-2026-10-08/`, `evidence/omega-audit-reconciliation-2026-10-09/`, `evidence/omega-audit-reconciliation-2026-10-11/`.

2026-10-22 — **Class-A minus line (n+1,n,n-1): boundary hitting for every n>=1, by the #310 method on a line-parametric certificate.** With h=1/(beta-1), P=1-(n-1)h-(n+3)h^2-h^3, n h(1+h)=1+h-3h^2-h^3, h_n in (1/(n+1),1/n) (larger than on the plus line, so the Sturm interval is (0,1/n0], not (0,1/(n0+1)]), L=(1+3h+h^2,1+2h,1+h) and T=s(1+2h)+k h(1+h)-y h; y'=k+ns-y+Δm and the y run of sigma(y) has length n-1. A 104-row/99-slice typed carrier, fitted exactly to exports n=5..24 (n=4 splits two slices differently), is forward closed for n>=8 (56 conservative clips; none from n>=10; n0=7 closes, n0<=6 refuses), and a 176-piece potential with 265 descent occurrences gives first-hit depth <= 2n+11 for n>=8; n=1..7 are exact complete graphs. The Python verifier re-derives P from the incidence matrix and matches every count. Finite observations: |G_n|=40n+138 for n>=5, max first hit = ceil(2n/3)+3 for 4<=n<=24. Gap d>=2, other A regions, the C residual and universal #139 open; human review pending. Locators: `docs/class-a-minus-line-2026-10-22.md`, `kernel/psc/class_a_line.mojo`, `kernel/psc/class_a_minus_carrier.mojo`, `evidence/class-a-minus-line-2026-10-22/`.

2026-10-22 — **Descent-table generator pitfalls on the minus line.** (a) The exact `depth = floor(X/3)` fit has no solution on the minus target row (y,y,0,0): its first-hit plateaus shift with n mod 3 (0/3/4 unit decrements at k=-n for n=2/0/1 mod 3), so no affine piece boundary separates them. A potential only needs to dominate and strictly drop, so the generator now retries such a row with `depth <= floor(X/3) <= depth+1`; the generated header names the slack rows. (b) That row has width 2n, and its uniform-type sub-interval ends at 2n-1, outside the breakpoint slopes {-1,0,1}; breakpoints `hi-1, hi-2` relative to the piece end were added. Both changes leave the plus-line tables byte-identical (regenerated from re-exported graphs whose digests equal the archived ones). Locator: `oracles/python/class_a_descent_table.py`.

2026-10-22 — **Merged d=2 class-A Mojo sources (#312/#313/#314) do not compile under the locked compiler.** `Mojo 1.1.0.dev2026090805` rejects thirteen implicit copies of `List[Int]`/`List[List[Int]]` values in `kernel/psc/class_a_d2_parity_carrier.mojo`, `kernel/psc/class_a_d2_uniform_closure.mojo` and the three `kernel/tests/test_class_a_d2_*.mojo`, so those tests and drivers are red on main (46a6fae), reproduced on a clean main worktree. Ported the minimal repair while merging main into the minus-line branch: explicit `.copy()` on element reads/assignments, `^` on returned locals; no logic change. All three tests and the four d=2/residual drivers then pass. Same class of pitfall as the #308/#309 entry above.

2026-10-22 — **Class-A residue rays: boundary hitting on (n+2,n,n-1), (n+3,n,n-1) and (n+3,n,n+1), each on its whole domain.** For gap d>=2 no carrier is affine in n, but with n = d l + r every label set of n=8..35 (d=3 minus from n=11) is an exact union of intervals affine in l. The gap-one certificate then transfers by three facts: d(a l+b) = a n + (d b - a r) puts every Perron sign back in the A(h)+nB(h) form; the child index y' = d k + n s + eps y + Δm makes realizable row indices [ceil(./d), floor(./d)], affine in l because every run has l-slope d; T' still increases in j and y'. n^3 P(n,1/n) < 0 for both signs and every d gives the Sturm interval (0,1/n0]. Eight rays certify (floors 14..20, depth <= 2l+11), Mojo and the independent Python verifier agree on every count, and every n below a floor is an exact complete graph; the d=1 receipts stay byte-identical. The d=2 plus line is left to PRs #312-#319. Finite: certified floors are where both certificates are first accepted (undecided signs, a vanishing bound at q=1/15 on (n+3,n,n+1) n=3l, or a negative-length piece below). Tooling: complete-graph exports with edges grow slowly past n~35 at d=2 (minutes each); `pkill -f PATTERN` inside a shell whose command line contains PATTERN kills that shell. Locators: `docs/class-a-residue-rays-2026-10-22.md`, `kernel/psc/class_a_line.mojo`, `kernel/psc/class_a_ray_tables.mojo`, `evidence/class-a-residue-rays-2026-10-22/`.

2026-10-22 — **Class-A d=2 plus line (n+2,n,n+1): boundary hitting for every n>=1, by the generic residue-ray certificate.** The parity-carrier program (#312-#314, open #318/#319) was growing fixed productive subsets (80, then 598 states) toward a whole-carrier potential; the #321 certificate is parametric in (d,eps,r) and only omitted this line by ownership. Generating `class_a_ray_d2p.mojo` from exports n=4..39 gives rows 93/87 (= #312's carriers exactly; independent Fraction-field profiles agree at n=8,9,12,13,16,17,22,23), and both rays certify: closure + descent from n>=14 (n=2l: 149 pieces, 207 descents, depth <= n+9) and n>=13 (n=2l+1: 141 pieces, 186 descents, one slack row, depth <= n+10); n<=12 is exact complete graphs; n=0 is on p=2q+2. Mojo and Python verifier counts agree. Finite: `certify 2 1 0 12` / `2 1 1 11` stop at an undecided Sturm sign; the even descent table generated from n=10 has two incomparable clipped pieces. Lesson: before constructing a bespoke corridor/shell for one line, check whether a parametric certificate already on main covers it. Tooling: the `pkill -f` self-kill pitfall of the #321 entry recurred (a `pkill -f "ray export ..."` inside a compound command). Locators: `docs/class-a-d2-plus-rays-2026-10-22.md`, `kernel/psc/class_a_ray_d2p.mojo`, `evidence/class-a-d2-plus-rays-2026-10-22/`.
2026-10-22 — **d=2 plus line shown in Mojo.** `psc.class_a_d2_plus_line` assembles the theorem with one receipt per part. Its `witness N` re-derives every chosen child from w' = (k+s, s-k, ns+2k+y) + prefix_b(j) - prefix_t(i), independently of the Perron-field engine: 5,598 steps over n=13..24, all agreeing. Finite observation: chosen-chain lengths (11..16) exceed the maximum first-hit depths (7..11) but stay under X. `replay_descent_finite_line` now delegates to the record-returning `descent_witnesses_line`; gap-one plus/minus and residue-ray native logs are unchanged (blank lines aside). The carrier = #312 identity is now an exact affine-table comparison rather than a sampled one. Locators: `kernel/class_a_d2_plus_line.mojo`, `evidence/class-a-d2-plus-rays-2026-10-22/witness/`.

2026-10-22 — **Actions queue starvation; superseded runs now cancel.** At 22:00 UTC the repository had 746 queued workflow runs, and the runner had reached runs created at 09:17. No workflow declared `concurrency`, so every push to a research branch queued five push workflows plus the PR set. Every older commit's runs stayed queued even after a newer commit superseded them. PR #323's checks for its head never started before it merged. All 32 workflows without a block now share one: group `workflow-event-ref`, `cancel-in-progress: true`; on `main` the group is the run id, so every main commit keeps its receipts. `grow-corpus-daily.yml` keeps its own non-cancelling group. Nineteen of the workflows are byte-pinned by the class-D provenance auditor (accepted head a9457d9). `tools/check_class_d_integration_ci.py` now accepts a pinned workflow only if deleting exactly one added top-level `concurrency:` block restores the historical bytes exactly, following the `kernel/pixi.toml` additive-task precedent. Any other change still refuses. A cancelled run yields no receipt, so the exception cannot manufacture an acceptance. Locators: `.github/workflows/*.yml`, `tools/check_class_d_integration_ci.py`, `tests/test_class_d_integration_ci.py`.
2026-10-23 — **#323 merged with two Python-suite failures, now repaired.** (a) `tests/test_recorded_data_integrity.py` reads a `SHA256SUMS` path containing `/` as repository-relative unless it starts with `./`. The packet's `witness/…` entries pass `sha256sum -c` but failed both the checksum and the tracked-file tests. They are now written `./witness/…`. (b) The note linked the descent-obligations note, which exists only on the unmerged #318 branch (`tests/test_markdown_links.py`). It now cites #315 in plain text. Lesson: run the full `pytest` before relying on a targeted subset when a PR adds a nested evidence directory or links notes from other branches. The full suite takes about 25 minutes locally. Locators: `evidence/class-a-d2-plus-rays-2026-10-22/SHA256SUMS`, `docs/class-a-d2-plus-rays-2026-10-22.md`.

2026-10-22 — **#139's A/C targets advance through gap four.** Eight A residue rays certify closure and integer rank descent (floors 19..25), with exact prefixes including plus n=0; both C gap-four lines certify completely (plus q0=49 / 201 vertices / 46 PIP prefix members; minus q0=85 / 216 vertices / 76 PIP prefix members). A short finite descent fit can pass all sampled occurrences while its rank difference has negative eventual slope; an archived candidate rejects under the exact verifier, then fixed-occurrence rank refitting succeeds. LP is synthesis only, with integer reconstruction and independent exact checks before writing; canonical Mojo remains the certificate. C's entire d>=4 residual has an exact two-wedge cover, but direct wedge execution refuses a non-affine run-position bound at the first seed. Tooling: A finite differential helpers had a deliberate n<=24 budget; the new second tail samples require n=28,29, so the explicit bound is now 32 and its refusal control is 33. Neither a failed heuristic nor a raised finite budget changes mathematical scope. Remaining A/C gaps d>=5 and universal #139 are open. Locators: `docs/issue139-ac-gap4-2026-10-22.md`, `evidence/issue139-ac-gap4-2026-10-22/`.
2026-10-23 — **Class-A gap four, both signs: boundary hitting on (n+4,n,n+1) for every n>=0 and (n+4,n,n-1) for every n>=3, by the residue-ray certificate.** No new certificate code was needed: eight rays n=4l+r generated from exports (plus n=1..55, minus n=3..47) and registered. Floors are plus 24/21/22/15 and minus 24/25/22/23. Depth is at most 2l+11. Carriers are 40l+{88,90,88,92} and 40l+{75,145,129,125}. Mojo and the Python verifier agree on every count. Finite observations: the carrier fit starts only at n=12..17 on five rays (run counts and endpoints are not affine earlier). Below the floors the certificate refuses: Sturm polynomial vanishing at the bound on plus r=0 at 16 and 20; root in (0,q] elsewhere. The plus line's n=0 member (x->xy^4x, c->cx, y->xyc) is on no previously certified line and is checked as an exact graph (319 vertices, depth 5). That needed `ALine.check_domain` to state the note's full domain, which it had over-restricted to n>=1. Tooling: exports with edges take minutes each past n~45 at d=4; budget a 2h background run for n<=47. The finite replay budget of the carrier and descent replays rises from n<=24 to n<=48 for floor-24/25 rays. The open frontier is d>=5: one line per (d,eps), an infinite family, so ray-by-ray tabulation does not close it; a certificate uniform in d is the next design question. Locators: `docs/class-a-d4-rays-2026-10-23.md`, `kernel/psc/class_a_ray_d4p.mojo`, `kernel/psc/class_a_ray_d4m.mojo`, `evidence/class-a-d4-rays-2026-10-23/`.
2026-10-23 — **Class-A gaps d>=5: stop/go for a d-uniform certificate; finite regime profile.** With d<=4 certified on both signs, the remainder is one line per gap, so ray-by-ray tabulation cannot finish. `profile D EPS 64` fits per-residue exact vertex counts as 40l+c(d,r). For d<=13 the constants settle into boundary regimes plus one middle value: minus 73,147 | 139 | 135,127,123; plus 86,98,118,114 | 112 | 108,100,96,86,90. Every graph hits, and the maximum first-hit depth falls with d (46 at d=1, 5-9 for d>=8, n<=64). Mechanism (sketch): rounding ceil((c - r s)/d) in the child index is constant except for r within bounded distance of 0 or d. Prior art: Berthé-Bourdon-Jolivet-Siegel's infinite-family framework needs unimodularity (class A is determinant two); Akiyama-Gähler-Lee (trace<=2) excludes class A (trace q+s+3>=3). Decision: proceed, narrowed. Next, fit carrier rows per regime affine in (l,d) and (l,d,r) from exports n<=~8d; the stop condition is a failed fit. Pitfall: profile flags at small l are an l-threshold (proved rays need l>=4..7), and at d>=14 the n<=64 window only reaches pre-threshold l. Locators: `docs/class-a-gap-uniformity-stopgo-2026-10-23.md`, `evidence/class-a-gap-profile-2026-10-23/`, `kernel/tests/test_class_a_gap_profile.mojo`.
2026-10-23 — **Class-A gap regimes, step (a): label sets fit exactly per regime and depend only on l.** New Mojo datasets (`kernel/class_a_gap_regimes.mojo build`) store each member's complete-graph label set losslessly as typed k-intervals, built on parallel_fold workers and appended in canonical order. Files are byte-identical at any worker count (replayed d=6 minus at 2 workers/batch 5 against the archived 4/16), resumable, and loads fail closed. Coverage: d=1..16 both signs, l=5..9; d=17 partial. Exact fits over Q (basis n,l,d,(r),1) hold on every regime. Minus, J=3: r=0,1,2 | 3<=r<=d-4 | d-3,d-2,d-1, from d>=5/6. Plus, J=5: r=0..4 | 5<=r<=d-6 | d-5..d-1, from d>=5..10; the middle needs d>=11. Plus refuses at J=3,4. Every fit has full rank and no endpoint uses n, d or r: each regime is one l-affine table for all gaps. The open obligation is the Perron sign lemma in (h, u=d h) plus the rounding by d. Tooling: (1) edge enumeration (`ordered_child_occurrences`) costs ~80x the graph closure (300 s vs 3.7 s at d=16,n=64), so label datasets omit edges. (2) The session disk allowance was exhausted by two 7.9 GB orphaned Lean-verifier temp dirs (`/tmp/tmp.*`, `download-cache/*.ltar`) left by killed `check_lean.sh` runs whose EXIT trap never fired. Locators: `evidence/class-a-gap-labels-2026-10-23/`, `kernel/psc/class_a_gap_dataset.mojo`, `kernel/psc/class_a_gap_regimes.mojo`, `docs/class-a-gap-uniformity-stopgo-2026-10-23.md`.

2026-10-23 — **#326/#327 conflict resolution preserves both certificates.** Main's independently generated A gap-four tables remain in the default registry, including the earlier plus r=3 floor 15 and the full n=0 domain. #326's byte-identical alternative tables move to `_rank` modules and a dedicated registry/test; their minus r=0,1 bounds l+4 remain available. The finite-fit countercontrol explicitly selects those tables, not main's different occurrences. Main's finite helper budget 48 is retained with refusal at 49. Both archived evidence packets and side-note histories survive unchanged. The #326 review's shifted C4 proof-bank locator is repaired at the generator and guarded by a fenced-block regression. Locator: `docs/issue139-ac-integration-2026-10-23.md`.
2026-10-23 — **Graph exports were sign-bound, not graph-bound.** On `(n+16,n,n+1)` at n=64 the complete graph built in 3.7 s but exporting its 16,971 edges took 370 s: `ordered_child_occurrences` evaluated every Sturm–Tarski sign afresh while the graph builders shared a `Dict[CubicElt, Int]` cache. One shared cache per export (`ordered_child_occurrences_cached`, `class_a_line_graph.survey`) makes it 5 s (n=128: 17 s) with byte-identical records against the archived `graph-d4p-n24.log` and `graph-d2m-n14.log`. The other many-parent callers (`class_a_run_index`, `class_a_carrier_descent`, `class_a_typed_carrier`, `boundary_hitting_spine`) still use the fresh-cache wrapper and would gain the same.
2026-10-23 — **Tooling pitfall: generated Mojo tables are compiled into the binary.** Regenerating `kernel/psc/class_a_gap_regime_descents_minus.mojo` and re-running an already built driver re-tests the *old* tables; three generator variants were judged "still refused" before the binary was rebuilt. Rebuild after every table regeneration, or read tables at run time.
2026-10-23 — **Descent-table generator rules for regime mode.** (a) Every part the uniform verifier tiles must be non-empty for every `l >= l0`, so a candidate boundary that empties a piece or sub-interval at any sample `l` is now rejected in `--src` mode (`NONEMPTY`); the ray mode is unchanged and `d = 2, 3, 4` tables regenerate byte-identically from fresh exports whose digests equal the archived ones. (b) Among descent types with equally few child pieces the first whose clips are all comparable on the tail is taken; an incomparable clip is a crossing of two affine ends that no affine row expresses. (c) `--tail-floor NLO` is needed in regime mode: without it `floor_fit` admits potentials with negative eventual slope, which the verifier refuses as "potential is negative on a piece". (d) Eight samples `l = 5..12` of one ray at the regime's closure floor sufficed for all 18 regimes (0 failures); three samples did not. Locator: `oracles/python/class_a_descent_table.py`, `evidence/class-a-gap-theorem-2026-10-23/generator-regimes.log`.
2026-10-23 — **Box artefact in the regime Perron signs.** Two plus regimes (low r=1, r=2) refused the descent on the plain `(u, t)` box at every `d0 <= 24` with "a box cell is still mixed at depth 12": the margin `h(1+h)(1 - 5u(1+h))` is positive at every member but about `1/(5d)` at `l = 5`, so the member images accumulate at the corner `(u, t) -> (1/5, 0)` where the margin and the hull condition `E - 5u(1+h)` vanish together. Skipping cells outside the hull does not separate them (the corner is in every cell around it); subtracting the hull multiple that cancels the `h`-free part leaves `h(1 + u + u h) > 0`, decided at depth 0 (Lemma 3' of the design note, `poly_hu.sign_within_hull`). Every other regime sign was decided on the plain box; the closure receipts are identical with and without the hull.
2026-10-23 — **Seven plus residues below every fitted regime floor.** `(d, r) = (5,1), (5,2), (6,1), (6,2), (7,2), (7,3), (8,3)` are reached by no regime of `J = 5` at their gaps; their own ray tables (`class_a_ray_d{5,6,7,8}p.mojo`) certify at `n0 = 26, 22, 31, 32, 44, 31, 43`, and `oracles/python/class_a_carrier_closure.py --ray` reproduces every count. The minus sign has no such residue: low 0..2 and high 1..3 cover `d = 5, 6` and the middle regime starts at `d = 7`.

2026-10-23 — **Gap-five continuation separates C proof from A calibration.** Both class-C lines (n+5,n,n-4), n>=5, and (n+5,n,n-6), n>=11, pass the unchanged complete native symbolic-line checker. Tail floors 62/132, vertices 196/214, sign reads 6858/7658, and all 57/121 PIP finite-prefix members pass, with exact graph comparisons at floor and floor+5. The immediately preceding C normal forms n=4/10 are non-PIP, not counterexamples. Class-A d=5 passes only the 23-member n<=12 pilot (plus includes n=0); no whole-line A claim follows. Native endpoint and target-free-cycle controls plus corrupted-receipt regressions bound the evidence. Local minimal lock-matched runtime success is separate from hosted acceptance and human review. Next: A gap five and C gap six, ultimately a uniform-in-gap mechanism; universal #139/G1/PSC stay open. Locators: `docs/issue139-gap5-2026-10-23.md`, `evidence/issue139-gap5-2026-10-23/`.

- 2026-10-23: PR #328 replay scheduling omitted transitive graph/arithmetic inputs; use conservative `kernel/**` and guard omitted, vendored, lock and future paths in `tests/test_gap_five_evidence.py`. Certificate scope is unchanged.

2026-10-22 — **Class-D continuation must start after accepted #277/#298, not from the old #263/#266 candidate labels.** Source/CI provenance at tree c325aa5345e1f49b2fb50b37565bd2902104aab7 establishes the unchanged scoped hitting certificates. Both full b=0 branches have uniform all-seed depths (minus <=4, plus <=6), despite the absence of a uniform spectral contraction margin. Existing Proposition 4 and its integer-bound refinement give scoped finite BPA on determinant-two class D and b=0 all-level bounds 2(3a+8)^6 and 2(3a+5)^8; no new native mechanism, universal G1 or spectrum conclusion. Historical packet limitations and the generated universal gates remain intact. Locator: `docs/class-d-g1-corollary-2026-10-22.md`; primary-source stop/go reuse and exact occurrence/negative-control distinctions are recorded there.

2026-10-22 — **Scoped class-D G1 registered without closing universal G1.** `ClassDFiniteBPA` instantiates the existing half-coincidence implication on accepted `ClassDBoundaryHitting` plus `SwapOverlapFiniteness`; it must not depend on the universal `G1HalfCoincidenceRoute` node, which bundles an open all-PIP premise. Generated Open-model reachability includes the scoped corollary and excludes G1/PDS/universal hitting. Making either input open blocks the corollary; TLC rejects the false scoped-nonestablishment invariant. All 18 TLA models pass their expected outcomes. Main #323/#325 was merged into #324 with both side-note histories preserved, and the unchanged class-D mathematical source acceptance still validates. Current-head hosted CI remains separate. Locators: `docs/class-d-g1-corollary-2026-10-22.md`, `tests/test_ledger_generation.py`, `evidence/class-d-g1-ledger-2026-10-22/`.

2026-10-23 — **#324 class-D G1 corollary independently rechecked; no defect.** Every step of `H_-=2(3a+8)^6`, `H_+=2(3a+5)^8` reproduces (L, the two-edge Perron ratio, beta<=L, K+2 exponents, 9-power state sum, run-index interval, prefix/tail joins). Easy-to-miss point: the plus driver's printed "finite prefix a=0..6: all hitting" understates the check; `certify_boundary` asserts the depth bound itself on every prefix vertex, which is what H needs. Fresh local native Mojo (3 commands) and TLC (18 models; jar digest equal to the earlier pin) exit 0 on the merged tree; this is new local validation, separate from the archived acceptance and from hosted CI. The PR's non-mergeability was an append-only side-notes conflict plus the generated proof bank, resolved by appending and regenerating. The corollary note is left byte-identical so the 2026-10-22 packet's digest pin of it stays current. Locator: `evidence/class-d-g1-review-2026-10-23/README.md`.

### 2026-10-23 — High-degree Pisot literature/PSC audit, status-only
The literature comparison records that number-field exactness does not itself certify occurrence-compatible overlap productivity; full-rank/defect-theorem UD is already proved, whereas the historical UD⇒G1/PDS and ban-on-noncoincident-cycles routes are withdrawn. Fibonacci's explicit productive noncoincident two-cycle is a small calibration alongside the existing flipped-Tribonacci control. GitHub tracker #139 is closed but universal BH remains open on live claim surfaces; reconcile the tracker without theorem promotion. Locator…130684 tokens truncated… chain remain separate obligations. Locator: [parent failure and narrow repair](../evidence/c4-forward-carrier-2026-11-12/README.md).
- **2026-11-13 — invoke reversed-root commutativity explicitly after zero-offset reduction.** The hosted full-library build at `16dd825648d1a1bcdba9038e079463a9bebbaf3d` compiled `NamedPositiveOverlap` but left the `1,0` case of `intersection_eq_archivedRoot` at `x ∈ K 1 ∧ x ∈ K 0 ↔ x ∈ K 0 ∧ x ∈ K 1`. Its `simp` invocation did not use the supplied `and_comm` argument. The repair makes the commutativity proof explicit in all three reversed cases without changing the theorem or geometric hypotheses. Static review had not detected this elaboration failure; complete compilation and compiled audits remain necessary. Locator: [failed hosted run](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/43345576693), [composition and replay](c4-named-strict-exclusion.md).

- **2026-11-13 — the new evidence packet needed its own root checksum manifest.** At `bb6cbac16a620da4784f5b30d0a9a242618aef22`, the [Class-A uniform gap workflow](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/43365333191) and [research integration workflow](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/43365332942) failed the same `test_every_evidence_packet_is_pinned` guard: the named-exclusion packet lacked its top-level `SHA256SUMS`. Evidence-only repair `8c8abde7d64f9eadebb139910d6591ae87230b7e`, tree `3d6e3234d5b2d2b854d67f0f270dc783f7e21f2a`, added the manifest and preserved the nine earlier packet files. All three existing integrity guards passed against that prospective staged tree; these are separate repair results, and both broader workflow verdicts remain **failure**. No proof, test or checker source changed. Locators: [checksum omission and repair](../evidence/c4-named-strict-exclusion-2026-11-13/integrity-bb6cbac/README.md), [retained final evidence](../evidence/c4-named-strict-exclusion-2026-11-13/accepted-bb6cbac/README.md).

- **2026-11-13 — restore evidence without inventing a local terminal outcome.** The local workspace became unavailable while hosted verification continued. The source, reviewed inspector and metadata were restored from immutable Git/checkpoint records into a fresh workspace; the integration capture and receipt prepared in session were restored with their original hashes. The older scheduled local gate still has no terminal receipt, and its outcome remains unknown. A GitHub-only inspection fallback was prepared at unattached commit `ec3e0db3ef07b842d19b5087142255eb3f76d5ca` but was never launched. The final inspection instead ran locally in the restored workspace with the unchanged inspector against the original hosted artifact. No missing local terminal receipt was reconstructed, and no recovery workflow supplied acceptance. Locator: [restoration and acceptance provenance](../evidence/c4-named-strict-exclusion-2026-11-13/accepted-bb6cbac/README.md).

- **2026-11-13 — exact-head compiled acceptance for the two named strict-exclusion consumers.** The complete [archived-payload gate](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/43365333027), attempt `1`, job `131688284776`, succeeded at commit `bb6cbac16a620da4784f5b30d0a9a242618aef22`, tree `42472cf9f43d2e13bb999fd5c339abfea782d690`. At 06:45:19 UTC the unchanged hosted-evidence inspector verified the 6,805-declaration/4,996-theorem compiled audit, all twelve explicit new declarations, both actual payloads with seven exact semantic proof types, the exclusion-only wrong-type control and all 32 native mutation controls. The final consumer excludes arbitrary finite strict carriers for `1/021/001` and `1/012/001`. The earlier missed `and_comm` error and failed/nonterminal records retain their historical outcomes. All 126 governed statuses remain unchanged, including general C4 and PSC; independent human review remains pending. Locators: [retained acceptance evidence](../evidence/c4-named-strict-exclusion-2026-11-13/accepted-bb6cbac/README.md), [composition and scope](c4-named-strict-exclusion.md).

- **2026-11-13 — preserve the accepted archive across a transport-size limit.** Direct Git publication lacked credentials, and the connected GitHub blob request rejected the original archive's base64 payload at its 16 MiB request limit. The final evidence stores the unchanged 19,138,093-byte archive as two contiguous, independently checksum-pinned parts. Concatenation exactly reproduces the previously reviewed archive SHA256 `555ba1397cce8ac661ced0410243428219ccf2423c57b56f3d67819721a13f55`; no archive member or proof evidence changed. Locator: [receipt and exact reassembly](../evidence/c4-named-strict-exclusion-2026-11-13/accepted-bb6cbac/README.md).

- **2026-11-13 — share typed literal chunks before reducing the concrete forward carriers.** An isolated 1,000-letter UTF-8 decoder length proof exceeded its 90-second budget, while a 10,000-letter typed-list length proof completed; these are diagnostic probes, not carrier acceptance or a controlled end-to-end speedup claim. The canonical exporter now interns at most 32-letter typed chunks and uses the index's existing array-bound proof. Complete native replay reproduces both original JSON packets and both generated Lean modules byte for byte; independent reconstruction preserves every ordered word and rejects corrupted chunk encodings. The first full typed-carrier development run separately spent 161 seconds importing dependencies, so a silent frontend is not evidence of a failed row check. Locators: [encoding repair and scope](c4-forward-carrier-kernel-encoding-2026-11-13.md), [nine-proof concrete termination replay](c4-concrete-termination-replay-2026-11-13.md). The concrete Lean carriers, named consumers and isolated axiom audit retain their own acceptance requirements; all 126 governed statuses remain unchanged.

- **2026-11-13 — skip unused executable generation without weakening the concrete kernel checks.** The first complete typed fixture-1 replay terminated with signal 9 after 1,576.880 seconds and a sampled peak RSS of 4,353,761,280 bytes; no object or Lean proof error was produced, and the signal cause is unconfirmed. The next emitter revision marks generated data and its named consumer explicitly `noncomputable`, which the pinned compiler handles after adding the same transparent kernel definitions. A fresh complete native replay passed all 186 tests, reproduced both original packets and both revised sources byte for byte, and retained both budget refusals. A source-bound rebuild reproduced its exact exporter digest. These native results do not establish complete Lean acceptance or a measured overall speedup. The failed run, bounded diagnostics and new native records are retained separately. Locator: [proof-only follow-up evidence](../evidence/c4-carrier-kernel-replay-2026-11-13/proof-only-followup/README.md). All 126 governed statuses remain unchanged.

- **2026-11-13 — separate literal data elaboration from the full carrier checker.** Repeated checked row indices were shared without changing their explicit Fin bounds, and complete row obligations were partitioned into singleton decisions using the existing aggregation theorems. An exact Init-only data-prefix probe compiled successfully; the canonical emitter now places those unchanged data declarations in dedicated Init-only modules and keeps each substitution, packet and proof suffix in its checker module. Both actual generated data modules compiled in about 35 seconds with sampled peak RSS below 0.75 GB, and complete native replay passed 258 tests while reproducing both original packets and all four generated source files byte for byte. Import-binding controls and archived replay hashes cover the new files. The complete carrier proofs, named termination consumers and isolated compiled audit remain separate acceptance gates; all 126 governed statuses are unchanged. Locators: [shared-index diagnostic history](../evidence/c4-carrier-kernel-replay-2026-11-13/shared-index-row-checks/README.md), [split data and replay](../evidence/c4-carrier-kernel-replay-2026-11-13/split-data-replay/README.md).

- **2026-11-13 — complete focused kernel replay for the literal fixture-1 forward carrier.** The unchanged generated checker at `d21b4cb8e72e585317bcf5b26b2e4085cb2efad6` compiled all 520 individual rows, their aggregation, validity, original checker equality and finite-descendant conclusion in 1,521.163 seconds. A subsequent closed literal-type audit passed, with all six axiom records restricted to the three standard allowed axioms and all 37 recorded inputs unchanged. This is focused evidence with recorded cached dependencies, not the full isolated gate or a termination result. Fixture 0 and the composed nine-endpoint archive gates remain pending. The full Lean workflow receives a 180-minute allowance with its existing commands unchanged, based on the observed single-carrier work; earlier runner shutdowns are not relabeled as timeouts. Locator: [compiled fixture-1 evidence and scope](../evidence/c4-carrier-kernel-replay-2026-11-13/fixture1-compiled-d21b4cb/README.md). All 126 governed statuses remain unchanged.

- **2026-11-13 — isolate a named consumer conversion after both concrete carriers compile.** At exact source `6021f042056d3cb0f9717d2488144339721c2071`, both hosted formal gates reported successful compilation of Data0 and Data1, then failed at the fixture-1 `change` in `NamedForwardCarrier.check_checkedStates` with maximum recursion depth. A focused probe using the actual successful Data1 object reproduced the error; explicit simplification of only the named wrappers and finite-vector selectors compiled and passed its axiom audit at the default recursion setting. The production proof adopts that selector repair while preserving its statement and all carrier bytes. A separately retained local Data0 SIGKILL has no confirmed cause and no object; its prepared row-splitting fallback was not applied. The exact-source hosted native artifact independently verifies all 763 native input hashes and 258 tests, and a prepared nine-endpoint inspector passes 21 protocol tests. Full repaired production and isolated acceptance remain pending, and all 126 governed statuses stay unchanged. Locator: [consumer repair, evidence and scope](c4-named-termination-acceptance-2026-11-13.md).

- **2026-11-14 — an empty unused carrier slot can hide a production conversion failure.** PR #569 at `52614a3b5a7199b1d17cb7a0b435da71e1e80569` still failed at the fixture-1 consumer after both actual generated carriers compiled; the preceding focused probe had substituted an empty fixture-0 slot. The follow-up transports the existing checked theorem through explicit literal-substitution and local carrier-selection equalities, preserving all data and the declaration inventory. Complete production and isolated archive acceptance remain separate requirements. Locators: [production follow-up](c4-named-termination-acceptance-2026-11-13.md#production-follow-up--november-14), [current proof and acceptance plan](psc-next-steps-2026-11-14.md).

- **2026-11-14 — explicit carrier transport still needs a local elaboration allowance.** The full isolated run at `84f7b2b70adbd632c0e0cc06cbd246aee2020f70` compiled both generated carrier checkers, then exceeded default recursion at the fixture-1 local selector equality. Its successor uses generic matrix-vector selector lemmas for those local equalities and scopes the generated checkers' existing `maxRecDepth 200000` allowance to `check_checkedStates` alone. This supplies computation budget, not a premise or axiom; complete successor acceptance remains pending. Locator: [production attempts and replay boundary](c4-named-termination-acceptance-2026-11-13.md#production-follow-up--november-14), [failed full run](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/43568767809).

- **2026-11-18 — the seam correction is bounded from the source, can be positive at +1, and drops out of the endpoint branch.** (i) For any strict rank-two carrier, the one-track correction at order d lies between source-only numbers, computed as the minimum and maximum of cycle-weighted H1−H0 over invariant subgraphs of the cyclic bigram graph, one subgraph per interior f-cycle. Over the 2628 unit corpus members the maximum is 1 at +1 and 2 at −1, and 96 members have a positive ceiling at a root their determinant makes relevant. (ii) Negative control: `01/122/201` has det +1, K_{2,3} cyclic bigrams and one interior 4-cycle. Its literal full-box correction is +1 at every fourth root, confirmed by #601's scanner and by #602's literal-word constructor at powers 1–11 (power 12 refuses at the word cap). So "b_1 ≤ 0" is false where ε = +1 is forced. (iii) If the neutral defect has endpoint-coboundary form, a promotion-weighted endpoint functional κ̃ satisfies D_r = κ̃Π and κ̃A_C = εκ̃, so rank D_r ≤ g_{A_C^-}(ε) with no seam term. The column identity is checked symbolically on six literal boxes at both signs; the unweighted functional fails there. Lean (`PscVerif.NeutralRankSeam`, no `sorry`) checks the abstract core of (iii) — promotion equivariance, adjacency, the column identity, D = κ̃Π and the rank bound — and the `01/122/201` witness: its addresses, bigrams and the 4·[4∣n] trace. Everything is conditional on a strict component and pending independent review. No exclusion is proved. A second Lean round adds T6 (A·Π = Π·N from literal flattening) and D·N = εD from the endpoint form (`NeutralRankSeam`); the spectral step of the #601 cycle theorem via injectivity of the ZMod DFT, the per-copy orbit law and the ceiling of Lemma A (`SeamCycleSpectrum`); and, for `01/122/201`, irreducibility, exhaustion of interior addresses at k ≤ 4 and a single interior f-cycle of exact period 4 (`NeutralRankSeamCycle`). The transfer from a strict component, the endpoint form itself and periods above 4 stay unformalized. Locators: [seam ceiling note](c4-neutral-rank-seam-ceiling-2026-11-18.md), `proof/PscVerif/PscVerif/NeutralRankSeam.lean`, `NeutralRankSeamCycle.lean`, `SeamCycleSpectrum.lean`, [evidence](../evidence/seam-ceiling-2026-11-18/README.md).

- **2026-11-18 — unique strict partners are impossible at coincidence rank two (odd determinant), under the round-4 vertex-asymptote condition (NM_V).** Assume (NM_V), which holds when both endpoint maps are injective (round-4 Lemma A); without it, asymptotic periodic tilings can branch away from the origin. Suppose every tiling had exactly one partner in the strict component `Z` of Theorem W. Then `Z` is the graph of a continuous involution commuting with the flow and `Φ`. By (Z3) it sends a periodic vertex tiling to a vertex tiling. Asymptoticity and the connected Barge–Diamond eventual-range graph (Lemma 7(2)) propagate this to all of `ER`. The result is fixed-point-free involutions on its left and right letters, so `|L| = |R| = 2`, `β₁(ER) ≤ 1` and `dim H¹ ≤ 4`, against B15 Theorem 22. With (W4), the first projection `Z → Ω_σ` is therefore never injective for odd determinant under (NM_V); when both endpoint maps are bijective this holds at every determinant: the neutral unit, `(m,m,m)` case also needs multi-partner tilings. The finite counting is machine-checked; the tiling-space steps are written proofs. No strict system is excluded. Locator: [unique-partner exclusion](c4-unique-partner-exclusion-2026-11-18.md), `proof/PscVerif/PscVerif/UniquePartnerLetters.lean`.

- **2026-11-18 — under (NM_V), a strict joining at rank two is not a covering (odd determinant).** Round-4 Lemmas C and L, with (NM_V), make the left and right letters of vertex-type partners into regular simple graphs on `L` and on `R`. Their common degree is `n_v ≥ 1`. On three letters this leaves two cases:
  - `n_v = 1`, with `|L| = |R| = 2`. B15 Theorem 22 excludes this for odd determinant.
  - `n_v = 2`. A tiling's two vertex partners are then forced to be partners of each other. That gives three pairwise non-coincident tilings in one fibre, against rank two, at every determinant.

  The swap-closed `012/120/201` control is a triangle example, of rank at least 3. So for odd determinant under (NM_V) the joining is locally injective nowhere. The regular-graph count and the triangle lemma are in Lean; no strict system is excluded. Locator: [unique-partner note, Theorem UP′](c4-unique-partner-exclusion-2026-11-18.md), `proof/PscVerif/PscVerif/UniquePartnerLetters.lean`.

- **2026-11-18 — (NM_V) is decided exactly on the corpus, and holds on every unit member with `β₁(ER) ≥ 2`.** A new exact procedure decides zero-fibre asymptotes: two members are asymptotic iff no non-coincident overlap state reachable from a side branch of the central overlap chain lies on a cycle. The census covers 936 unit members with at least two periodic letters on both sides. (NM_V) holds on 888 and fails on 48 (24 left, 24 right), consistently with round-4 Lemma A. All 492 members with `β₁(ER) ≥ 2` satisfy it, and every failure has `β₁ ≤ 1`. An independent literal-word oracle confirms all 96 failing pairs. On the corpus, Theorems UP and UP′ therefore apply wherever odd-determinant rank two is not already excluded by B15 Theorem 22. Nothing new is excluded, since the corpus has no strict system. Locators: [unique-partner note, Scope on the corpus](c4-unique-partner-exclusion-2026-11-18.md), `kernel/psc/zero_fibre_asymptotes.mojo`, [evidence](../evidence/nmv-census-2026-11-18/README.md).
- **2026-11-18 — periodic partners after UP′: periodicity is available, zero-fibre anchoring and the contradiction are separate.** Barge–Diamond–Swanson §2 simultaneously periodicizes an asymptotic pair by one translation; finite-fibre lifting makes its common strict partner periodic too. At a branch normalized to zero, periodicity/zero-fibre membership is equivalent to persistent separation of the differing endpoint letters; on three letters Lean reduces this to their two-step images being unequal. If those letters merge, unshifted inflation collapses the two leaves, so compactness loses distinctness. Exact word/vector identities reconstruct the `1/012/21` (NM_V) failure. A connected `K₃,₂` finite partner model has repeated endpoint letters, degrees one and two, compatible co-partner equivalence, and no triangle; it is not a geometric strict-system realization. The `012/120/201` triangle remains a rank-at-least-three control. No C4 or PSC claim changes. Locator: [periodic-partner extraction](c4-periodic-partner-extraction-2026-11-18.md), `PscVerif.PeriodicPartner`, `PscVerif.PeriodicPartnerControls`.


- **2026-11-19 — the periodic-partner deductions are formalized conditionally; a fixed branch origin matters.** Lean now derives P/E/M, left/right transfer, exact-ray-to-metric asymptoticity, and their joint ternary classification from primitive local patch/endpoint laws and explicitly named BDS/R4 inputs. At a branch normalized to zero, unequal two-step endpoint images give a common periodic triple in the zero fibre; equal images give collapsing leaves and put all three original same-fibre points outside that fibre. This does not exclude a different translating periodicization from landing at zero. Branch uniqueness, expansion of a positive patch, metric convergence, and collision of existing cofinal limits are proved rather than assumed. Concrete models exercise compatible ray/metric contracts and preserve the failures without injectivity, finite fibres, strict expansion, or a positive seed radius. Neither the actual legal tiling hull nor a suitable-witness selection from (NM_V), Z3 and C(c) is supplied; no global rank-two contradiction or C4/PSC status changes. Locators: [conditional formalization and replay](c4-periodic-partner-formalization-2026-11-19.md), [pre-code source decision](c4-periodic-partner-formalization-stop-go-2026-11-19.md), `PscVerif.PeriodicPartnerDynamics`, `PeriodicPartnerCollapse`, `PeriodicPartnerReflection`, `PeriodicPartnerAsymptotic`, `PeriodicPartnerDichotomy`, `PeriodicPartnerModels`.
- **2026-11-19 — the legal tiling hull instantiates every local periodic-partner contract; realization is still imported.** Lean builds legal two-sided tilings by labelled half-open tiles for any substitution with a positive length eigenvector. It adds translation, literal inflation, endpoint and ray/window agreement predicates, and the exact-agreement ultrametric. It proves hull closure, `RightBranchLaws`, `AgreementData`, the ray-window and full-length common-tile laws, and the coincidence of metric and exact-ray asymptoticity. Lemma M and periodic non-merging hold on the hull with no external input. A growing legal seed yields a hull element, and Thue–Morse is checked. Recognizability, BDS, the Baker–Barge–Kwapisz realization with finite fibres, and (R4) remain fields of `PublishedInputs`, and the realization map is not constructed. No C4/PSC status changes. Locators: [hull instance](c4-tiling-hull-realization-2026-11-19.md), [source decision](c4-tiling-hull-realization-stop-go-2026-11-19.md), `PscVerif.PeriodicPartnerHull`.
- **2026-11-19 — witness selection under (NM_V) reduces to one residual, and the corpus populates it.** Lean proves Theorem S from local contracts (`RightBranchLaws`, `VertexLaws`, `BranchExistence`) and named inputs (BDS, R4, E1, NM_V). Every witness periodicizes to a triple that either branches at the origin, passes the two-step test and lies in `F₀` with vertex leaves, or branches strictly right of the origin on the collapsed pair of a non-injective endpoint map, with both leaves interior-type. A vertex leaf in the second case is excluded by (NM_V); `1/012/21` shows it is not excluded without it. The extended (NM_V) census decides interior–interior asymptotes in `F₀` exactly: 36 domain members, 12 in scope (`β₁ = 2`, NM_V). Every residual pair's origin tiles carry the collapsed pair, and all 36 members have determinant −1; both are observations, not theorems. Literal rays confirm one left and one right in-scope pair. Selection is therefore not available from (NM_V) alone, and the nonzero-fibre case is outside the census. No strict system is excluded; C4 and PSC remain open. Locators: [note](c4-witness-selection-2026-11-19.md), [source decision](c4-witness-selection-stop-go-2026-11-19.md), `PscVerif.PeriodicPartnerSelection`, `kernel/nmv_census.mojo`, `evidence/witness-selection-2026-11-19/`.
- **2026-11-19 — the eventual-range threshold for (NM_V) is three.** Every vertex-asymptote failure in PIP3 forces a noninjective endpoint map on its side and `β₁(ER) ≤ 2`. At equality the graph is complete two-by-three, with its two-letter side given by that map. The unimodular `01/210/1021` attains equality: a periodic vertex ray and the fixed interior tile address `(2;−1,0,1)` agree to the right of the first tile. Its reflection attains equality on the left. Lean checks the finite count, legal seams, interior address and common suffixes, and the exact overlap test and literal oracle replay the two orientations. The 48 failures at #611 remain corpus observations. The strict rank-two question on the borderline graphs remains open. Locator: [counterexample and rank bound](c4-nmv-eventual-range-2026-11-19.md).
- **2026-11-19 — directional selection anchors a strict witness at odd determinant and coincidence rank two.** A covering on a complete two-by-three range is impossible by row and column lifting, with only one injective endpoint map. With #615, Barge's bound and UP′, this supplies a multiple strict fibre without (NM_V). Returns to a singleton strict fibre on either tail yield recentered witnesses on both sides. Choose the injective endpoint direction and periodicize to obtain two vertex leaves and a common strict partner in the zero fibre. Lean checks the finite covering and endpoint deductions, the singleton-fibre convergence, and the local vertex and first-branch laws on the legal hull. On the complete range (W4) forces the noncoincidence relation among seams to be two disjoint three-vertex paths. Membership and propagation in the strict component require another argument. Locator: [covering exclusion, directional selection and seam relation](c4-complete-range-covering-2026-11-19.md).
- **2026-11-19 — a cohomology bound on Barge's stack quotient excludes odd-determinant rank-two strict systems.** Directional witnesses and (W4) put the periodic seam images into at most two groups of endpoint letters on each side. Normalized lifts of ratios of circle maps on the asymptotic rays evaluate on the eventual-range cycle space, and a local seam winding realizes each coordinate evaluation. The kernel has dimension three. On pullbacks from the quotient the evaluations factor through the grouped two-by-two cycle space of dimension at most one. The resulting dimension bound of four contradicts Barge's Theorem 22 on the quotient, whose dilation has cubic degree and odd norm and whose coincidence rank is two. The winding and quotient argument is written mathematics with explicit imports, and Lean checks the grouped cycle calculation. Even determinant and higher coincidence ranks remain. Locator: [stack quotient exclusion](c4-rank-two-stack-cycle-exclusion-2026-11-19.md).
- **2026-11-19 — geometric realization is constructed on the Lean hull; only finite fibres, BDS and recognizability stay imported.** Under `PisotData` (eigenvector `u`, `ℓ ⬝ u = 1`, contraction of `M` on `ker ℓ`) and bijective inflation, `G(T) = −x₀u − Σ Mᵏ π(cₖ)` converges and `T ↦ ([G(Tₙ)])ₙ` maps the hull into the solenoid of `M`. Lean proves the semiconjugacy with the (always bijective) solenoid shift, translation to the flow `(zₙ + [tβ⁻ⁿu])`, and (R4) at `0`; `publishedInputs` builds the old bundle from BDS and finite fibres alone. Pitfall avoided: the torus map alone semiconjugates to `M` on `ℝᵈ/ℤᵈ`, which is not injective for Thue–Morse (`det 0`), so the solenoid is necessary, not cosmetic. The contraction is not vacuous: `0 ↦ 011, 1 ↦ 100` admits no `PisotData`. The identification with BBK's `h_φ` (needed to quote their Theorem 4.2) is written, not checked. No C4/PSC status changes. Locators: [realization note](c4-geometric-realization-2026-11-19.md), [source decision](c4-geometric-realization-stop-go-2026-11-19.md), `PscVerif.PeriodicPartnerRealization`, `PeriodicPartnerRealizationModels`.
- **2026-11-19 — the even-determinant rank-two residue requires nilpotent incidence and an odd homoclinic winding.** The two-sheet stack covering forces both cohomology dimensions to equal four. Its rational pullback saturates the deck-invariant part, so the signed incidence identity gives `χ_M ≡ t³ (mod 2)`. The grouped cycle is a full square with opposite stack corners exchanged by the deck map. Its pure discrete factor has a periodic homoclinic pair with odd winding difference for the squared sheet function. Lean checks the finite support, crossing, phase constancy, and signed degree deductions. The corpus parity test retains 96 of 564 positive-cycle even cases, and their 288 literal left witnesses exclude a strict origin pair on each. The long-image control `1/2/10022221` passes parity and graph checks but has a literal left witness at level three. Even determinant beyond the corpus and higher coincidence ranks remain open. Locator: [even stack residue](c4-even-stack-residue-2026-11-19.md).

- **2026-11-19 — an unbounded literal family inside the even residue.** For `sigma_r=(1,2,100 2^r 1)` and every `r>=3`, explicit left witnesses for pairs `02,12,01` occur at levels `1,3,4`; the level-three prefixes have Parikh vector `(4,5,r+3)`. The new Lean bridge applies the existing cut-pair theorem to exclude every finite strict system for this family, with no geometric hypotheses. Every even `r>=4` is PIP3 with determinant two, nilpotent parity and complete square range by the separate written arithmetic/graph proof. The level-three formula fails at `r=2`, where finite replay gives a later witness. Locator: [family and verification boundary](c4-even-companion-family-2026-11-19.md).

- **2026-11-19 — grouped square does not mean complete original range.** The 96 nilpotent positive-cycle short-image controls have 84 complete original graphs and twelve incomplete ones: six `K2,3` minus an edge and six reflected graphs. `01/211/102` supplies the explicit incomplete control. Canonical Mojo and the independent Python oracle agree while retaining all 288 earlier literal witnesses. Locator: [exact shape table](c4-even-rank-two-investigation-2026-11-19.md#complete-ranges-and-the-finite-controls).

- **2026-11-19 — integral primitivity and unique solenoid halving do not create a fifth class.** Simple four- and six-cycles have grouped coefficients only `0,+1,-1` (Lean); integral cycle decomposition gives a written primitive-image consequence. An eight-cycle supplies the sharp coefficient-two control. Nilpotent incidence modulo two makes doubling bijective on the existing concrete solenoid, with inverse `H(z)_n=(M^3/2)z_(n+3)` (Lean). Neither fact rules out the stack deck map, which fixes the solenoid. The compatible `E direct-sum Z` model with pullback `(e,n)->(e,2n)` preserves the index-two winding obstruction; no geometric realization of that model is claimed. Locators: [seam integrality](c4-even-seam-integrality-2026-11-19.md), [solenoid halving](c4-even-solenoid-2026-11-19.md).
- **2026-11-19 — the Pisot contraction is derived from the characteristic polynomial; Tribonacci is the first PIP3 instance.** From `χ_M = (X − β) Q`, `Q(β) ≠ 0`, roots of `Q` in the open unit disc, Lean builds `u = Q(M)ℓ / (ℓ ⬝ Q(M)ℓ)` and bounds `‖Mⁿ v‖ ≤ Cρⁿ‖v‖` on `ker ℓ` by Gelfand's formula for the deflated matrix `B = M − β u ℓᵀ` over `ℂ`. The factorization itself follows from an irreducible rational `χ_M` (separable, so `β` is simple) and the Pisot root condition; `χ_M(β) = 0` comes from `ℓ`. Pitfall avoided: restricting `M` to `ker ℓ` would need a Banach-algebra structure on a subspace; the deflation keeps the computation in `Matrix α α ℂ`. Tribonacci `01/02/0` is proved PIP3 (primitive, irreducible over `ℚ`, `|μ|² = 1/τ`) and gets `PisotData`. Recognizability, BDS and finite fibres stay inputs; the census is not imported. No C4/PSC status changes. Locators: [contraction note](c4-pisot-contraction-2026-11-19.md), [source decision](c4-pisot-contraction-stop-go-2026-11-19.md), `PscVerif.PeriodicPartnerSpectral`, `PeriodicPartnerSpectralModels`.

- **2026-11-19 — the solenoid topology retains actual information from past levels.** The existing integer torus is compact Hausdorff. Its inverse limit is closed in the countable product, with a shift homeomorphism and jointly continuous target flow. In the full integer chart for Thue–Morse, translating a legal period-two seed tiling by two preserves the origin cut and the depth-zero class. Depth one changes by the class of `(1/2, 1/2)`. The hull control uses bijective inflation, and continuity on the ordinary hull and finite fibres remain separate. Locator: [realization target topology](c4-geometric-realization-topology-2026-11-19.md).
- **2026-11-19 — the census is in Lean: 4,554 PIP3 members, each with the derived contraction.** A Boolean certificate on integer data (`p(±1) < 0`, rational-root irreducibility, `M⁵ > 0`, a dyadic bracket `β > max(1, |D|)`, positive lower bounds for `β ℓⱼ`) is proved sound: it builds the `LengthSubst`, its PIP3 membership and `PisotData`. A rejection certificate (`p(±1) ≥ 0`, an integer root, or `p(|D|) ≥ 0` with `|D| ≥ 2`) is proved incompatible with PIP3 through Jury's test in the converse direction. The kernel evaluates both on all 59,319 specimens (`decide +kernel`, standard axioms): 4,554 accepted, the rest refuted, so `census` is an iff. Pitfalls avoided: Perron–Frobenius is replaced by `ℓ = 𝟙ᵀ Q(M)` and a per-specimen bound; primitivity never decides a rejection, so Wielandt is not needed; one kernel evaluation of the whole enumeration exceeds 13 GB, so it is split by first image. Recognizability, BDS and finite fibres stay inputs. No C4/PSC status changes. Locators: [census note](c4-pisot-census-2026-11-19.md), [source decision](c4-pisot-census-stop-go-2026-11-19.md), `PscVerif.PeriodicPartnerSpectralCertificate`, `PeriodicPartnerSpectralCensus`.

- **2026-11-19 — ordinary local topology needs an open quotient, and its source metric must remain separate.** Fixed translations are homeomorphisms in the exact-agreement metric, but every nonempty translation orbit is discontinuous in time there. The chart `(t,T) -> T-t` gives a separate ordinary hull; its saturation by fixed fibre shifts proves it is an open quotient, and the explicit small-translation/window basis identifies the topology. Joint translation continuity descends through `id x chart`; the product of an arbitrary quotient would not suffice. Inflation descends through `(t,T) -> (beta*t,inflate T)`. For the concrete realization, flow equivariance yields an iff between ordinary-hull continuity and exact-source continuity, leaving both unproved without the remaining transverse argument. Bare bijectivity of inflation supplies no continuous inverse. No compactness, recognizability, finite-fibre or C4/PSC conclusion follows. Locators: [formalization and evidence](c4-ordinary-hull-topology-2026-11-19.md), [source decision](c4-ordinary-hull-topology-stop-go-2026-11-19.md).

- **2026-11-19 — stale issue descriptions require acceptance-level reconciliation.** The #452 written family entry proof was already merged through #577; integrated-head runs 43864432132, 43864432245 and 43864432043 all succeeded at `59adf93f61ea5b7cecc78526b2099fa410c36bc0`. Its governed record is now reconciled at the unchanged chamber/source scope, preserving partial Lean coverage, human-review debt and the earlier failed integration. #43/#85 remain open. #46's old collar-radius census is withdrawn, while the legacy `FiniteCollarDeath` identifier still binds actual finite separation/collapse/pump-persistence controls, so its evidence scope is clarified instead of blanket retirement. #2/#151 retain concrete export/module remainders. The manuscript auditor now rejects the three demonstrated missing stale formulations and separates explicitly preserved historical roots from live scans. Locator: [issue audit and remediation](issue-audit-remediation-2026-11-19.md).

- **2026-11-12 — a byte-exact N2 slice can compose only over a proved update schedule.** The new trace theorem consumes a per-entry readiness relation. Deriving that relation from loop back edges and the runtime ABI remains open. Locator [projected update sequence](../proof/WordCounters/N2MachineSlice.md#projected-update-sequence).
- **2026-11-14 — redirect the parameterized named-fixture root-nullity proposal.** For `sigma_k=(1,0 1^k 2,001)`, `k>=1`, exact hand algebra verifies nonunit PIP, while `k>=2` has depth-1/2/3 pairwise prefix witnesses using the existing Lemma L_y and prefix-transfer mechanism (simultaneous depth two for `k>=3`); these independently checked identities are not Lean-compiled acceptance. The common-suffix companion has immediate terminal coincidence. Stop a redundant root-loss search; any further family target is finite actual `ChildNC` reachability of seed `01/10`, conditional on prior-coverage/conjugacy screening. Matching the beta polynomial does not identify the source substitution, and no family or universal PDS/PSC claim is promoted. Locator: [proportional stop/go and exact hypotheses](c4-parameter-family-stop-go-2026-11-14.md).

- **2026-11-14 — local resource-limited selector checks do not determine production acceptance.** The unchanged fixture-0 replay received SIGKILL without an object or confirmed cause; two conditional full-data probes hit their owned 180-second limits, and a single instrumented retry hit its explicit 1 GiB interpreter memory limit. No local recursion error or axiom audit resulted. Preserve all outcomes as inconclusive while the unchanged published candidate receives hosted verification. Locator: [original diagnostic history and scope](../evidence/c4-followup-2026-11-14/README.md).

- **2026-11-14 — sharpen the family identification screen before new machinery.** The published trace-at-most-two result already covers the candidate's first two PDS cases, so the substantive infinite extension starts at `k>=3`. Elementary endpoint cycles rule out nonerasing one-step intertwiners with the standard beta-substitution in both directions, and hence a literal one-step morphism factorization shortcut. These hand-checked identities do not establish dynamical nonconjugacy; powers, shifted words and return recodings remain unresolved. Locator: [five-source review and precise endpoint obstruction](c4-parameter-family-stop-go-2026-11-14.md#prior-coverage-and-conjugacy-screen).

- **2026-11-14 — the repaired full production consumer passes at its own source.** Full isolated run `43570948335`, job `132374993676`, attempt 1, succeeds at `8a6bd5732fefba94ad4fef5df2333065c1302452` / tree `a7dcb3ebf30f3bb686d8f1beb3545dec26df8448`. The untouched retained audit artifact confirms 11,322 compiled constants, 7,273 theorems, all 3,597 named proofs and 41 explicit declarations under the unchanged axiom allowlist. A preliminary wrapper-log normalization refusal was caused by one BOM-prefixed timestamp and is preserved separately; the original artifact parses successfully without parser changes. Original nine-endpoint archive acceptance remains its own gate. Locator: [source-bound compiled verification and diagnostic history](../evidence/c4-followup-2026-11-14/README.md#exact-source-full-lean-acceptance).

- **2026-11-14 — a recent compatible-order criterion does not bypass the nonunit family obligation.** Gohlke–Mitchell–Rust–Samuel (2026), Corollary 6.5, requires unimodularity and an envelope-volume bound; the proposed family's determinant is `2`. Its Question 8.5 does not supply automatic ordering transfer. The bounded six-source screen found no applicable all-parameter import and supports proceeding with the scoped finite-forward-closure target, without claiming exhaustive noncoverage or dynamical nonconjugacy. Locator: [completed proportional review](c4-parameter-family-stop-go-2026-11-14.md#proportional-primary-source-review).

- **2026-11-14 — preserve terminal coincidence children when planning the family carrier.** The complete hand-checked first reductions of `01/10` and `12/21` retain the actual ordered swap children, all singleton diagonal occurrences and the irreducible pair `(1^k2001,0101^k2)`. `ChildNC` requires a noncoincident parent, not a noncoincident target. The reachable swap two-cycle has immediate coincidence exits; it demonstrates why an available coincidence path does not force every selected walk to end. These are uncompiled starting identities, not a complete family carrier or a nonproductive strict component. Locator: [exact rows and prefix proof](c4-parameter-family-stop-go-2026-11-14.md#first-actual-child-rows-and-the-path-quantifier).

- **2026-11-14 — both original named archives reach nine-endpoint termination acceptance.** At the same frozen `8a6bd5732fefba94ad4fef5df2333065c1302452` source and `a7dcb3ebf30f3bb686d8f1beb3545dec26df8448` tree, run `43570948106`, job `132374993239`, attempt 1, succeeds; the unchanged prepared inspector accepts both literal fixtures at all nine endpoints, independently checks both wrong-typed termination controls and verifies all 32 rejected native mutations. The 19,278,227-byte original ZIP has provider-matching SHA-256 `d948ee6722572efa3d6d33183bcfc80778ec1c7a35b8ec60213b302803e4123f` and is retained as exact contiguous parts. The result covers ordered swap seeds and their actual descendants, with the existing finite-reachability/productivity meaning; it does not supply arbitrary starting blocks, all-walk termination or a universal C4/PSC result. Earlier failed attempts and local resource limits retain their original scope. Locator: [complete source-bound acceptance and original artifact](../evidence/c4-followup-2026-11-14/README.md#exact-source-original-archive-acceptance).

- **2026-11-14 — the C4 parameter family has a repeating ordered forward carrier.** The 25 word templates and their swaps close under every actual `ChildNC` occurrence for `k≥5` by symbolic affine row replay. Independent exact scans close the boundary cases `k=2,3,4`. The (k=3) parent `01110111201112 / 11120111200111` refutes substituting three directly into the template. Locator: [family forward carrier and replay](c4-parameter-family-carrier-2026-11-14.md).

- **2026-11-14 — bind the family carrier to actual reduction and preserve the sharp exit threshold.** The new governed Lean source supplies `IsBlock`, complete `red_unique` rows, finite reachability and direct productivity for `sigma_k=(1,01^k2,001)`, `k>=2`. A literal seven-edge path at `k=2` reaches `010112/200111`, whose only child is noncoincident; immediate exits therefore retain the `k>=3` premise. The former standalone word module was outside the full-library hosted audit, so its earlier broad green CI is not reused as formal acceptance. The family now has explicit source-isolated endpoint and full-library gates; publication-time compilation status and failed/inconclusive local attempts are preserved in the [family packet](../evidence/c4-family-termination-2026-11-14/README.md). No universal claim status changes.

- **2026-11-14 — the literal family's arithmetic and full-factor spectral inputs compile.** The actual incidence has positive square, irreducible characteristic polynomial `X^3-kX^2-2X-2`, an irrational expanding root above two, positive left eigenvector `(beta,beta^2,beta+2)`, and other roots of squared modulus `2/beta`. The combined endpoint uses the accepted seed termination for `k>=2`; its spectral consequence uses an explicitly external published theorem and a separate aperiodicity/FLC account. The `k=0` Lean control refutes extending the root-above-two endpoint, without overstating it as a standalone non-Pisot theorem. Locator: [family spectral closure and formal boundary](c4-family-spectral-closure-2026-11-14.md).

- **2026-11-14 — single-seed full-factor termination needs diagonal accounting and path truncation.** The generic Lean equivalence adds only finitely many singleton diagonals to terminal-child reachability, and stops a full path at its first coincidence. Full and terminal reachable sets are unequal even for Fibonacci. An identity-substitution control has finite factors without productivity. These controls prevent replacing the exact full-iterate condition by either finiteness alone or equality of the two carriers. Locator: [compiled correspondence and controls](../proof/PscVerif/PscVerif/TerminationFactors.lean).

- **2026-11-14 — generic productivity does not supply a finite balanced-pair carrier.** For `0->00001,1->011`, the common initial letter gives every noncoincident block an immediate diagonal child, but the degree-two defect expands by seven against a maximum image-length factor five. A maximal defect-to-length ratio rules out every finite actual carrier of `01/10`. The control is non-Pisot: both incidence roots exceed one. The accepted packing argument separately requires a fixed factor-length bound to obtain positive cut density; a finite graph of overlap types does not provide that bound. This is no independence claim inside PIP. The private replay lost its terminal exit receipt, so the retained object/profile is not credited as a terminal source build; the independent audit and hosted source gate retain their own status. Locator: [universal closure review, exact control and verification boundary](psc-universal-closure-review-2026-11-14.md).

- **2026-11-14 — the parent full-library audit completes before the next proof increment.** At exact PR #573 source `6bf0b9704501eb763cbb4323c3fd1f939d6f11c8`, full isolated run `43630544688`, job `132555946132`, passed 9,053 build jobs and the unchanged audit reached 11,937 declarations, 7,819 theorems and all 3,822 named proofs. The original 112,748-byte artifact matches the provider SHA-256 and was checked against the parent inventory again after workspace recovery. The archive contains the audit log only; exact source binding is supplied by provider metadata and the checkout/job log. This acceptance is not transferred to the new source. Locator: [original parent artifact and replay](../evidence/bh-finite-reachability-2026-11-14/README.md#accepted-parent-source).

- **2026-11-14 — turn a finite actual overlap carrier with integral-zero hits into a word-length bound.** The new conditional Lean draft retains literal marks through each selected path, pads finite path depths to a common depth, and obtains a balanced cut inside any purportedly oversized irreducible factor. Actual parent-mark decomposition derives all-generation coverage from seed coverage and complete `InteriorStep` closure. No finite word carrier or factor bound is supplied as a premise. The genuine `021/120` control separates physical zero from integral zero. The proof follows the established bounded-gap principle; it does not construct a universal Pisot packet carrier or prove universal hitting. Source compilation and exact-type acceptance remain separate from this reconstructed draft. Locator: [pre-code review, derivation and scope](bh-finite-reachability-stop-go-2026-11-14.md).

- **2026-11-14 — reduce the positive four-run A1′ tail to explicit boundary witnesses.** After the cited existing crossing/factor reductions, the necessary Pisot inequality leaves two `Z=3` infinite layers and nine `Z=4` literals. Exact six-level marked paths cover broader arbitrary-middle versions of the two infinite layers; three uniform three-level word patterns cover all nine literals and additional non-Pisot parameters without extending the Pisot assertion. The actual `Z=3` incidence arithmetic has a common guarded `j=1/2` proof target and a `j=3` unit-root control. These drafts were restored after an executor reset and still require source-bound compilation; universal A1′ and PSC remain open. Locator: [primary-source screen, parameter reduction and literal addresses](p1a-minimal-z3-tail-stop-go-2026-11-14.md).

- **2026-11-14 — complete the restored BH and A1′ development proofs at their exact scopes.** Ordinary pinned compilation now succeeds for occurrence ancestry, the bounded-gap bridge, their finite closed-carrier consumer, the literal A1′ witnesses and their actual incidence arithmetic. Independent type/ownership audits accept 26 endpoints, reject 52 wrong-type or missing-declaration controls and inspect all 294 owned declarations, including 229 theorems. The initial-letter map `(y,o,o)` upgrades each residual-pair witness to shared simultaneous prefixes for all letters at common depths seven/seven/four. This is local compiled acceptance; the isolated published-source and whole-library workflows remain separate. Earlier failed and interrupted outcomes retain their historical status, and all 126 governed claims are unchanged. Locator: [original development receipts and replay boundary](../evidence/bh-finite-reachability-2026-11-14/README.md).

- **2026-11-14 — sharpen the selected crossing and retain a broader hand witness without promotion.** In the `a=r+1` four-run reduction, the Phi6 point is `t=a`, not the first common point: `t=1` already has next letters `(z,z)`. Independent inspection confirms the later `(y,y)` point and proper factor meet the existing lemma. A separate three-step identity works for the ordered `r=1`, `a>=2,c>=1,Delta>=2` family with positive y-runs; its exact addresses and guards are recorded, but it is outside the current compiled endpoint scope. Locator: [selected points and the retained larger identity](p1a-minimal-z3-tail-stop-go-2026-11-14.md).

- **2026-11-14 — preserve selected Class-C boundary exits without inferring complete hitting.** For the literal plus-boundary family with `d>=7`, a recovered hand calculation gives alternating paths `P_j -> Q_(j-1)` and `Q_j -> P_(j-1)` for `0<=j<=2d-5`, with a diagonal base exit, plus explicit three-edge and eight-edge exits from the previously seed-reachable `A_0` and `A_4`. The coordinate map preserves full integral offsets and the stated ordinal guards keep every edge literal and strict. This is uncompiled recovery only; it supplies neither complete child closure nor paths from every descendant. Locator: [complete hypotheses, ordinals and retained hand calculation](class-c-boundary-selected-paths-2026-11-14.md).

- **2026-11-14 — repair an inherited missing evidence manifest without changing its payload.** The staged integrity guard found that `c4-family-termination-2026-11-14` lacked its top-level `SHA256SUMS`; the new BH/A1′ packet's checksum and tracked-file checks passed. All nine older packet files were verified byte-identical to published `6bf0b970` before adding their manifest. No earlier failed, pending or successful receipt was changed. Locator: [predecessor manifest](../evidence/c4-family-termination-2026-11-14/SHA256SUMS), [recorded initial guard outcome](../evidence/bh-finite-reachability-2026-11-14/development/source-checks/final-source-checks.json).
- **2026-11-14 — finite strict systems can be decided one substitution at a time.** The cyclic first-factor root supplies aligned periodic rays. An actual reached overlap with no descendant common vertex expands into arbitrarily long vertex-free intervals on those rays; both left and right endpoints count. In the other direction, finite common-boundary depth on a diagonal-free root bounds every consecutive-cut factor and yields one-step literal closure by taking all phases. This leaves the uniform ternary disjunction open and does not extract a strict system from arbitrary failure. Locator: [derivation and exact replay](c4-periodic-ray-decision-2026-11-14.md).
- **2026-11-14 — finite strict systems can be decided one substitution at a time.** The cyclic first-factor root supplies aligned periodic rays. An actual reached overlap with no descendant common vertex expands into arbitrarily long vertex-free intervals on those rays; both left and right endpoints count. In the other direction, finite common-boundary depth on a diagonal-free root bounds every consecutive-cut factor and yields one-step literal closure by taking all phases. This leaves the uniform ternary disjunction open and does not extract a strict system from arbitrary failure. Locator: [derivation and exact replay](c4-periodic-ray-decision-2026-11-14.md).

- **2026-11-14 — periodic-ray closure has a third obstruction in a fixed hub phase.** A common start in a literal level-`n` image must place the hub on the initial track toggled by the phase times `n`. Complete graph reachability with that side bit gives a third finite test and the converse reconstructs a fully closed flat system from the bounded-gap rays. For phase one, an ordered odd closed walk that can reach an aligned start is forbidden by its two opposite parities. The productive controls `01/12/021` and `1/02/002` show forbidden starts at depths 3 and 5, before the first diagonal of their selected letter roots at depths 4 and 7. Locator: [phase-aware periodic rays](c4-phase-aligned-rays-2026-11-14.md).

- **2026-11-14 — a finite strict ternary PIP component is primitive after track-swap normalization.** Matching actual overlaps across two states encloses the same complete factor at the same depth, so cyclic classes cannot share an overlap type. Child and overlap periods agree. The sole nonconstant unordered endpoint cycle is type E with a fixed hub. Its genuine complementary coincidence witness supplies a repeated overlap at equal depth, identifying the two consecutive classes. Ordered period two remains possible as a graph alternative and forces a hub flip at each end. The two reducible controls preserve the normalized and ordered distinction; synthetic imprimitive Parikh templates do not realize a ternary PIP carrier. Locator: [period theorem and literal replay](c4-strict-component-period-2026-11-14.md).

- **2026-11-14 — both newborn seam orientations fail on an unbounded determinant family.** For `1/(0 1^k 2)/(0^r 1)`, for every Pisot parameter ($k\ge r\ge2$ or $(k,r)=(1,2)$), a left witness on `1,2` and an explicit right witness on `0,1` restrict the terminal pair to `1,2`. The remaining seams require two source-image boundaries or an internal column with unequal zeroth and second coordinates modulo $r$. This excludes all finite strict components for the family, regardless of phase. Local survivors are retained for a nonsingular reducible strict system and a productive PIP seed. Locator: [family exclusion and replay](c4-bilateral-newborn-family-2026-11-14.md).

- **2026-11-14 — determinant-three termination needs a separate small-parameter carrier.** For `1/(0 1^k 2)/0001`, every Pisot parameter has a finite productive `01/10` carrier. At `k=3` the complete ordered graph has 587 states, with some requiring two substitutions to meet a coincidence. For `k>=9` a 29-row symbolic table (two rows terminalized) bounds the full ordered graph by 57 and supplies a diagonal in every noncoincident row. The affine alignment has a zero-length span at `k=8`, so the literal boundary replay covers that parameter as well. Locator: [symbolic closure and ordered replay](c4-determinant-three-carrier-2026-11-14.md).

- **2026-11-14 — a balanced partition suffices to bound actual irreducible factors.** The complete Parikh-cut factorization refines every balanced partition, so a symbolic family of bounded balanced blocks can supply the forward length bound without a symbolic irreducibility check. For `1/(0 1^k 2)/(0^r 1)` with `r>=4,k>=r+3`, 30 bivariate templates give bound `(r+2)(k+4)`. Bilateral strict-system exclusion then gives coincidence for every factor. One repeat vanishes at `k=r+3` and becomes negative off the proved region. Locator: [two-parameter partition and literal controls](c4-two-parameter-carrier-2026-11-14.md).
- **2026-11-20 — a vertex-type common partner forces a permutation.** In the origin case (A) of Theorem S, if the common partner also has a vertex at the origin, (Z2) at level zero and periodicity make the three end letters distinct and periodic, so `g_R` is a permutation. Right (NM_V) then holds and case (B) is empty on that side, so a non-injective side carries only interior-partner origin witnesses or case (B). Determinant-free; relevant to the even residue. The `K_{3,2}` seam control realizes the configuration. No strict system is excluded. Locators: [note](c4-vertex-partner-2026-11-20.md), `PscVerif.PeriodicPartnerVertexPartner`.

- **2026-11-20 — expanding an audit inside a provenance-bound workflow invalidates the historical contract.** PR #626's original `boundary-sync.yml` command change produced four Class-D acceptance failures. Restore the accepted command and run the broader live/history audit in a separate workflow that checks out the exact PR head. The 94 focused regressions pass without editing validators, hashes or archives. Preserve the source-identical #452 accepted written theorem and the newly merged small-member and vertex-partner work when regenerating the conflicted ledgers. Locator: [integration repair and evidence boundaries](issue-audit-remediation-2026-11-19.md#november-20-integration-and-ci-repair).

- **2026-11-20 — opposite sheets force an odd winding along the grouped seam pair.** The group crossing lemmas and normalized circle lifts reduce the parity calculation to a half-turn at zero. A compactly supported phase with winding one shows that the two tail limits alone allow this parity. The transfer through the actual stack quotient and the cubic obstruction are separate obligations. [Derivation and control](c4-homoclinic-winding-2026-11-20.md)

- **2026-11-20 — a periodic finite difference cannot occur in the original hull at nilpotent incidence modulo two.** The ordered word expansion sends a difference to twice its minimum degree, while common padding preserves it. Period doubling has a literal common-padding pair and fails the parity hypothesis. The fixed-seam ray relation reduces to equality of the corresponding endpoint letter. A separate uniform cut for `1/2/(1 0^m 2^r 1)`, `0<m<r`, gives strict-system exclusion on a companion family with unbounded even determinant. The winding of a general unordered stack factor remains open. [Literal proofs and controls](c4-literal-periodic-defect-2026-11-20.md)

- **2026-11-20 — the odd stack winding gives a marked-tile count and a modulo-four seam test.** On the eventual rank-one quotient incidence modulo two, equal integer marked counts force equal common-padding words. For a distinct pair the marked imbalance determines its parity vector. A balanced original seam cycle through a singleton corner has weighted marked count two modulo four, ruling out a sum of independent original-ray contributions. An equivariant transfer from original letter counts leaves the joint boundary term as the only source of winding parity. The cubic exclusion still needs the actual reblocking boundary calculation. [Marked counts and controls](c4-homoclinic-winding-counts-2026-11-20.md)

- **2026-11-20 — proper return words retain the entire original seam cycle.** Their signed count column is fixed by return incidence and flattens to zero original counts. Adjacent-pair readouts recover every integer seam weight. In the cubic case the columns exhaust the fixed return lattice and hence the eventual count image modulo powers of two under original nilpotence. In the rank-two stack geometry, counting inflated stack tiles containing a twin vertex reads the selected marker coefficient times the odd winding. The Thue–Morse marker `0.0` gives `(1,1,1,−2)` with total count one, and the irreducible cubic companion retains a return cycle while its strong coincidence excludes the strict residue. [Derivation, Lean endpoints and controls](c4-return-seam-boundary-2026-11-20.md)
- **2026-11-20 — the even-incidence tail argument is checked in Lean.** For a substitution whose images have even letter counts and `1 ≤ β`, two inflation-fixed tilings that agree beyond common vertices on both sides are equal, and two with a vertex at the origin that agree beyond a common vertex agree on `(0, ∞)`. The bridge extracts placed words between vertices, proves their uniqueness, decomposes the inflated word with pads, and applies `eq_of_common_padding`. `LengthSubst.pow` and `inflate_pow` give the hull versions at a common period. The identification of image counts with columns of `Mⁿ` is not formalized. No strict system is excluded. Locators: [note](c4-even-tails-2026-11-20.md), `PscVerif.PeriodicPartnerEvenTails`.
- **2026-11-20 — even-incidence tails: gaps closed; one route to the even residue attempted.** Lean now proves that image counts of `σⁿ` are the columns of `Mⁿ` and that `M^j ≡ 0 (mod 2)` makes every image of `σ^(jp)` even. It adds the left-tail origin theorem and states the hull theorems directly under nilpotence modulo two. A route to the even-determinant residue through least `𝔽₂` defect degrees of strict bigons reduces to `λ N³ ≡ 0 (mod 2)`. That is satisfiable because `N` is singular modulo two by (W3). The square of Thue–Morse (incidence `≡ 0 mod 2`, strict bigons `(01,10),(10,01)`) shows mod-2 data alone cannot exclude a strict system. The residue stays open. Locators: [note](c4-even-tails-2026-11-20.md), `PscVerif.PeriodicPartnerEvenTails`.
- **2026-11-20 — a second route to the even residue, through mod-2 cohomology, also stops at Thue–Morse.** With proper presentations, `H¹(X; 𝔽₂) ≅ H¹(Y; 𝔽₂) ≅ 𝔽₂`. The transfer sequence of the deck involution gives `p* = 0` mod 2, a transfer isomorphism and `[z] mod 2` as generator. Nilpotence gives `H¹(Ω; 𝔽₂) ≅ H¹(ER; 𝔽₂)`. Thue–Morse over period doubling realizes all of this (Lean: `periodDoubling_mod_two_fixed_line`), so mod-2 cohomology cannot exclude the residue. The remaining input is the geometry of the non-injective factor `Ω → X` from the irreducible cubic. Locator: [note](c4-even-tails-2026-11-20.md).
- **2026-11-20 — ordered word products separate the periodic lifts of a nonunit cubic stack.** Insert original cuts into the proper return and stack graphs. In each higher tensor degree the conjugate norm of a dilation monomial is a strict power of the common root norm, so the edge and tensor operators have disjoint spectra. The unique equivariant product labels then agree under flattening and stack projection. Theorem NI(2) and (W4) supply distinct periodic lifts with one stack image and common vertices in both directions, while the word products force equality on every bracketed interval. This is a written rank-two nonunit strict-system exclusion with finite Lean checks and independent review pending. [Proof, scope and controls](c4-nonunit-stack-word-rigidity-2026-11-20.md)
- **2026-11-20 — the nonunit stack word rigidity (#633) is checked against Barge's text; its core is rank-free.** Theorem 12, the §4 letter morphism and Proposition 19 were re-read verbatim; none needs unimodularity, odd norm or rank two. Every step of #633 holds, with two clarifications on applying the imports: Theorem 12 is applied to the proper return substitution, and rank two enters through (W1)'s swap symmetry. The core lemma never uses the rank: tilings with the same stack image agree between common raw vertices. In the nonunit case, two periodic fibre-mates with dense eventual coincidence are therefore equal. With NI(2)/NI(4) and the (W4) limit, any nonunit strict system forces `cr ≥ 3`. Higher rank then reduces to producing such a dense coincidence. No new exclusion is claimed. Locators: [review](c4-stack-rigidity-review-2026-11-20.md), [#633 note](c4-nonunit-stack-word-rigidity-2026-11-20.md).
- **2026-11-21 — the stack relation is trivial for nonunit ternary Pisot hulls; rank two reduces to twin vertices.** Written, single prover. For `T ≈_s T′` the level-`k` coincidence regions `J_k` grow with `k`, their union is dense (Barge's definition and Theorem 4(3)), and each is an interval by #633's Lemma SR. So the union is ℝ and Theorem 4(7) gives `T = T′`. At `cr = 2`, Barge's Lemmas 13–14 and Theorem 17 then apply with no strict system assumed: a continuous twin involution and a double cover of a pure discrete hull. If some tiling shares a vertex with its twin, the blocks between common vertices form a finite strict system, which the rank-two exclusions forbid. So the nonunit rank-two case reduces to showing that twins share a vertex. Higher rank and unit determinant are not covered. Locator: [note](c4-nonunit-trivial-stack-2026-11-21.md).
- **2026-11-21 — nonunit rank two is excluded when an endpoint map is injective.** Written, with a Lean finite core. At nonunit rank two the twin map is continuous and its twins share no vertex (trivial-stack note). Two seams sharing a ray have twins sharing a half-line. With an injective endpoint map, Lemma A puts their branch at the origin, giving a twin a vertex there, a contradiction. So `g_L` injective forces `|R| ≤ 1` and `g_R` injective forces `|L| ≤ 1`. The nonunit rank-two residue is a single-edge `ER` or both endpoint maps non-injective, where twins branch on the collapsed pair (case (B) of Theorem S). Locators: [note](c4-nonunit-twin-endpoint-2026-11-21.md), `PscVerif.PeriodicPartnerTwinEndpoint`.

- **2026-11-20 — the odd winding imposes an original-word marker law on twin pairs.** Removing the original marker from the pulled-back sheet phase gives a continuous square root. The opposite-seam equations and the connected original seam graph identify its normalized endpoint signs. On balanced intervals, the raw marker difference must be `1 + first-group bit + last-group bit` modulo two. The independent exact replay refutes all 540 singleton groupings of the 96 short-image residues, with maximum selected prefix 5,038. Lean checks the finite cancellation, endpoint gluing and a literal cubic violation. Beyond-corpus witness existence remains open. [Marker law and replay](c4-original-marker-parity-2026-11-20.md)

- **2026-11-20 — the companion family's equal-run boundary has a level-four witness.** The old level-three first cut reaches `1` at `m=r`. At level four the two explicit prefixes have counts `(m²+m,3m+1,m²+m+1)` and both next letters are `2`. The checked word identity and existing all-pair criterion cover all equal positive runs independently of the stack argument. [Equal-run derivation](c4-literal-periodic-defect-2026-11-20.md#the-equal-run-boundary)

- **2026-11-20 — the C4 marker test on a prescribed periodic seam pair has a finite decision at every level.** Mod-two nilpotence cancels the internal image rows through a six-phase correction. The exact Parikh automaton then needs only the last letters and one marker bit in addition to the phase and current letters. The two origin tests imply the condition on all balanced intervals of the pair. A positive incidence family `tJ+E₀₁+E₁₂` with even `t≥4` has a violating `021/120` cut at length three. Swapping two letters preserves the incidence and defeats that witness. Complementary Thue–Morse blocks satisfy the law at all even lengths. [Proof, Lean endpoints and controls](c4-marker-reachability-2026-11-20.md)

- **2026-11-20 — the reordered marker family still violates the law beyond its calibrated third cut.** At `t = 4` the right cut at length 25 has matching last groups and the left cut at length 5 has an odd marker difference with even required parity. The Mojo product exports literal addresses and checks target-free closure certificates for the complementary Thue–Morse controls. [Decision and replay](c4-marker-reachability-2026-11-20.md#executable-decision-and-certificate)
- **2026-11-21 — the nonunit rank-two residue, with no strict system assumed, is `K₂,₂` with nilpotent incidence modulo two.** Written, with an exact Mojo replay. The twin involution is free on `Fix(Φⁿ)`, so `tr(Mⁿ) − #Fix(gⁿ) − #Fix(g_Rⁿ) + #{fixed legal words}` is even for all `n`. Theorem H3 already excludes a tree `ER`, so the single-edge case listed as open in the twin-endpoint note was not open (corrected there). With Theorem E this forces `ER = K₂,₂`, both endpoint maps non-injective, and `χ_M ≡ t³` or `t(t+1)²` modulo two. The covering argument of the even-residue note (#619) uses its strict system only for `dim H¹(X) ≤ 4`, which `K₂,₂` now supplies; it removes `t(t+1)²`, which the trace cannot see. Corpus: 1,926 nonunit classes, 72 survive the count, 24 are nilpotent, all pure discrete, so these conditions cannot close the case. The even-tail theorem does not apply as it stands: among the four seams and their twins no two agree on both tails. The parity is the trace of Theorem P+'s divisor condition in equality form; do not build a second divisor search. Tooling: Tribonacci has `00` legal, so its count at `n = 3` is 6, not 5. Locators: [note](c4-nonunit-rank-two-residue-2026-11-21.md), `kernel/psc/twin_fixed_points.mojo`.

- **2026-11-18 — FC2 orientation module: Lemma Z de-duplicated against round 4, and FC2 (2) on PIP3 in integer form with Barge–Diamond as a named hypothesis.** The module's own proof of the injectivity of `ℓ` on `ℤ^d` (`eq_zero_of_length_eq_zero`, `det_incZ_ne_zero_of_irreducible`, `lenHom_injective_of_pisot`, through contraction data and `det M ≠ 0`) is removed in favour of round 4's `Psc.GeometricFLemmas.lenHom_eq_zero_iff` (weaker hypotheses), through the wrapper `lenHom_zero_of_pos_eigen`; the 2026-11-17 entries naming the removed declarations describe the module as merged in #599. New `fc2_pip3_rank_le_two`: on PIP3 with (F) and one left strongly coincident pair of distinct letters (Barge–Diamond 2002 Thm 1, not formalised), the integer rank is 1 or 2 in all four forms and a strict system exists iff it is 2. Excluding rank 2 on (F) remains open. Locator: [FC2 orientation note §8](c4-fc2-orientation-2026-11-17.md).

- **2026-11-21 — independent check of #633's graph spectrum.** Apply Barge–Diamond to the powered original substitution and transport the cohomology action through proper reblocking. Subdivision adds the boundary-image factor, with only zero and roots of unity, to the cycle characteristic polynomial. The stack Perron root stays simple. In unit cubics the alternating tensor already produces a nonzero raw-edge Sylvester kernel in degree four or seven, independently of neutral edges. [Graph review and finite Lean increment](c4-graph-spectrum-review-2026-11-21.md)

- **2026-11-21 — the recent low-complexity spectral revision cannot close the literal sigma-k coding.** Rational independence of the family's three Perron letter frequencies and Tijdeman's bound give factor complexity at least `2n + 1`, excluding the Creutz–Pavlov slope-below-`3/2` hypothesis. The full balanced-pair inputs for every `k >= 2` are already in Lean; the family task is the actual hull and formal spectral implication. The dated review separates published results and preprints and reconciles subsequent marker, parity and graph-spectrum merges without promoting universal PSC. Locator: [research review and publication addendum](psc-sigma-k-research-review-2026-11-20.md).

- **2026-11-21 — the ordinary σₖ hull and swap tilings use the same literal words.** The legal seam \(1.1\) constructs a tiling fixed by squared inflation. Irrationality of the squared expansion and exact window recurrence prove translation aperiodicity. Full-factor termination gives dense eventual coincidence on the periodized swap tilings. The remaining Lean implication is the passage from these geometric hypotheses to the spectral conclusion. [Proof and replay](c4-family-tiling-2026-11-21.md)

- **2026-11-21 — the third fixed-count parity can detect odd determinant outside the short corpus.** The primitive Pisot substitution `1/1222/2011` has the original square range, determinant three and fixed counts `0,14,45`. The Lean cubic identities certify the first–third trace criterion. In the standing corpus 48 square survivors have the nonnilpotent cubic and 24 have nilpotent incidence. Locator [Lean review and independent corpus replay](c4-nonunit-parity-lean-review-2026-11-21.md).

- **2026-11-21 — periodic swap coincidence transfers to the legal σₖ hull.** At each level use the interior of the region covered by common tiles, which retains shared descendant seams. Irrational shift closure gives density for a periodic displacement with one hit. Embedding legal patches then gives density on their open overlap. Equality of closed origin patches gives a common open window, and the published two-point witnesses force inflation-periodic partners to share a tile. The factor and measure results remain to be instantiated. [Proof and replay](c4-family-legal-coincidence-2026-11-21.md)

- **2026-11-21 — the sigma-k spectral roadmap advances past the completed hull and legal-patch work.** Reconciled the research review with main through #641: arithmetic/full-factor closure, the ordinary family action and legal-patch density are already present. The remaining family work must supply recognizability, the concrete finite-fibre factor and closed-origin witnesses, then prove the invariant-measure spectral implication; it does not wait for universal C4. The current README and roadmap also preserve #640's fixed-tiling/origin-seed classification input and the extra signed-factor hypotheses needed beyond trace parity. Locators: [current research roadmap](research-roadmap-2026-09-21.md#2026-11-21-current-priorities-family-spectral-endpoint-and-universal-coincidence), [legal coincidence](c4-family-legal-coincidence-2026-11-21.md), [parity review](c4-nonunit-parity-lean-review-2026-11-21.md).

- **2026-11-21 — second review of #633: the graded lift needs one finite truncation per interval.** Letter cuts, literal path maps, spectrum transfer, per-degree correction and truncation compatibility were rechecked; no gap. Barge's "Pisot substitution" constrains the dilation only, and his proper version is the return recoding, so Proposition 19 applies to the reducible return matrix. Degree one is resonant (`MC − CM = 0` has `C = I`) and is fixed by lengths, not by Sylvester. Lean now has the graded step and word separation through scattered-subword counts; `abba`/`baab` agree through degree two, so the truncation must reach the word length. Status of #633 unchanged. Tooling: `MonoidAlgebra` is a structure with `coeff` in the pinned Mathlib; the old function-application lemmas are deprecated. Locators: [review](c4-graded-lift-review-2026-11-21.md), `PscVerif.PeriodicPartnerGradedLift`.

- **2026-11-21 — the literal σₖ ordinary hull maps onto its full solenoid with finite fibres.** The inverse of inflation is proved from the literal markers and recurrence. The actual incidence supplies stable contraction. Bounded integer differences at every depth bound the possible small windows in a fibre. Stable contraction from deep coordinates gives density of the zero orbit, and hull compactness gives surjectivity. The zero history contains the seam tiling and all its preimages are inflation-periodic. The remaining Lean inputs are one common-shift witness per pair over zero and the coincidence-rank spectral theorem. [Derivation and replay](c4-family-solenoid-factor-2026-11-21.md)

- **2026-11-21 — zero-fibre witnesses have an exact anchor reduction, and origin-vertex shortcuts fail.** A new local Lean candidate characterizes zero realization by positive inflation periodicity and an origin start in the integer length lattice. For every `k >= 2`, a legal singleton type-1 seed at `-ell(0)` produces an interior tiling fixed by cubed inflation over the full zero history; thus zero does not force an origin vertex. A literal type-0 coincidence links every phase to the existing period-two seam anchor and gives arbitrary-radius common-shift witnesses. The seam anchor and its inflation also refute direct origin agreement despite equal zero images. All-pairs witnesses are equivalent to common-tile existence against one fixed zero anchor, using the already proved legal-patch density, not assumed transitivity of proximality. Exhaustion of the zero fibre, universal anchor coincidence and the invariant-measure spectrum remain open in Lean. [Proof increment, counterexamples and replay](c4-zero-fibre-witness-review-2026-11-21.md)

- **2026-11-21 — the reviewed zero-fibre increment integrates with main after #644 without changing its accepted proof closure.** Publication and merge were authorized after local review. The integration retains #643 as a prerequisite, preserves the graded-lift changes and both ledger histories, and regenerates the combined proof bank. All 50 baseline and eight candidate accepted source files, plus the three Lean/Lake configuration files, remain byte-identical to their recorded acceptance inputs. The universal anchor and invariant-measure obligations remain unproved in Lean. [Integration and acceptance scope](c4-zero-fibre-integration-2026-11-21.md)

- **2026-11-21 — finite-kernel tile automaton gives an explicit witness for every integer displacement.** Five literal sigma-k bigrams (all witnessed by depth two for every k>=2) and signed traversal yield three anchor loops with outputs e0, e1, e0+e1+e2; coefficients (a-c,b-c,c) cover Z^3. The canonical consumer reuses vendored DFA/SCC/BigZ/Mat3; Lean checks all integer targets, the 40-entry control and 30-entry output tables, and the reduced-graph obstruction x=z after deleting 00. Native checks and a local audit of 164 declarations/103 theorem constants/44 source-named proofs pass, with 20 refusal controls. Finite control does not mean finitely many lifted integer states. Actual-hull chain interpretation and measured spectral closure remain separate; no origin-state box scan or new limit argument is used. [Derivation, source decision and replay](c4-finite-tile-automaton-2026-11-21.md).

- **2026-11-21 — finite automaton replay now transfers to actual hull coincidence.** Every signed edge has an actual legal-hull realization built by finite inflation and translation of the existing seam hull. Walk induction composes dense eventual coincidence through genuine middle tilings; the middle tilings need neither zero realization nor periodicity. The arbitrary-origin displacement is zT-zU, and endpoint periodicity gives a common tile for every pair over zero, uniformly for k>=2. Equal zeroth torus coordinates, hence equal full solenoid images, give dense eventual coincidence without a general-fibre common-tile promotion. Native replay checks all nine source/target pairs; the new Lean audit checks 26 declarations/25 theorem constants/22 source-named proofs and 48 refusals. Concurrent PR #648 provides a separate return-group route; this increment is the finite automaton certificate interpretation, not a first-proof claim. Existing analytic hull/density dependencies are reused, while the new bridge introduces no sequence limit or compactness step. [Finite derivation, controls and acceptance](c4-finite-hull-witnesses-2026-11-21.md).

- **2026-11-21 — two descriptions of the Lean geometric baseline are stale; do not plan from them.** `PisotData` is derived from the characteristic polynomial (`SpectralPisot.toPisotData`, `ofIrreducible`), and translation and forward inflation are continuous on `LocalHull`. What remains is continuity of the constructed `realize`, which needs continuous inverse inflation and local constancy of the desubstitution prefix counts. `S.Hull` with the exact metric is not compact, so compactness of `LocalHull` must go through the vertex transversal. The pinned Mathlib has no Koopman file. [Roadmap](c4-family-lean-dynamical-roadmap-2026-11-21.md).
  - *Correction, 2026-11-21, at `main@fbaa2ef`:* realization continuity, compactness, recognizability and the onto finite-to-one factor are now proved for the family (#643/#646). The entry's remaining-work sentence is superseded; the roadmap's status table is current.

- **2026-11-21 — finite automaton witnesses now discharge the downstream topological obligations.** Seven accepted local support modules are reused unchanged, with a six-theorem finite-route adapter and a two-line fibre-distal dependency adaptation. Actual ordinary proximality equals the solenoid fibre relation, the finite nonproximal rank is one, and every equicontinuous Hausdorff uniform factor descends uniquely. Finite intersections and a maximum depth synchronize an entire fibre; a finite bounded-origin displacement gap and the existing compact closed map give a nonempty open set of fibres with one common positive window. Rank one and an open shared window do not assert singleton fibres. [Derivation, reuse boundary and acceptance](c4-finite-fibre-obligations-2026-11-21.md).

- **2026-11-21 — full-history characters have finite integer certificates and the zeroth torus loses information.** Finite-support integer phase sums give the exact frequency and continuous eigenfunction law; existing Stone--Weierstrass gives dense continuous span on the actual solenoid. The literal incidence right inverse produces a compatible history with coordinate zero equal to zero but a depth-one coordinate equal to one half, detected by a character value of minus one. This is an actual family control for every k>=1. Haar-a.e. singleton fibres and the measured hull L2 endpoint remain open. [Character construction and control](c4-finite-fibre-obligations-2026-11-21.md).

- **2026-11-21 — nontrivial characters have distinct finite inflation-orbit samples; nonzero certificates need not.** Actual inflation scales the real-flow frequency by beta^n. Equality at every real time, one half-period test, and the existing dense real flow exclude a positive period for a nontrivial character and give injective samples indexed by every Fin N. The nonzero certificate e_(0,2)-e_(1,1) has zero frequency by the literal third incidence row and represents the constant character. Future finite-Bessel arguments must retain character(c)!=1 rather than c!=0. Haar orthogonality, L2 completeness and inflation ergodicity remain separate. [Orbit proof and measured boundary](c4-finite-fibre-obligations-2026-11-21.md).

- **2026-11-21 — finite Bessel gives Haar-ergodic inflation and conull singleton fibres for the literal family.** Normalize Haar on the whole full-history solenoid. Orthogonality and the dense character span make a repeated nontrivial invariant coefficient incompatible with finite Bessel bounds of arbitrary size. Conull forward tails of the open common-window set expand agreement to every natural radius for k ≥ 2. The zero fibre contains the two distinct seam tilings. [Proof, controls and next obligation](c4-family-haar-spectrum-2026-11-21.md)

- **2026-11-21 — the literal family has pure discrete measured translation spectrum for k ≥ 2.** Restrict the actual closed realization to its conull singleton fibres and extend the inverse measurably. The unique Haar lift is invariant under ordinary translation and inflation. The almost-everywhere left inverse makes L² pullback surjective, and the dense certificate character span gives the joint spectrum. A two-atom factor calibrates the distinction between isometry and surjectivity. [Derivation and replay](c4-family-measured-spectrum-2026-11-21.md)

- **2026-11-21 — the zero-fibre anchor theorem is reduced to an origin-tile recurrence on integer vectors; the recurrence is confirmed on a box, not proved.** The origin tile of an inflation is the child of the origin tile that contains the origin, so an inflation-periodic tiling has a periodic origin tile. For `k >= 2` Lean proves the anchor theorem outright for zero-fibre tilings with a vertex at the origin, and for interior origins from one premise: the only periodic interior placed tiles with a lattice start are the three phases `(1;1,0,0)`, `(1;-1,1,0)`, `(1;0,0,1)`. The premise is a named proposition, not an axiom. An exact Mojo census (Sturm–Tarski signs at `beta`, no floats) finds no other interior cycle for `k = 2..12` on `|v_i| <= 8`; at `k = 1` the three-cycle is replaced by an eight-cycle. In coordinates the recurrence is a shifted shift radix system for `x^2 + (beta-k)x + 2/beta`, whose coefficients are monotone exactly when `k >= 2`; Frougny–Solomyak's property (F) for the digits `k,2,2` is the closest theorem and does not transfer, because the map is `s -> beta s + 1 - 1/beta (mod 1)` and not the greedy one. The premise, the anchor theorem and every spectral consequence remain unproved. [Source decision, reduction and replay](c4-zero-fibre-anchor-stop-go-2026-11-21.md)

- **2026-11-21 — pitfall: inflation does not keep the origin interior.** `(2;-1,0,1)` has `l.v = 2` and `2 beta` is the start of the third child of `sigma_k(2)`, so an interior lattice tile can inflate to a vertex and then stays in the vertex cycle `(0;0,0,0) -> (1;0,0,0)`. A census of the origin-tile recurrence must separate that cycle from the interior ones; a periodic interior tile never meets it. Locator: `kernel/tests/test_origin_cycle.mojo`.

- **2026-11-22 — correction to the 2026-11-21 reduction entry: the origin-tile recurrence is proved for every `k >= 2`, and with it the zero-fibre anchor theorem.** Put `R_{i+1} = R_i + 3 w_i - 1` for the middle coordinate `w` of an interior lattice orbit. The interior condition is `0 < w_i + theta w_{i-1} + 2 alpha w_{i-2} < 1 + 2 alpha`, a convex combination of three tail sums because `1 > theta > 2 alpha > 0`; it confines `R_{i+3}` to the interval spanned by the previous three values. The nested windows freeze, two residue classes of `R` become constant, and the digit identity `d_i + e_{i+1} = k w_i + 2 w_{i-1} + 2 w_{i-2} - w_{i+1}` with the child relation excludes every frozen pattern except `w = 1, 0, 0` with all types and digits one. Lean: any two tilings over the zero history share a labelled tile, with no premise. Coincidence at the zero fibre only; propagation to all fibres and the measure statements remain. [Proof and replay](c4-zero-fibre-anchor-proof-2026-11-22.md)

- **2026-11-22 — do not re-run: a multi-step strict-decrease analysis of the window range.** The range of `{0, 3 v_1 - 1, 3 (v_1 + v_2) - 2}` can stall for eight steps at `k = 2` (pattern `1, 1, -1`) before the digits break it, so a bounded-step decrease lemma is the wrong shape. The real inequality alone admits `1, 1, -1` at `alpha = 1/3`; at `k = 1` the range increases. Locators: `Psc.ShiftedRadixCycle.bounded_alone_insufficient`, `kernel/tests/test_origin_cycle.mojo`.

- **2026-11-22 — correction to the origin-cycle census and downstream status.** Cached paths contribute their full distance to the first cycle tile. In box 8 at `k = 2`, `(1;8,2,-8)` enters the three-phase cycle at `(1;-1,1,0)` after 18 steps. The earlier run reported 16. The recurrence proof gives an independent derivation of the zero-fibre witnesses. Merged #650 already proves the measured hull theorem via the finite-automaton route. [Corrected census and replay](../evidence/c4-zero-fibre-anchor-proof-2026-11-22/README.md)

- **2026-11-22 — Literal family symbolic spectrum.** The stable part of the existing real lift gives the continuous roof correction for k ≥ 1. The time-mean map factors onto the next-tile return, and reading labels identifies that return with the literal two-sided legal shift. The measured spectrum transfer retains k ≥ 2 from PR #650. The plastic-number β-substitution supplies the variable-roof counterexample. Locator: [family symbolic spectrum](c4-family-symbolic-spectrum-2026-11-22.md).

- **2026-11-22 — Symbolic-spectrum integration audit separates measure scope and workflow failures.** Exact-head hosted family acceptance for #653 checks the actual word shift with its induced invariant probability; canonical-measure identification remains a written unique-ergodicity corollary. The new proof note lacked its required theorem-status label. Four recorded-data-integrity failures also occur on the #650/main baseline and are separate evidence-manifest defects. Locators: [scope and hosted receipt](c4-family-symbolic-spectrum-2026-11-22.md#spectral-conclusion), [head research checks](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/45050059736), [baseline research checks](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/44999843116).

- **2026-11-22 — Preserve historical evidence while reconciling baseline integrity checks.** Four existing C4 evidence folders lacked checksum manifests; the finite-fibre packet uses a nested packet-relative diagnostic path; and the original zero-fibre manifest predates its separately pinned integration packet. Add manifests for the unpinned folders and validate the known nested packet with exact union coverage, keeping all previously tracked evidence bytes unchanged. Corrupt, missing, uncovered and untracked child records and an unknown nested packet remain rejected. Replay: `python -m pytest -q tests/test_recorded_data_integrity.py`. This repairs the recorded-data gate and does not assert a new mathematical result.

- **2026-11-23 — the literal family invariant probability is identified without a new word-frequency theorem.** For every k >= 2, an arbitrary invariant probability on the actual two-sided legal shift equals the existing induced wordMeasure. Dense real-flow invariance determines the solenoid marginal as Haar; the inherited Haar-conull singleton fibres determine its hull lift. The normalized corrected constant-strip suspension recovers the originally supplied base probability. Measure extensionality is used only on the metrizable solenoid, avoiding an unproved regularity premise on arbitrary hull measures. Explicit equality transport preserves the original complex L2 endpoint. The local canonical audit checks 45 declarations / 25 theorem constants, eight exact endpoints and 22 controls; full source-bound replay is recorded with the review packet. There is no separately defined canonical-measure alias, no k = 1 extension and no universal PSC promotion. [Derivation, source dependencies and replay](c4-family-canonical-measure-2026-11-23.md).

- **2026-11-23 — canonical-measure integration preserves both family audit paths.** Combine the approved symbolic/canonical follow-up with main b479faf, retaining the origin-cycle build and fourteen-closure anchor audit alongside the symbolic and canonical audits. Main's origin-cycle test used adjacent contract literals that the governance scanner did not recognize; join them without changing the exact emitted contract or test behavior. Preserve the initial local evidence packet and bind new hosted acceptance to the integrated head. [Integration and scope](c4-canonical-measure-integration-2026-11-23.md).

- **2026-11-23 — upper literal entry must retain its orientation frame at zero shift.** The local Lean entry assembly stores a complete oriented packet and a separate reversal bit; growth preserves that bit even when the next shift is zero, so the same boundary margin scales by beta. Recomputing the frame from the new sign can exchange the chosen top boundary. The cubic half-tie obstruction now uses every integral coordinate, and the y/c `(0,1,0)` control has a universal two-edge strict path and a proof excluding every one-edge central path. Central-source coincidence and universal BH remain separate. [Local derivation and exact scope](class-a-plus-upper-literal-entry-2026-11-23.md).

- **2026-11-23 — upper central completion needs a bounded repeated pair and one more literal step.** The local Lean continuation now finds the repeated scalar pair before `(2B+1)^2`, retaining both original integral initial coordinates, classifies that same tail, and reconstructs the full signed cycle only at `N+1`. The `J=1` central source `yy(1,2,-5)` has transformed initial pair `(1,1)` but is no complete cycle packet; its actual `(1,1)` edge supplies the missing shape. Entry and the central suffix concatenate at an identical full packet, with total bound `(k+1)+C(actual middle)`. This completes the occurrence theorem only for `n>=7,n+5<=d<=2n+11`; universal BH and the other global claims remain separate. [Local completion, controls and scope](class-a-plus-upper-central-completion-2026-11-23.md).

- 2026-11-23: Publishing the upper plus-Class-A completion through the GitHub connector preserves the tested full tree despite new commit metadata; the original four proof/evidence commits are recoverable from `evidence/class-a-plus-upper-publication-2026-11-23/local-history.bundle`. See that directory's publication record; archived local receipts remain historical and do not establish hosted acceptance.

- **2026-11-24 — bounded actual balanced factors recover literal BH paths.** A balanced cut strictly inside the inflated common interval identifies the two right-hand marks. Pulling back an interior point recovers both original occurrences. For one expanding irreducible seed, finite `ChildNC` reachability is equivalent to the finite closed zero-hit packet contract. The Thue–Morse swap has such a carrier and lacks a label coincidence. The higher-determinant replay checks the three remaining bands for determinants 4 through 11. Determinant 11 on \(k=r\) already requires 60 steps to zero from one actual packet. [Derivation, private review scope and replay](bh-higher-determinant-carrier-2026-11-24.md).

- **2026-11-24 — two higher determinant bands admit an all-source literal exit.** For \(r\ge12\) and \(k=r+1,r+2\), the long-gap geometry supplies two wide overlapping \(1\)-tiles. A quadratic integer descent chooses actual positions in both runs and clears all three coordinates. The typed zero gives actual swap-seed termination through the closed carrier contract. Lean checks the literal central descent. The third-level two-mark premise remains to be bound in Lean. The \(k=r\) band remains separate. [Proof and replay](bh-near-diagonal-exit-2026-11-24.md).

- **2026-11-24 — the diagonal determinant band has a uniform small-coordinate exit.** For \(k=r\ge12\), opposite signs allow a literal choice that decreases one absolute coordinate. An axis uses a short excursion and the unit axis escapes through \(1/2\) at zero before reaching \(0/0\). A fixed nearest choice has a genuine four-cycle of full packets. In the run window, the outer energy descent reduces the remaining problem to the bounded region outside the small box. Three separated windows also give deterministic literal entry in all three bands. The exact replay keeps both original ordinal tracks. [Diagonal reduction](bh-diagonal-run-reduction-2026-11-24.md) · [Three-window entry](bh-third-level-windows-2026-11-24.md).

- **2026-11-19 — BD word/vertex correspondence can be ported independently of conflicted #608.** The matching label, equal prefix counts and synchronized iterate are exactly the vertex-coincidence premise; zero/sign offsets, suffix substitution and mixed levels have explicit negative controls. The degree-three irreducibility adapter supplies the paper's nonzero-root bound. This does not prove the existence theorem or the BBK rank identification. The prior source-bound replay passed; actual-module and isolated acceptance are recorded separately. Locators: [correspondence](barge-diamond-correspondence-2026-11-19.md), `PscVerif.BargeDiamondBridge`, `PscVerif.BargeDiamondBridgeControls`, [evidence](../evidence/barge-diamond-bridge-2026-11-19/README.md).

- **2026-11-19 — actual realization continuity follows from compact exact origin fibres, without a new inverse-continuity premise.** Exact Cauchy windows stabilize to legal tilings. Finite adjacent-tile choices give compactness after fixing the origin tile; finite substitution prefixes bound all possible parent origins. These compact preimages make exact inflation a closed map, so its already-assumed bijectivity yields continuity of the existing desubstitution. The actual chosen prefix count is locally constant by equal choice predicates and proof irrelevance; the whole stable series has a uniform summable geometric majorant, including rho = 0. Lean therefore proves continuity of the concrete solenoid realization on the ordinary hull, and packages inflation as a homeomorphism under the original bijectivity input. The ordinary scalar origin start is proved discontinuous at seams, so continuity of that coordinate or of an ordinary vector lift must not be substituted for the quotient argument. Recognizability, normalized BBK identification and finite fibres remain separate; C4/PSC status is unchanged. Locator: [proof, assumptions and acceptance boundary](c4-realization-continuity-2026-11-19.md), [source decision](c4-realization-continuity-stop-go-2026-11-19.md).

- **2026-11-27 — golden-base unrestricted uniqueness is already classified.** The only unique streams at phi are constant; the two nonconstant no-11 tails 1000... and (01)^infinity have equal value. Redirect to the formal endpoint theorem, exact uniform quadratic carry equality, multiplicity and constrained substitution applications; do not infer integer-base normality or PSC from these. [Literature stop/go and research route](beta-numeration-research-route-2026-11-27.md).

- **2026-11-27 — the diagonal residual has a uniform written selectable exit.** In the residual disk, nonaxis failures of a one-step quadratic decrease are restricted to the four signed pairs `(N-1,N)` and `(N+2,-N)` when `r=3N`; two literal edges decrease their energy. Axis packets use at most three run edges, with a separate labelled unit exit. The congruence integer cannot be replaced by a real variable. Lean checks literal realization, both exceptional paths, positive-axis progress, and the arithmetic congruence core, while full-family classification and third-level entry remain written. The seven-parameter exact replay covers 7,899 disk pairs and 23,697 full packets; the surrounding square has uncovered states, which are not coincidence counterexamples. The old small-box center `z-r*y` is invalid for some residual pairs; the new replay uses exact window extremes and a verified cancellation representative. [Derivation](bh-diagonal-residual-exit-2026-11-27.md) · [Evidence](../evidence/bh-diagonal-residual-2026-11-27/README.md).

- **2026-11-27 — the three higher-determinant bands now have complete literal closure and finite BPA in Lean.** For `(1,01^k2,0^r1)`, `r>=12,r<=k<=r+2`, the constructed root, full diagonal residual classification, signed excursions, outer descent, finite energy-pair termination, actual third-level entry and all-source original-occurrence composition are assembled. Actual strong coincidence and finite strict-system exclusion follow. A separate proper Pisot contraction argument constructs a finite carrier closed under every literal strict child, including children of coincidences, and proves full-factor termination for every irreducible balanced seed. The finite carrier is not inferred from real energy decrease or selected-path productivity. [Closure and exact hypotheses](bh-diagonal-closure-2026-11-27.md).

- **2026-11-27 — actual arithmetic covers the full higher-determinant domain; spectral coverage retains mixed evidence.** Lean constructs primitive irreducible Pisot arithmetic for all `4<=r<=k`, with determinant `r`, a unique real root in `(k,k+1)` and other roots of squared norm `r/beta`. The new three bands, 24 earlier finite carriers and older bivariate canonical-seed certificate cover `r>=4,k>=r` for `01/10` termination. The published Barge–Štimac–Williams criterion gives the written tiling-flow pure-discrete conclusion after explicit aperiodicity/FLC and carrier checks; no symbolic-flow transfer or new dynamical Lean axiom is assumed. The beta-numeration system with expansion digits `k,2,r` has its own published theorem, but an equivalence to these literal words was not identified. No novelty or universal PSC claim is made. [Transfer and primary sources](bh-three-band-spectral-transfer-2026-11-27.md).

- **2026-11-27 — preserve legacy imports when extracting a reusable contraction proof.** The finite-BPA adapter initially reached whole-Mathlib imports through legacy spectral consumers. Extracting the existing 33-line length block and 267-line contraction block into `GeometricFLength` and `GeometricFPisotCore`, then re-exporting them from the old modules, preserves every moved proof byte and public name without narrowing the old consumers' import environment. The scoped new closure compiles; full legacy-suite replay remains separately bounded. [Extraction and source-isolated verification](bh-diagonal-closure-2026-11-27.md#preserved-contraction-proofs-and-scoped-dependencies).

- **2026-11-27 — the three-band ledger needs explicit checked specialization edges.** The first passing source-isolated proof gate included a ledger record whose default same-scope edges still marked `ThreeBandFiniteBPA` conditional: the arithmetic range, strict-source quantifier and generic implication have different declared scopes. Three exact target-scope adapters now identify their actual `BHThreeBandBPA` / `FamilyClosure` applications. The generic all-source exit premise remains conditional, and universal boundary hitting and PSC remain open. Missing adapters, mismatched scopes and missing mathematical premises remain refusal controls. [Record source](../tools/make_ledger.py) · [Focused regression](../tests/test_bh_three_band_ledger.py).

- **2026-11-27 — Mojo verification telemetry opt-out.** Automatic approval review stopped a repeated native gate when the compiler attempted telemetry to `telemetry.modular.com`; the completed Lean receipts are retained as a partial run, not a completed gate. The closure gate now sets the vendor-supported `MODULAR_TELEMETRY_ENABLED=false` and `MODULAR_CRASH_REPORTING_ENABLED=false` before invoking Mojo, and records those settings. See [closure evidence](../evidence/bh-diagonal-closure-2026-11-27/README.md), [official FAQ](https://mojolang.static.modular.com/nightly/docs/faq/) and [release setting](https://mojolang.static.modular.com/releases/v1.0.0/).

- **2026-11-27 — the golden-base endpoint theorem compiles.** `Psc.BetaGoldenEndpoint.isUnique_iff`: among all `{0,1}` streams at phi, exactly the two constant streams are the only representation of their value (values 0 and phi). The 100/011 and (01)^infinity/1000... collisions are theorems of the same module. Tooling pitfall: `field_simp` unfolds Mathlib's `Real.goldenRatio` abbreviation to `(1 + √5)/2`; derive `r^2 + r = 1` from `goldenRatio_sq` by `linear_combination` instead. Greedy admissibility, multiplicity, the metallic family and the upstream carry semantics remain separate. [Statement, derivation and scope](beta-golden-endpoint-lean-2026-11-27.md).
- **2026-11-27 — the metallic unique-expansion classification compiles without a greedy algorithm.** For `beta^2 = m beta + 1`, `m >= 1`, full alphabet: `Psc.BetaMetallicUnique.Base.isUnique_iff` says a stream is unique iff a `0` is preceded only by `0` and an `m` only by `m`. Necessity needs only three explicit collisions (`a 0 c ~ (a-1) m (c+1)`, `a (0m)^infinity ~ (a-1) m^infinity`, `a (m0)^infinity ~ (a+1) 0^infinity`), so existence of expansions on the full interval is never used; sufficiency is the remainder bound at the first differing digit. `Base.interior` supplies uniqueness and value in `(1/beta, 1)` for interior-digit streams. Lean pitfall: inside a theorem named `IsUnique.x`, a bare `shift`/`tail` resolves to `IsUnique.shift`/`IsUnique.tail`; name the transfer lemmas `of_shift`/`of_tail`. Normal-form list, cardinalities, multiplicity and carry automaton remain separate. [Statement, derivation and scope](beta-metallic-unique-lean-2026-11-27.md).
- **2026-11-27 — non-eventual periodicity of the σ_k² fixed word needs only irreducibility and det M = 2.** `Psc.BetaFamilyFixedWord.word_not_eventuallyPeriodic` (k >= 1): an eventually periodic word gives a bounded integer sequence `y^T M^(2n) e_0` with `y` nonzero and orthogonal to one period's counts; pigeonhole on three consecutive values and independence of `e_0, M^2 e_0, M^4 e_0` (det `-(2k+2)`) give `y^T (M^(2T) - 1) = 0`; irreducible `chi_M` either divides `X^N - 1` (then `2^N = 1`) or is coprime to it (then `M^N - 1` is invertible). No frequencies, Perron limits or Pisot property enter. `xi_unique` combines it with `Base.interior`: for m >= 4, `w + 1` is the unique expansion of `xi_{k,m}` in (1/beta, 1). Factor complexity, greedy admissibility and transcendence remain open. [Statement and derivation](beta-family-fixed-word-lean-2026-11-27.md).
- **2026-11-27 — every Adamczewski–Bugeaud input for xi_{k,m} compiles; only the external corollary remains.** `Psc.BetaFamilyComplexity.factors_finite_and_linear` (k >= 1): the sigma_k^2 fixed word has at most `27 (k^2+2)^2 n` factors of length n. The proof needs no Perron asymptotics because every entry of `M^2` lies in `[1, k^2+2]`, so `S_J <= l_{J+1}(a) <= (k^2+2) S_J` and level-`j+1` blocks, with `j` least such that `n <= S_j`, have length between n and `3(k^2+2)^2 n`. `Psc.BetaFamilyXi.xi_inputs` bundles uniqueness, `1/beta < xi < 1`, greedy digits (`d_n = floor(beta R_{n-1})`), non-eventual periodicity and linear complexity; `pisot_facts` derives the quadratic Pisot data from `m r + r^2 = 1` alone. Transcendence then follows from AB Corollary 1 plus Morse–Hedlund, neither formalized. Novelty is unexamined. [Statement, derivation and external step](beta-family-complexity-lean-2026-11-27.md).
- **2026-11-27 — the Morse–Hedlund direction for Adamczewski–Bugeaud compiles generically.** `Psc.BetaFactorBounded.eventuallyPeriodic_of_bounded`: any one-sided sequence with finite factor sets of bounded size is eventually periodic, via monotone counts, an `n >= 1` with equal counts, injectivity of the prefix map, and pigeonhole on windows. With it, `xi_complexity_unbounded` and the linear bound exclude both alternatives of AB Corollary 1, so the corollary is now the only external step to transcendence of `xi_{k,m}`. [Updated note](beta-family-complexity-lean-2026-11-27.md).
- **2026-11-28 — the golden block coding of the sigma_k^2 fixed word compiles.** `Psc.BetaGoldenCoding`: `0 -> 0000, 1 -> 0010, 2 -> 0100` gives a no-11 stream with a 00 after every position, so every tail is below 1 (`psum_le`: no-11 partial sums are at most `1 - r^(N+1)`) and the stream is the greedy phi-expansion of its value; it is not eventually periodic, has at most `108 (k^2+2)^2 (n/4 + 2)` factors of length n, has unbounded complexity, and is not unique. Lean pitfall: `partial` is a keyword. Normal form and cardinalities of unique metallic streams compile separately (`Psc.BetaMetallicUnique.endpointsInitial_iff`, `unique_two_countable`, `unique_not_countable`). [Golden coding](beta-golden-coding-lean-2026-11-28.md), [normal form](beta-metallic-normal-form-lean-2026-11-28.md).
- **2026-11-28 — golden-base multiplicity (Sidorov–Vershik) compiles on (0, phi).** `Psc.BetaGoldenMultiplicity.golden_classification`: for `0 < x < phi`, x has countably infinitely many `{0,1}` expansions if `x in Z[phi]` and uncountably many otherwise. The countable proof needs only that a repeated `Z[phi]` remainder has conjugate at most `phi^2`; the five such points in `[0, phi]` are `0, 1/phi, 1, phi, 2 - phi`, and `2 - phi` is excluded because it moves into the closed set `{0, 1/phi, 1, phi}`, on which digits are eventually 2-periodic. Lean pitfalls: Mathlib's `phi` is an `abbrev`, so `ring` unfolds it to `(1+sqrt 5)/2` and `[local irreducible]` is refused; use an opaque `def ph := phi`. Inside `first`, `ring` falls back to `ring_nf` without failing, so use `ring1`. [Statement and derivation](beta-golden-multiplicity-lean-2026-11-28.md).
- **2026-11-28 — the metallic equality carry has exactly seven reachable states for m <= 6; Quint replays the golden cycle analysis.** `proof/quint/BetaNumeration.qnt` (16 tests, 5 rejected mutants) finds, with exact `u + v sqrt D` signs, reachable carries `0, +-1, +-r, +-(1+r)` for every `m = 1..6`. This matches the upstream contract's "seven-state" phrase, which was not read here. Loosening the carry bound from `1 + r` to `2 + r` changes nothing, because states above the fixed point `1 + r` of `z -> beta z - m` diverge and are pruned. A mutation test on that bound must therefore tighten it, not loosen it. Lean's carry criterion (`Psc.BetaMetallicUnique.Base.value_eq_iff_states`) gives finiteness only, not the count. [Quint note](beta-numeration-quint-2026-11-28.md), [carry note](beta-metallic-carry-lean-2026-11-28.md).
- **2026-11-28 — correction to the entry above: the seven-state carry criterion is now uniform in m.** `Psc.BetaMetallicUnique.Base.value_eq_iff_seven`: for every `m >= 1`, equal values iff every carry lies in `{(0,0), (+-1,0), (-m,1), (1-m,1), (m,-1), (m-1,-1)}`. With `beta = m + r` the bound `|z| <= 1 + r` cancels `r`, so closure under bounded transitions reduces to integer inequalities. Only reachability of all seven states is still checked by Quint alone (m <= 6). [Carry note](beta-metallic-carry-lean-2026-11-28.md).
- **2026-11-28 — reachability of all seven metallic carries compiles for every m.** `Psc.BetaMetallicUnique.Base.seven_reachable`: the walks `(1, -m, -1, 0...)`, `(1, 1-m, -m, -m, ...)` and their negatives, realized as `d = delta+`, `e = delta-`, have equal values and visit every state; `+-(1+r)` is absorbing. The seven-state automaton is now complete in Lean; Quint is an independent replay for m <= 6. [Carry note](beta-metallic-carry-lean-2026-11-28.md).
- **2026-11-28 — novelty stop for xi_{k,m}; second transcendence route via the family's pure discrete spectrum.** Transcendence of `xi_{k,m}` is an instance of Adamczewski–Bugeaud ETDS 2007 Corollary 1, re-read verbatim (Pisot or Salem base, greedy expansion, bounded or superlinear complexity), and uniqueness is cheap for `m >= 4`; no novelty claim. Independently, Kebis–Luca–Ouaknine–Scoones–Worrell (arXiv:2405.05279) give a `Q(beta)`-or-transcendental dichotomy for echoing words, with echoing following from the Pisot conjecture. The repository already records pure discrete spectrum for the literal sigma_k (Barge–Štimac–Williams Cor. 2), but transferring that to KLOSW's balanced-pair notion is unchecked. Go target: Schmidt's periodicity theorem for metallic bases, giving `xi_{k,m} not in Q(beta_m)` in Lean. [Stop/go](beta-xi-novelty-stop-go-2026-11-28.md).
- **2026-11-28 — xi_{k,m} is not in Q(beta_m), and is irrational, in Lean.** `Psc.BetaMetallicUnique.Base.eventuallyPeriodic_of_mem` (Schmidt 1980, metallic case): a greedy expansion of an element of `Q(beta)` is eventually periodic. The remainders have integer coordinates over the denominator, with a conjugate contracting by `1/beta`, so some remainder repeats, and greedy digits are functions of remainders. Corollaries `xi_not_mem`, `xi_irrational`, `golden_code_not_mem`. Pitfall: inside a `set C := ... zconj ...`, a later `simp only [zconj]` unfolds the copy in new hypotheses but not `C`, so `linarith` sees two atoms; produce bounds already typed with `C`. [Note](beta-metallic-schmidt-lean-2026-11-28.md).
- **2026-11-28 — the beta-numeration modules have a typed endpoint audit.** `proof/PscVerif/BetaNumerationAudit.lean` checks 696 declarations in 11 modules for standard axioms only, matches 17 endpoints against independent acceptance types, and refuses 40 controls, including six altered contracts (for example Schmidt without the greedy hypothesis, and the seven-state criterion with "some time"). `tools/check_beta_numeration_lean.sh` replays it from sources in an isolated workspace, and `beta-numeration-lean.yml` runs it. [Audit note](beta-numeration-lean-audit-2026-11-28.md).
- **2026-11-29 — KLOSW echoing hypothesis certified for sigma_k^2, k = 2..6, bypassing the Pisot conjecture.** The repository's balanced-pair termination uses the swap seed `(ab, ba)` in the Barge–Štimac–Williams sense, while KLOSW Lemma 8 runs on `(xy, yx)` with `xyx` a prefix of the fixed point, so the two do not transfer directly. A direct certificate on `x = 0`, `y` the first return word gives closures of 131, 63, 51, 51 and 51 pairs, each closed, lifted, balanced and coincident, kernel-checked by `decide +kernel` (`Psc.BetaFamilyBalancedPairs.Data.certificate_k`). With KLOSW Lemma 8 and Theorem 9 (external) and `xi_not_mem`, this is a second transcendence route for `xi_{k,m}`, `k <= 6`. Pitfall: plain `decide` and full-closure `decide +kernel` time out because the kernel re-expands shared terms; literal certificates with local depth and rank lists check in about 70 s total. 51 pairs for every k >= 4 is an exploratory pattern only. [Stop/go and certificates](beta-klosw-balanced-pairs-stop-go-2026-11-29.md).

- **2026-11-21 — the legal hull is nonempty whenever `β > 1`; every census member has one.** Lean derives the classical seed `b.a` with no external input. Some image has two letters `xy`, since otherwise lengths would multiply by `β` around a cycle of single letters. An eventually periodic orbit of `(x, y) ↦ (last σ(x), first σ(y))` gives `b`, `a` periodic under a common power `k`. The junction `b.a` of `σᵐ⁺¹(c)` is legal and lies inside its own `k`-fold inflation. Primitivity and the Pisot property are not used. Corollaries cover every PIP3 member, every census specimen (with its `PisotData`) and Tribonacci. This closes gap 5 of the hull note. No C4/PSC status changes. Locators: [nonempty hull](c4-hull-nonempty-2026-11-21.md), [source decision](c4-hull-nonempty-stop-go-2026-11-21.md), `PscVerif.PeriodicPartnerHullNonempty`.
- **2026-11-21 — the ordinary tiling hull is Hausdorff.** Lean proves `T2Space (LocalHull S)` for every length substitution, so for the σₖ family hull too. If all basic neighbourhoods of `T` and `U` meet, `U` agrees with arbitrarily small translates of `T` on arbitrarily large windows. A tile of one then has copies at arbitrarily small offsets in the other, and tiling uniqueness pins the offset to `0`. Finite local complexity, compactness and recognizability are not used. Compactness remains open. No C4/PSC status changes. Locators: [Hausdorff note](c4-ordinary-hull-hausdorff-2026-11-21.md), [source decision](c4-ordinary-hull-hausdorff-stop-go-2026-11-21.md), `PscVerif.PeriodicPartnerLocalHausdorff`.
- **2026-11-21 — the left-hand periodic-partner consumers run on the legal hull.** Lean proves `LeftBranchLaws` for the hull with the first-letter map, the left common patch, and the coincidence of exact left rays with metric asymptoticity under the reflected flow. It also proves, on finite alphabets, that (R4) at origin starts is (R4) at origin ends, so the realization's proved end-form (R4) serves both orientations. Left Lemma M holds with no input. Left Lemma E and the left triple dichotomy need only a separately named left BDS statement. This closes gap 6 of the hull note. No C4/PSC status changes. Locators: [left consumers](c4-hull-left-consumers-2026-11-21.md), [source decision](c4-hull-left-consumers-stop-go-2026-11-21.md), `PscVerif.PeriodicPartnerHullLeft`.
- **2026-11-22 — inflation of the σₖ ordinary hull is a homeomorphism; the family criterion is one structure.** Compactness from main and the new Hausdorff instance make any bijective inflation of the ordinary hull a homeomorphism, so σₖ's proved bijectivity gives one for every `k ≥ 1`. The hull is packaged as a continuous `ℝ`-set with `inflate (t +ᵥ T) = (β t) +ᵥ inflate T`. For `a ↦ aa` every tiling is `1`-periodic, so inflation is not injective although the hull is nonempty. F3's `FullFactorCriterion` is equivalent to termination with coincidence and holds for σₖ at `01/10`, `k ≥ 2`. The identity substitution shows that `productive` is needed. No C4/PSC status changes. Locators: [flow note](c4-hull-flow-homeomorphism-2026-11-22.md), `PscVerif.PeriodicPartnerLocalAction`, `C4ParameterFamilyFlow`, `C4FullFactorCriterion`.
- **2026-11-29 — fixed tilings are classified by their origin seeds, at every positive power.** Lean constructs `fixedPoints (inflateHⁿ) ≃ FixedSeed S n` for every finite length substitution with `β > 1`. At a vertex origin the tiling is determined by its seam, which is legal and fixed by both endpoint maps. At an interior origin the origin tile is an interior occurrence of its own letter in its own `σⁿ`-image, with `x = βⁿ x + off_i`. Uniqueness is the nested-union argument; existence is `periodic_hull_of_seed`. The hull fixed-point count and the parity theorem therefore lose their classification premise. No C4/PSC status changes. Locators: [classification note](c4-fixed-point-classification-2026-11-29.md), `PscVerif.PeriodicPartnerFixedPointClassification`.
- **2026-11-30 — Theorem E and Theorem R (items 1–3) hold on the legal hull from named twin and range inputs.** Lean proves left branch existence and the left periodic ray on the hull. The fixed-tiling classification realizes every eventual edge as a periodic seam tiling. Theorem E in both orientations follows the written endpoint step; the left case runs through reflection. Theorem R items 1–3 and the parity conclusion then follow with no classification premise. The twin involution and the eventual-range/H3 facts are named input structures. The concrete twin (coincidence rank, Barge Lemmas 13–14) and Lemma S+ (tiling cohomology) are recorded as not formalizable without new foundations. No C4/PSC status changes. Locators: [Theorem R note](c4-hull-theorem-r-2026-11-30.md), [decision](c4-hull-theorem-r-stop-go-2026-11-30.md), `PscVerif.PeriodicPartnerHullTheoremR`.
- **2026-11-30 — the open rank-two research path is recorded, and the first foundation layers are in Lean.** The remaining mathematics is the `K₂,₂` residue with `M³ ≡ 0` (mod 2). There, twins branch on the collapsed pair off the origin, and no two of the eight periodic tilings agree on both tails. Three research directions are recorded. Lean adds uniform proximality and regional proximality, coincidence rank of a factor, and the twin as the unique partner under Barge's relation. That makes the `Twin` fields `involutive`, `free` and `commute` consequences of Lemma 13's statement. Lean also adds rational graph `H¹`, with `dim = |E| − |V| + 1` and the identification of `EventualRange.cycle` with `dim H¹(ER) ≥ 1`. Lemma 13 itself, the Barge–Diamond model and its Čech identification remain. No C4/PSC status changes. Locators: [research path and foundations](c4-rank-two-research-path-and-foundations-2026-11-30.md), `PscVerif.CoincidenceRankFoundations`, `PscVerif.GraphCohomology`.
- **2026-11-29 — the companion leftmost cycle has uniform literal exits and the nine-deficit net-three case descends.** For both relative phases in the displayed word family, original alternating-run marks decrease the counter by the number of B-free ranks plus one. In the short-centre zero-gap equality, the surplus budget supplies a width-preserving omission carrying both A marks. With a longer centre, the repeated-overlap covers and outward extensions supply the descent or a net-two entry. [Proof and replay](bh-permanent-two-net-three-2026-11-29.md)


- **2026-11-27 — full Lean verification exceeds the physical-mass job's former time budget.** At `ab71641`, [physical-mass run 46047919125, job 140671724888](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/46047919125/job/140671724888) reached 9,242 of 9,250 build jobs before GitHub enforced its 35-minute limit; the 18 new modules and both legacy extraction consumers had compiled. The job now allows 180 minutes for the unchanged full `check_lean.sh`, matching the overlap gate. Separately, [overlap run 46047918850, job 140671718261](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/46047918850/job/140671718261) lost runner communication, with no downloadable log or completed audit. Neither interrupted run receives full-gate acceptance credit; no Lean proof error was reported in the available evidence.

- **2026-11-27 — PR 659 preserves both branches during main integration.** The combined generated bank retains the 7,396 named declarations from the BH head and golden-base main, without changed statements; all 1,364 pre-existing mathematical source files and all 18 BH gate modules are byte-identical to the PR parent. The 302-test local integration suite and six governance checks pass. Historical hosted interruptions remain recorded without full-gate credit; new-head hosted acceptance is separate. [Integration record and source hashes](../evidence/pr659-main-integration-2026-11-27/README.md).

- **2026-11-27 — retain both physical-mass CI repairs during PR 659 integration.** Incoming main PR 661 adds authenticated official asset downloads and a 60-minute Lean allowance; the merge preserves its download hardening and this branch's 180-minute full-bank allowance. A prior successful full overlap-packet run took 77m30s, so 60 minutes is not a demonstrated sufficient bound. No mathematical source, generated inventory or earlier receipt changes. [Resolution and exact historical run](pr659-workflow-integration-2026-11-27.md).
- **2026-11-27 — the beta-numeration PSC-application obligations are formalized (conditional on Adamczewski–Bugeaud).** For `k ≥ 1`, `m ≥ 4`, `ξ_{k,m}` built from the fixed word of `σ_k²` is uniquely represented in base `β_m` and greedy; `ABCorollary1 → Transcendental ℚ ξ_{k,m}` (`Psc.FamilyBetaTranscendence.xi_transcendental`). Aperiodicity needs no frequency limits: a Parikh three-term recurrence plus pigeonhole reduces to a rational root of `x³ − (k²+4)x² − (4k−4)x − 4`, of which there is none. Only `p(n) ≤ Cn` infinitely often is needed, since Corollary 1's alternative is `liminf p(n)/n = ∞`. Negative control: the note's φ coding `0000/0010/0100` is not greedy by pointwise domination (offset-1 tail `(1100)^∞` exceeds 1); left open. [Statement and scope](beta-numeration-lean-2026-11-27.md).
- **2026-11-28 — the remaining beta-numeration formal gaps are closed (conditional on Adamczewski–Bugeaud only where stated).** Unconditional results: the uniqueness criterion is an equivalence and unique streams at `β_m` are exactly `0^∞`, `m^∞`, `0^r B^ℕ`, `m^r B^ℕ`; the univoque set in `[0,1)` is countable at `m = 2` and uncountable for `m ≥ 3`; carry rows BC1–BC3 (equality iff carrier, terminal zero, sticky divergence, with controls); Sidorov–Vershik at `φ` (countable iff `ℤ[φ]`, else an injection from `ℕ → Bool`; infinitely many on `(0, φ)`). The `0000/0010/0100` coding is greedy via an excess argument (`E‴ = φ³E` on `100`), not domination; transcendence of its value and continuum multiplicity follow from `ABCorollary1`. Mojo rows BC4–BC10 remain upstream. [Statement and scope](beta-numeration-lean-2026-11-27.md).
- **2026-11-29 — the metallic carry automaton has a canonical Mojo kernel and an independent oracle.** `kernel/psc/metallic_carry.mojo` decides equal values of ultimately periodic streams with the seven integer carry states of `Psc.BetaMetallicUnique.Base.value_eq_iff_seven`, in at most eight periods after the prefix. `oracles/python/metallic_carry.py` compares exact values in `Q(sqrt(m^2+4))` and agrees on the pinned equal-pair counts 270, 690 and 1420 (m = 1, 2, 3; prefixes up to 2, periods 1 or 2). Exploration in the same session found that the KLOSW balanced-pair closure of sigma_k^2 has one symbolic family of 51 pairs, built from fixed runs and runs `1^k`, reproducing the closure for every k = 4..25. That is exploratory only, and the basis for a future uniform-in-k certificate. A k = 1 kernel certificate is impractical with the current quadratic `split` (components up to length 4872). [Carry note](beta-metallic-carry-lean-2026-11-28.md).
- **2026-11-29 — the KLOSW balanced-pair closures have an independent Quint replay, the Lean `split` is linear, and `k = 1` is stopped for kernel evaluation.** Quint modules `BalancedPairs` and `BalancedPairFamily` (`proof/quint/BetaNumeration.qnt`) recompute the seed `(0y, y0)`, the factorisation and the closure under the lifted sigma_k^2 from the substitution alone, and check size (131, 63, 51, 51, 51 for k = 2..6; 51 for k = 7, 8), closedness, balance and coincidence; 20 tests, 9 mutants rejected. Pitfall: the mutant "cut when letters 0 and 1 balance" is equivalent (equal-length prefixes then balance letter 2) and was discarded. Lean: `split` is now `splitGo` with `split_spec` against the quadratic `splitAux`; certificates unchanged; audit 928 declarations, 729 theorems. k = 1: 515 pairs, images totalling 867 700 letters per closedness check (30–50 times k = 2..6), so no kernel certificate; `native_decide` is excluded. Uniform k remains a plan (block-power words, a split-append lemma, the 51-pair family). [Stop/go follow-up](beta-klosw-balanced-pairs-stop-go-2026-11-29.md), [Quint note](beta-numeration-quint-2026-11-28.md).
- **2026-11-29 — the KLOSW balanced-pair certificate for sigma_k^2 is machine-checked for every k >= 2, uniformly for k >= 5.** Modules `PscVerif.BetaFamilySymbolic` and `PscVerif.BetaFamilyUniform` (axioms: the standard three). (1) `img_instL`: sigma_k^2 on symbolic words with nested blocks `w^(k+c)` commutes with instantiation, for every k. (2) `split_append`: a balanced aligned prefix splits off; split is the transducer `go` (`split_eq_go`), and `go_rpt` reads a state-returning period as a power of its pieces. (3) `eng_sound`: a symbolic split engine, run once by `decide +kernel` (about 11 s) on the 51-pair family `famS`, is exact for every k >= 5; `certificate_uniform` gives `Certificate k (0y, y0) (fam k)` for k >= 5, and `certificate_all` gives one for every k >= 2 (k = 2, 3, 4 from the data module). With KLOSW Lemma 8 and Theorem 9 (external) and `xi_not_mem`, the second transcendence route for xi_{k,m} (m >= 4) now covers every k >= 2. Pitfalls: periods of length about k^2 sit out of phase by k+2 letters, so rotation and phase-cut rewrites were needed; cuts fall mid-period, so the periodic rule needs a state-returning period; the bound is k >= 5 (at k = 4 the engine runs out of exponent on 36 pairs). The proof-bank inventory tool now treats `mutual ... end` as a scope. Audit: 15 modules, 25 endpoints, 59 refusal controls, 1633 declarations. Not done: k = 1. [Stop/go](beta-klosw-balanced-pairs-stop-go-2026-11-29.md).
- **2026-11-30 — the KLOSW balanced-pair certificate for sigma_k^2 is machine-checked for every k >= 1; k = 1 now has an indexed kernel certificate.** `Psc.BetaFamilyUniform.certificate_pos` (`PscVerif.BetaFamilyAllK`) combines `certificate_all` (k >= 2) with `K1.certificate1 : Certificate 1 (0121, 1210) cert1`, the 515-pair closure. New modules: `BetaFamilyIndexed`, which has index-list checkers, `certificate_of_idx`, and `img_bal`, the fact that sigma_k^2 preserves balance; `BetaFamilyBalancedPairsK1Data`, which stores words as base-4 numerals and child lists as base-1024 numerals, with letters derived from the decoder; and `BetaFamilyBalancedPairsK1Closed0`–`7`, with `BetaFamilyBalancedPairsK1`, which check closedness in 33 chunks by `decide +kernel` across two import chains (about 20 min wall time, 11.8 GB peak). Axioms: the standard three. The beta audit now covers 27 modules, 27 endpoints, 65 refusal controls and 1801 declarations (1219 theorems). This reverses the 2026-11-29 stop. KLOSW Lemma 8 and Theorem 9 remain external. Note: `docs/beta-klosw-balanced-pairs-stop-go-2026-11-29.md`.
- **2026-11-30 — the indexed kernel certificate for sigma_1^2 is replayable, and the method is packaged for reuse.** `tools/make_indexed_certificate.py` recomputes the closure, the witnesses (children, rank, depth, seed) and the module layout (chunks, measured-time packing, import chains) from sigma_k alone. It emits the committed `BetaFamilyBalancedPairsK1*` modules byte for byte; `--check` runs in pytest (`tests/test_indexed_certificate.py`, 7 tests), and the measured timings are in `tools/data/indexed-certificate-k1-seconds.json`. As a control, the same pipeline was run at k = 2, not committed: the generated certificate built with the standard three axioms and agrees with the independent membership certificate `Data.cert2` as a set. The method (witnesses not search, derived conditions, numeral data, chunk-measure-pack-chain, maxRecDepth), its trust boundary, its pitfalls and how to reuse it are recorded in `docs/indexed-kernel-certificates-2026-11-30.md`. The generator carries no weight.
- **2026-11-30 — the k = 1 certificate modules build as a single import chain.** The `lean-proofs` CI job builds the whole library at once, and its runner was shut down while the two k = 1 import chains were building alongside other modules (parts took about 410 s there, against 275 s locally). `tools/make_indexed_certificate.py` now defaults to `--chains 1`. The theorems are unchanged; only the import headers and docstrings of `BetaFamilyBalancedPairsK1Closed0`–`7` changed. Notes: `docs/indexed-kernel-certificates-2026-11-30.md`, `docs/beta-klosw-balanced-pairs-stop-go-2026-11-29.md`.
- **2026-11-30 — the Quint balanced-pair replay covers k = 1.** Module `BalancedPairK1` (`proof/quint/BetaNumeration.qnt`) recomputes the 515-pair closure for sigma_1^2 from sigma_1 alone. It expands the frontier for 16 rounds (the depth is 15), computes each pair's children once, and checks size, closedness, balance and coincidence within 3 rounds (the rank is 2), in about 40 s on the TypeScript backend. The round-by-round closure took 177 s for the size alone. Two new mutants are rejected: the frontier truncated to 8 rounds, and coincidence within 1 round. The checker accepts 21 tests and 11 mutations. The replay shares no code or data with Lean.
- **2026-11-30 — the transcendence of xi_{k,m} for every k >= 1 is compiled conditional on KLOSW Lemma 8 and Theorem 9 as typed hypotheses; Lemma 8's proof needs every return word.** `PscVerif.BetaFamilyConditional` defines `Echoing` (KLOSW Definition 4), `Lemma8` (in the form its proof uses, for sigma_k^2, w and the prefix 0) and `Theorem9` (for real beta). `xi_transcendental_of` holds for any predicate satisfying both, and `xi_transcendental` instantiates it with `Echoing`: given `∃ G, ReturnCertificate k G`, xi_{k,m} is transcendental for k >= 1 and m >= 4. Axioms: the standard three. The control `echoing_of_periodic` shows that `Echoing` is satisfiable. Finding: Lemma 8 as stated would apply to the coincidences alone, but its proof factors (x y_i, y_i x) for every return word y_i. The existing certificates start from the first return word only, and two or three return words per k are missing (closing over all of them gives 518 / 133 / 65 / 53 pairs, coincidence preserved). That condition is kept as the hypothesis `ReturnCertificate`, and the audit refuses the seed-only form. Stop/go: proceed with discharging `ReturnCertificate`; stop the formalisation of the rest of Lemma 8 for now. Beta audit: 28 modules, 29 endpoints, 71 refusal controls, 1834 declarations (1241 theorems). Note: `docs/beta-klosw-conditional-2026-11-30.md`.
- **2026-11-30 — the return hypothesis of KLOSW Lemma 8 is discharged: xi_{k,m} is transcendental for every k >= 1 and m >= 4, given only KLOSW Lemma 8 and Theorem 9 as typed hypotheses.** `PscVerif.BetaFamilyReturns` shows that every return word of 0 in w lies in {ε, 1, 11, 111, 1^k 2, 1^k 21, 1^k 211}, for every k (`occurs_mem_cand`). Every image block of sigma_k^2 contains 0, so a return word is internal to a block or the tail of one block followed by the head of the next. It also shows that (0y, y0) is irreducible for 0-free y (`split_return`). `PscVerif.BetaFamilyReturnCertificate` adds the seven candidate pairs to the existing certificates and checks their images: symbolically for k >= 5 with the engine, and by kernel evaluation for k = 1..4, in seconds. This gives `returnCertificate_pos` and `xi_transcendental_klosw`; axioms: the standard three. `ReturnCertificate` is redefined as the properties the proof of Lemma 8 uses (closed, lifted, balanced, coincident, return-closed), without generation from a seed. Control: `seedOnly_not_returnClosed`, since 111 is a return word for k = 2 (position 26 of sigma_2^4(0)) and (0111, 1110) is not in the seed-only certificate. Beta audit: 30 modules, 32 endpoints, 79 refusal controls, 1957 declarations (1340 theorems). Note: `docs/beta-klosw-conditional-2026-11-30.md`.
- **2026-12-01 — the Barge–Diamond model of `H¹` is in Lean (layer H2).** A stationary direct limit of a finite-dimensional rational space is linearly equivalent to the eventual range of its endomorphism. The Barge–Diamond complex of a substitution with a closed two-letter language has one tile edge per letter and one vertex flap per legal word. The substitution's cochain maps commute with the coboundary by telescoping, so they induce a map on `H¹`, whose direct limit is the model `BDH1`. On a connected complex `dim H¹ = |L| − |α| + 1`, which bounds the model; the Fibonacci control is connected with `dim H¹ = 2`. The model's Čech identification (H4) and the formula `3 + β₁(ER)` (H3) remain. No C4/PSC status changes. Locators: [research path and foundations, §5](c4-rank-two-research-path-and-foundations-2026-11-30.md#5-second-increment-layer-h2), `PscVerif.BargeDiamondModel`.
- **2026-11-30 — the KLOSW certificate data are computed in Mojo; Python is an oracle and a renderer.** In response to a review finding (the repository rule that executable computations live in `kernel/`), `kernel/psc/klosw_balanced_pairs.mojo` and the driver `kernel/klosw_certificate.mojo` now compute the closure, children, rank and generation witnesses, and seed of sigma_k^2 as a canonical text packet. `kernel/tests/test_klosw_balanced_pairs.mojo` pins the sizes 515/131/63/51/51/51 for k = 1..6, the k = 1 shape and the witness conditions; a cap raises. The committed packet `tools/data/klosw-certificate-k1.txt` is the driver's output, and a CI step diffs them. `oracles/python/klosw_balanced_pairs.py` reproduces the packet byte for byte for k = 1..6 (`tests/test_klosw_oracle.py`). `tools/make_indexed_certificate.py` only parses the packet and renders the Lean modules, which are unchanged byte for byte. Note: `docs/indexed-kernel-certificates-2026-11-30.md`.

- **2026-11-30 — the nine-deficit net-three cell has a uniform exit, in Lean.** For arbitrary rank lists and mark placements, if all width-(s-1) omissions have net at least two, a net-three end omission forces a return gap of s+1 ranks with negative net. The proof is a residue rotation modulo s+1 that needs no centre-length split and no mark tie-break. Composed with literal C-mark cuts, the exit is a strict `OverlapReach` from Q1(2,s) to a chart of lower rank. A decide-checked calibration has no direct exit. Pitfall: `min` on casts inside `net` defeats `omega`; rewrite with `net_eq` first. [Note](bh-nine-deficit-uniform-selection-2026-11-30.md).
- 2026-12-01 — H3 calibration distinguishes finite-stage and stabilized cohomology dimensions (extra Fibonacci flap gives 3 versus 2); disconnected ER and singular incidence require separate dimension corrections. Written derivation and replay inputs: [H3 note](c4-bd-relative-cohomology-h3-2026-12-01.md). Lean replay unavailable locally; no formal endpoint promotion.

- **2026-11-30 — the net-two cell closes by the same rotation, and least end net four is sharp.** With a gain of one per s-window and threshold zero, the rotation lemma refutes "all s-gaps have net at least one" whenever no width-(s-1) omission has net at most one. A net-two end omission followed by an s-gap of net at most zero lowers the rank, so `exists_admissible_exit` covers every cell with least end net at most three. The decide-checked list `sharpness` (s = 12, L = 30, least end net four) has every width-11 omission of net at least four, so it has no exit of any of the four #664 route types; do not search for a uniform statement at net four with these moves. [Note](bh-nine-deficit-uniform-selection-2026-11-30.md).

- **2026-12-01 — tilted rotation: one Lean theorem for every cell up to a centre bound; correction of the 2026-11-30 "net four is sharp" entry.** With e the least width-(s-1) omission net and K = L - (s-1), G = s + e - 2, running the rotation lemma on T(x) = K S(x) + (e-2) x gives a return gap of G ranks with net at most 2 - e whenever K(e-3) < (e-2)G (`exists_return_of_least`); for e <= 3 this always holds, so any omission of net <= 3, end or interior, yields an exit. Correction: the list `sharpness` (now `residual`) has no exit with entry net <= 3, but it does exit through net-five and net-four returns; the earlier entry's "no exit of any of the four #664 route types" holds only for entry nets <= 3. The real residual is least net 4..6 with a long centre: at s = 12, L = 202 no chart path of depth <= 2 exists and a depth-three path needs a T -> T drain move (gap of t ranks, T(2+a,t) -> T(2+p, t-1-a+w)). [Note](bh-nine-deficit-uniform-selection-2026-11-30.md).

- **2026-12-02 — H3 in relative form and the Fibonacci limit are in Lean.** Eventual ranges preserve exactness for equivariant maps of finite-dimensional rational spaces, so along a five-term exact sequence their dimensions have alternating sum zero; the one lemma needed is that every power of an endomorphism is onto an invariant subspace of its eventual range. The relative sequence `0 → H⁰(K) → H⁰(S) → ℚ^α → H¹(K) → H¹(S) → 0` of the flap subgraph is exact and equivariant, which gives `dim BDH1 + e₀(S) = rank_∞(Mᵀ) + e₁(S) + 1` on a connected complex, with stable rank `|α|` for injective `Mᵀ`. The Fibonacci cochain map is onto modulo coboundaries, so `dim BDH1(fib) = 2`. The comparison `e_q(S) = β_q(ER)` remains, so `3 + β₁(ER)` is not yet compiled; H4, C4 and PSC status are unchanged. Locators: [research path and foundations, §8](c4-rank-two-research-path-and-foundations-2026-11-30.md#8-fourth-increment-h3-in-relative-form-the-fibonacci-limit), `PscVerif.BargeDiamondRelative`.

- **2026-12-02 — H3 is complete in the Barge–Diamond model: `dim BDH1 = |α| + β₁(ER)`.** A graph endomorphism of a finite graph has an idempotent positive iterate on vertices and edges together; its image is the eventual subgraph, whose vertices and edges are exactly the periodic ones. The graph retracts onto it, so the eventual range of the pullback on `H^q` has the dimension of `H^q` of the eventual subgraph. On the flap subgraph this turns the relative formula into `dim BDH1 + β₀(ER) = rank_∞(Mᵀ) + β₁(ER) + 1`, and with injective `Mᵀ` and connected `ER` into `dim BDH1 = |α| + β₁(ER)` (`3 + β₁(ER)` for three letters). Pitfall: rewriting a subtype's value under its membership proof fails ("motive is not type correct"); `subst` the witness equation instead. Matching `ER` with Theorem R's `EventualRange` (step 4), H4, C4 and PSC status are unchanged. Locators: [research path and foundations, §9](c4-rank-two-research-path-and-foundations-2026-11-30.md#9-fifth-increment-the-eventual-range-graph-h3-complete-in-the-model), `PscVerif.BargeDiamondEventual`.

- **2026-12-02 — signed drain replay and boundary correction (written candidate).** #671's undocumented L=202 witness is independently reconstructed; exhaustive depth-three signed Q/T replay gives no lower-rank chart at depths one or two and five at depth three. The untilted rotation at threshold -1 forces negative drain windows for least omission net >=3, with no size bound. General high T return needs an additional lower-counter selection at t=12,a=2,w=-9; the sliding-window correction is documented. The one-edge T descent counterexample at L=25,t=20 does not refute two-edge descent. Python calibration only; no Lean or claim promotion. [Note and replay](bh-nine-deficit-signed-drain-2026-12-02.md).

- **2026-12-02 — Theorem R's `cycle` field is equivalent to `dim BDH1 ≥ 4` in the model.** For ternary data the model's eventual subgraph of the flap graph is isomorphic to Theorem R's eventual-range graph with the vertex tags swapped, since a flap is periodic exactly when both of its letters are; mutually inverse graph morphisms give equal `β₁`. With H3 (`dim BDH1 = 3 + β₁(ER)`) and the existing `cycle_iff_finrank_H1`, the cycle bound `|L| + |R| ≤ |E|` holds iff `dim BDH1 ≥ 4`, also for a length substitution presented by the data (same images, language `legalSeams S`). The presentation's closure properties, the connectivity and nonsingularity hypotheses, and H4 remain; no C4/PSC status changes. Locators: [research path and foundations, §10](c4-rank-two-research-path-and-foundations-2026-11-30.md#10-sixth-increment-h3-meets-theorem-rs-eventual-range), `PscVerif.BargeDiamondTheoremR`.

- **2026-12-02 — positive complementary-gap chain removes the high-T centre-size restriction (written candidate).** If every length-j gap is positive, the negated prefix walk and #671's rotation lemma force a positive gap of each length 1..L-j+1. After a T return, Q-to-Q complementary cuts lower the counter, with a guarded Q-to-T cut at q=t=12,b=2,w=11 to avoid underflow. The deficit budget gives at most six cuts; composition with prior high-Q and boundary routes reaches counters <=11. Exact replay: 51,000 high-T roots and 91,272 complete high reductions; depth-three witness refutes uniform two-cut descent. Counter-zero charts have no Q/T child; no Q/T chart has a one-edge common-start terminal. The new Lean candidate is archived, not imported or kernel-checked. [Derivation, replay and candidate](bh-nine-deficit-positive-chain-2026-12-02.md).

- 2026-12-02 — Nonunit seam-cycle spectral continuation: the existing ternary Galois transitivity and diagonalization interfaces suffice for the written fixed-tensor obstruction; a separate candidate replay preserves the scoped audit's refusal of whole-Mathlib imports. The signed coefficient replay distinguishes singular refresh (possible degree annihilation), wrong transpose, insufficient truncation and reducible/unit cases. See [archived candidate and bounded replay](../archive/2026-12-02/nonunit-galois-refresh/README.md). No proof-bank or governed claim promotion.

- **2026-12-02 — Padded nonunit obstruction, first staged formal replay.** Complementary upper/lower bandwidth filters give a unique tight path at maximum displacement and a central leading corner at minimum positive degree. The written signed-run detector and spectral refresh contradiction remain conditional on the named hull contracts and outstanding Lean bindings. The archived foundational slice has a fresh 19-endpoint axiom gate; exact bounded controls replay 1296 rectangles, 6642 padding identities, 1164 nonunit word-power tests and 4320 refresh entries, with unit/reducible negative controls. [Candidate and reproducible evidence](../archive/2026-12-02/padded-obstruction/README.md). No proof-bank or PSC promotion.

- **2026-12-03 — Every length substitution has a Barge–Diamond presentation.** Consecutive letters of an image word `σ c` abut in the level-one supertile of `c`, so they are legal seams. If `ba` is a legal seam with cut `x` in `supertile c m`, inflating one level places the last tile of `σ b` ending at `β x` (length eigenvector) and the first tile of `σ a` starting there, so the flap `last(σ b) · first(σ a)` is legal. Hence `ofSubst S` (`σ := S.σ`, `L := legalSeams S`) is a model, and step 4 holds for it with the presentation hypotheses discharged by `rfl`. Connectivity, nonsingularity, H4, C4 and PSC status are unchanged. Locators: [research path and foundations, §11](c4-rank-two-research-path-and-foundations-2026-11-30.md#11-seventh-increment-the-presentation-of-s), `PscVerif.BargeDiamondPresentation`.

- **2026-12-03 — Primitivity connects the Barge–Diamond complex.** Consecutive letters of `σᵏ(c)` abut in `supertile c k`, so they are legal seams. A tile joins the start of a letter to its end, and a seam `ba` joins the end of `b` to the start of `a`, so all letters of `σᵏ(c)` are linked. If one `σᵏ(c)` contains every letter, the complex of `ofSubst S` is connected, and step 4 drops the hypothesis `hc`. Injectivity of `Mᵀ`, connectivity of the eventual-range graph, H4, C4 and PSC status are unchanged. Locators: [research path and foundations, §12](c4-rank-two-research-path-and-foundations-2026-11-30.md#12-eighth-increment-primitivity-connects-the-complex), `PscVerif.BargeDiamondConnected`.

- **2026-12-03 — Free-group binding of the signed-run detector; padded chain compiles.** Mathlib's reduced normal form `toWord` is a literal reduced list. `FreeGroup.lift` of the units `1 + X_a` gives a homomorphism through which the literal evaluation factors, on every word. So every nontrivial free-group element is separated by the unitriangular evaluation on its own cut word. The padded-obstruction Lean chain (#683, #686), whose workflow had never passed, is repaired without statement changes: it now compiles, and its 19 + 9 + 20 endpoints plus the 11 new ones are standard-axiom. The direct nonunit routes do not use Theorem R(4), so the H3/H4 steps are off that route's critical path. The coefficient, refresh and padding obligations remain; H4, C4 and PSC status are unchanged. Locators: [binding note](../archive/2026-12-02/padded-obstruction/free-group-binding.md), [research path §7](c4-rank-two-research-path-and-foundations-2026-11-30.md#7-next-steps).

- **2026-12-04 — Minimal homogeneous coefficient of a free-group element.** The coefficient of a word `v` in `g` is the extreme corner of the cut-matrix evaluation of `g` on the target `v`, repeats allowed. By restriction to factors of `v`, every entry above the diagonal is the coefficient of a factor, so the evaluation is unitriangular. If the coefficients below degree `|v|` vanish, the evaluation is `1 + coeff · corner`. At that degree the coefficient is conjugation-invariant and additive, and these elements form a normal subgroup. A nontrivial element has a least positive degree with a nonzero coefficient, at most its number of runs. At the cut word the coefficient is the product of run exponents. The 25 Lean endpoints are standard-axiom; an exact bounded replay compares the readout with truncated Magnus series. The refresh and tensor binding to #681 and the padding obligations remain; H4, C4 and PSC status are unchanged. Locators: [coefficient note](../archive/2026-12-02/padded-obstruction/leading-coefficient.md), [research path §7](c4-rank-two-research-path-and-foundations-2026-11-30.md#7-next-steps).

- **2026-12-05 — Refresh binding; no periodic conjugacy class under a nonunit incidence.** For any endomorphism `φ` of a free group, at the leading degree `d` of `g`, the coefficients of `φ(g)` are the ordered tensor image of those of `g` under the abelianized incidence. The proof expands the unitriangular representation `E w ∘ φ` in the coefficients of `g`; only tight paths survive. Composed with #681's `fixed_tensor_zero_nonunit`: on three letters, an irreducible incidence with `|det| > 1` admits no `g ≠ 1` with `φ^p g` conjugate to `g`. #681's `GaloisTensorDraft` and `LeadingRefreshDraft` had never compiled, because of the removed `Mathlib.Tactic.Omega` and a non-reducible universe-polymorphic index type `WI`; they are repaired without statement changes. Tooling pitfall: a recursive `def` into `Type*` does not unfold `WI α (d+1)` to a product; a reducible `Nat.rec` does. The 21 + 9 new endpoints are standard-axiom, and an exact bounded replay checks 548208 binding instances. Literal padding and the hull composition remain; H4, C4 and PSC status are unchanged. Locators: [refresh note](../archive/2026-12-02/padded-obstruction/refresh-binding.md), [research path §7](c4-rank-two-research-path-and-foundations-2026-11-30.md#7-next-steps).

- **2026-12-05 — Literal padding: padded rectangles factor under a nonunit incidence.** Padding `σⁿ(u i j) = l i u i j r j` conjugates the loop `u00 u10⁻¹ u11 u01⁻¹` by `l0`. The abelianized incidence of the induced free-group endomorphism is the substitution's incidence, so #689's `no_periodic_conjugacy` makes the loop trivial. The reduced word of `x y⁻¹` (strip the common suffix) then gives the literal factorization `u i j = p i q j` that #675 left open, and that excludes branch normalization. This replaces #675's mod-2 nilpotence premise on the algebraic side. The 21 Lean endpoints are standard-axiom. An exact bounded replay finds 3230028 rectangles padded by `σ` or `σ²` over 7794 irreducible nonunit substitutions; all factor. The geometric bridge to `RectangleOrigin` remains; H4, C4 and PSC status are unchanged. Locators: [padding note](../archive/2026-12-02/padded-obstruction/padded-rectangle.md), [research path §7](c4-rank-two-research-path-and-foundations-2026-11-30.md#7-next-steps).

- **2026-12-05 — Rectangle origin, geometric transfer against the literal factorization contract.** A fourfold positive period fixes the actual tile sets at one power; choose shared exterior starts on the left and shared tile ends on the right, then extract the full placed words and row/column pads. A literal factorization gives a common vertex and exact paired rays at one cut; fixed expanding dilation and the two distinctness witnesses force every such cut to zero. An empty suffix uses the existing right endpoint; a tile meeting that endpoint also meets the right open ray. The 18 geometry receipts pass locally, and pinned Mojo and an independent coordinate oracle agree on 1728 rectangles and 12096 separator probes. A reducible determinant-3 centered defect checkerboard is literally padded, branched and has no zero vertex; nonunit alone is insufficient. All eight specialized endpoints compose with #689 in a local dependency-slice kernel replay (six verbatim SectorBridge declarations, import-only local scoping); the full source replay was blocked by an older LieWeights resource failure (exit 137). Original incidence and named Twin/ER inputs remain. No governed claim promotion or H4/C4/PSC closure. [Derivation and replays](../archive/2026-12-02/padded-obstruction/rectangle-origin.md).

- **2026-12-05 — Tree-phase route after #689/#690.** The exact head of #689 passed spectral and padded-foundation CI; the #690 verification-only head `8884540eae42411938ea0ab0dc80065e261aca1f` passed spectral job `145659909619`. A written alternative to the full H4 route constructs an explicit odd sheet phase from the consecutive disjoint twin vertices, normalizes finite graph cochains after an idempotent flap iterate to tile weights plus a potential when ER has zero H1, and reduces phase increments to bounded Pisot discrepancy and a compact skew-product correction. Exact exploratory controls cover 1728 substitutions, 9033 basis normalizations, 60639 edge identities and 312 cyclic refusals; transient pulls and phase swap are checked. Five new Lean audit endpoints are proposed but uncompiled. Collar/topological and actual twin hypotheses remain; no claim promotion. Locator: [tree-phase candidate](../archive/2026-12-05/tree-phase/README.md).

- **2026-12-05 — Tree-phase candidate replay repair.** At `82a323a04059fd48957f58c70402b29d1cea59b0`, job `145695874793` failed on missing decidable equality instances for the eventual subgraph and real arithmetic imports; the separate full `lean-proofs` job `145695874938` was interrupted by runner shutdown. The candidate now declares the existing graph API's decidable equality prerequisites and imports real arithmetic and linarith explicitly. Fresh compile, five endpoint axiom receipts and exact replay are required before merge; no claim promotion. [Tree-phase candidate](../archive/2026-12-05/tree-phase/README.md).

- **2026-12-05 — Actual collar projection and clipped path comparison after #691.** Exact open-collar equivalence on `LocalHull` is closed by small-shift tile transfer and `mem_of_approx`; the ordinary quotient has literal singleton core and doubleton legal-flap charts. Actual inflation scales each anchored trace parameter by β. The endpoint-fixed tip collapse has full ordered tile/flap path sums, including transient flaps, exactly `bdMap₁`; the geometric bonding map is retained in inverse histories. Written compact-Hausdorff/glued-chart assembly and uncompiled Lean candidates remain explicitly separate. Exact exploratory replay on 1054 substitutions: 3162 tile paths, 4838 flap paths, 42806 tile-chart and 43542 flap-chart comparisons, 9676 boundary singletons. Thirty audit endpoints proposed, no proof-bank promotion. [Candidate and exact replay](../archive/2026-12-05/collar-path/README.md).

- **2026-12-05 — H4 hull topology, Čech continuity and finite-stage comparison (archived candidate).** After #692's successful full hosted replay and merge, the ordinary hull admits a homeomorphism to the inverse limit of its actual positive open-collar quotients under bijective inflation. The finite quotients have exactly the tile/legal-flap endpoint gluing. Rational Čech H¹ is constructed from finite nerves, not defined to be the cellular model; compactness, surjectivity and refinement contiguity give continuity and homotopy invariance. The concrete cofinal star covers and their oriented subdivision sums give `actualStageIso`, without a dimension assumption. Actual inflation and the endpoint-fixed compression have equal Čech pullbacks, and their literal tile/seam patch formulas are derived. `compressedBond_mesh_refines` constructs existence of a uniform source refinement; the remaining Lean obligation is its exact elementary path sums `GeometryPathBinding.edgeSums`, not a hull-isomorphism premise. The complete written naturality proof uses a common path-aligned subdivision and contiguity: at each original vertex both assignments select the unique target star, so their potential difference integrates to zero edge by edge. Composing proves H4 mathematically under recognizable primitive expanding assumptions; general recognition is a published written application. The Lean endpoint remains conditional on that one path-sum binding and bijective inflation. No governed promotion, Twin/ER derivation, C4, R(4), or PSC claim. [Derivation and candidate replay](../archive/2026-12-05/h4-topology/README.md) · [source decision](c4-h4-hull-cech-stop-go-2026-12-05.md).

- **2026-12-05 — Reconcile H4 with #694, repair failed collar-path replay.** Main `6727b0e8d132e03b316cdc3e245089e41f90c7b5` includes #694, but run 47574947619/job 145846021661 failed after 2230 prerequisite jobs because the source directory shadowed Lake's compiled module path. Separate the candidate path, give the quotient its explicit setoid, mark real ramps noncomputable and use `Rat.cast_list_sum`. All 30 existing collar-path receipts now pass locally, and the 1054-substitution exact exploratory replay is unchanged. The actual literal-patch and agreement quotients are homeomorphic by identity on representatives and commute with geometric inflation (`sameCollar_bond`); the normalized tile and flap ramps agree. Combined fresh local replay: 116 H4 receipts plus 30 collar receipts, only the standard axioms, and the five unchanged tree-phase receipts pass separately. The independent H1 and foundation controls also pass; locked local Mojo installation is still blocked by the package tunnel and is not credited. Hosted acceptance of the new revision and complete `GeometryPathBinding.edgeSums` remain separate. Update live README, agent/roadmap, source-map and ladder locators, without changing any governed claim. [Repair](../archive/2026-12-05/collar-path/README.md) · [H4 continuation](../archive/2026-12-05/h4-topology/README.md).

- **2026-12-05 — H4 edge-sum partition comparison after #695 (proposed archive).** Replace the common nonuniform graph-cover construction by an overlap-prefix invariant on two actual ordered real partitions: A_i − B_j = c(b_j,a_i) on every strict interval overlap, by predecessor induction using the nerve triangle equations. Equal endpoint labels give exact representative sums. The proposed `bindingOfAligned` consumes actual trace membership and an ordered target-subedge list (diagonal pauses only), deriving the existing `GeometryPathBinding.edgeSums`; constructing those geometric witnesses from literal inflated cell charts remains open in Lean. Independent exact calibration covers 1054 substitutions, 3162 tile paths, 4838 flap paths and 722622 overlap-prefix comparison incidences across 45 distinct geometric profiles. Candidate source not locally elaborated, no new kernel receipt or governed promotion. [Continuation](../archive/2026-12-05/h4-edge-sums/README.md).

- **2026-12-06 — H4 literal path identity formally discharged at the recognizable scope (local closure candidate).** The original overlap-prefix and ordered-word reduction compiles. Actual child and seam memberships give the clipped tile/flap charts; the full source flap alignment has five intervals, and arbitrary literal tile words concatenate their three-subedge cores and five-interval internal seams by structural recursion. `H4Closure.geometryBinding` supplies every geometric refinement and `GeometryPathBinding.edgeSums` itself. `H4Closure.h4` internally chooses a positive collar and `h4_equivariant` supplies actual inflation compatibility under finite, primitive, expanding substitution and explicit bijective inflation. Pinned local proof closure; the separate hosted/native gate and governed registration are not promoted. No recognition theorem, Twin/ER, R(4), C4, BH, A1′ or PSC conclusion. [Full source and replay](../archive/2026-12-05/h4-edge-sums/README.md).

- **2026-12-06 — Source-bound one-dimensional orbit display.** The interactive Three.js/D3.js viewer reads the literal named evidence projection; exact integer replay checks all 24,576 recorded ternary coordinates/letters and 12,288 lift cells, including the nonunit refusal. The 60-frame Tribonacci README hero uses seam-split return-map display interpolation rather than representing a closed orbit or ternary translation flow on T²; the separate cube mode represents the three-coordinate leaf and Fibonacci calibrates the actual binary torus flow. Local conformance covers data binding, seams, controls, and offline fallback; hosted and live WebGL/CDN validation remain distinct. No covering or theorem-status promotion. [Viewer and replay](rauzy-torus-stop-go-2026-10-21.md#interactive-and-animated-viewer-2026-12-06).
- **2026-12-07 — C4 actual stack graph bonding and Čech binding (locally kernel-verified continuation).** Integer-length offsets give fixed-denominator chart cuts; the bounded stable projection and physical remainder put every forward orbit of a rational-length cut in a finite integral lattice ball. Closing the old vertices and edge midpoints under actual inflation and inserting all their marked representatives leaves the quotient relation unchanged, subdivides loops without deleting edges, and supplies a forward-invariant finite graph. Right-open physical charts and next-cut induction give full literal oriented inflation paths, including transient flaps. The exact open-star partitions prove finite-stage Čech naturality; stationary continuity and the existing stack pullback injection yield an equivariant injection of actual stack H¹ into ordinary BDH1. The literal graded edge matrix is the transpose of the cochain matrix. Local replay audited all 47 named endpoints using only standard Lean axioms. The choice of a sufficiently small divided-length collar is internal; rank two retains the explicit eigenphase-detection premise. Remaining: general eigenphase detection, full spectral exclusion and raw/stack graded-label/strict-carrier binding, unit and higher-rank cases; no governed C4/PSC promotion. [Source and replay](../archive/2026-12-07/c4-stack-bonding/README.md).
- **2026-12-07 — C4 priority 2, higher-degree spectral exclusion.** A finite-function peripheral annihilator and exact-sequence transfer retain the nilpotent and periodic edge channels; the written actual BD-to-stack transfer restores the lost finite-stage nilpotent exponent and vertex boundary contribution. In the irreducible nonunit cubic, the absolute algebraic field norm of every incidence root is the same D>1, and every full ordered tensor-degree-d weight has norm D^d. Thus incidence/peripheral support gives coprimality in every d>=2, with exact unit determinant resonances as controls. The isolated pure Lean replay audits 27 endpoints (23 algebra/tensor, four controls); actual BD/stack transfer and spectral Sylvester assembly still require full source-bound replay. [Derivation and replay](../archive/2026-12-07/c4-stack-spectrum/README.md).
- **2026-12-07 — C4 priorities 3–4, whole-tile collar and graded/strict algebra.** A direct central-plus-two-seam cochain decomposition yields incidence/peripheral support on every closed triple language when images have at least two letters; a singleton negative control refuses the stronger rectangle assertion. Literal occurrence counts bind to the existing graded edge operator. The ordered polynomial truncation has an exact square-zero top kernel, the actual generator map acts by the full ordered tensor, and coherent labels exist uniquely from degree one with unique commuting-path pullback. A nonzero first-defect intertwiner rules out neutral carrier root support in the nonunit regime. Isolated kernel replay adds 64 collar/graded and four strict-wall endpoints, for 95 new pure receipts across both increments. The raw-cut/actual interval and Twin/ER assembly are isolated candidates, not claimed compiled; legal geometric closure and inflation commutation, general eigenphase detection, actual strict-fork extraction and ER remain explicit obligations. No C4/PSC promotion. [Derivation, boundaries and replay](../archive/2026-12-07/c4-graded-paths/README.md).
- **2026-12-07 — C4 actual legal collar/finite interval continuation (63 new isolated kernel receipts).** Literal located decoration of the actual hull proves legal child closure and raw erasure; singleton-image rectangle defects are transient because consecutive singleton lengths increase by the actual dilation, so the original collar operator has incidence/peripheral root support without passing to a power. The repaired actual BD tile/flap annihilator, stationary-stage nilpotent repair and exact finite PathMap vertex channel give the finite edge root bound under the actual equivariant injection. Positive affine trace transport and exact stopping-time/midpoint uniqueness give literal inflation-path commutation and actual bounded read paths; the verified degree-one bridge constructs the higher-degree IntervalCertificate from physical binding data, with no assumed graded-label compatibility. The grouped actual hull/BD source-body replay accepted 63 new endpoints using only standard axioms, including the stationary singleton negative control; original 95 pure receipts are retained. The full concrete raw-cut/whole-tile/rational-vector witness and actual chain-quotient specialization still require full module replay (969 pinned mathlib objects restored, then actual build memory failure). Strict-carrier fork extraction, general eigenphase detection and Twin/ER remain explicit; no C4/PSC promotion. [Derivation and gates](../archive/2026-12-07/c4-literal-interval-closure/README.md).

- **2026-12-07 — C4 real-flow eigenphase detection (generic kernel closure; actual source adapters pending).** The standard minimal compact Hausdorff real-flow detection theorem is now proved in a single fresh pinned Lean translation unit. Continuous-time orbit averages construct an invariant regular probability without an invariance premise, a non-RP pair yields separated open sections with constant mass and a continuous equivariant complex L² indicator, and the compact symmetric covariance operator separates its nonzero realized differences using finite-dimensional joint eigenspaces. Continuous coefficient normalization and a unique real covering lift give actual real-frequency period-one phases. All 32 audited endpoints use only the three standard axioms; null-singleton and equal-value controls pass. The direct literal-hull and five downstream actual-stack source consumers are written but not freshly kernel-replayed: two of 37 main hull prerequisites passed before the slow sequential rebuild was stopped. The historical stack graph proof remains byte-matched with its 47 receipts; no new stack, nonunit-spectrum, C4, governed claim, or PSC promotion is made. [Proof, exact receipts and separate replays](../archive/2026-12-07/c4-eigenphase-detection/README.md).

- **2026-12-07 — C4 actual physical witness construction (23 isolated endpoints).** Equal located triples give identical ordinary open collars throughout the closed central interval, including both legal seams. Finite forward closure inserts every valid grid representative and old midpoint, preserving the original affine quotient and giving same-grid edge lengths and literal whole-tile paths. The positive left length eigenrow proves rational length independence directly from irreducibility of the cubic, without the predecessor's extra PisotData premise. The divided-grid representation chooses unique rational vectors whose actual real length identities give both degree-one path equations. All 23 source-body receipts pass (the two previously interrupted exit-status observations replay byte-identically with exit 0). Full actual raw-cut/stack quotient, stationary composition and phase-detection specialization remain separate uncompiled gates. No claim promotion. [Construction and replay](../archive/2026-12-07/c4-physical-witnesses/README.md).
- **2026-12-07 — C4 literal strict carrier and periodic TT reduction (39 isolated endpoints).** The coherent raw labels construct a least visible degree at least two and a nonzero exact ordered-tensor intertwiner for any finite balanced distinct carrier with literal commuting tracks. Actual StrictSystem zero-return children supply those tracks and multiplicities, so its child matrix cannot have only incidence/zero/root-of-unity support in the irreducible nonunit ternary case. Endpoint-corrected fixed counts give the one-sided surplus bound 2b+9 in the ternary TT application; a genuine fork requires injective actual ordered-pair recovery, not merely a redundant top parametrization. The finite common-phase and geometric-tail proof establishes the closed-unit-disk conclusion from bounded-above real power sums including multiplicity, without diagonalizability. All 39 isolated endpoints exit 0 with standard axioms; the actual fixed-hull adapter, powered integral cofactor/trace/Kronecker composition, geometric pair realization and stable-disjoint relation, actual eigenphase adapter and Twin/ER remain explicit, not newly certified. [Literal and analytic proof gates](../archive/2026-12-07/c4-strict-leading-defect/README.md) · [source decision](c4-strict-leading-defect-stop-go-2026-12-07.md).

- **2026-12-08 — C4 actual integral trace cofactor after #700 (local source-bound candidate).** Invariant-quotient dimension induction proves the full characteristic-root multiset identity for powers, including Jordan multiplicity. The actual Parikh-rank integral quotient is monic and equals the rational kernel cofactor. All-power upper surplus bounds force every complex cofactor root into the closed disk; the simple number field of a nonzero root supplies the exact Mathlib Kronecker implication in arbitrary rational extensions. The literal occurrence incidence, powered raw matrix and true fixed-hull classification now force actual positive-period top collisions without a presumed TT spectral assertion. Fresh gate: 59 new named endpoints, the four formerly separate actual-count receipts and the retained predecessor groups; no nonstandard axiom. General C4 is unchanged. [Trace/cofactor source and replay](../archive/2026-12-08/c4-trace-cofactor/README.md).
- **2026-12-08 — C4 actual periodic stable fork and legal restriction (local source-bound candidate).** Long literal descendant partitions force a state legal on both tracks: charge any bad occurrence to a genuine interior raw parent seam, injectively on occurrences, then filter by both legal infixes and inherit exact child closure. Derive rational length independence from the irreducible actual incidence, recover the literal carrier from the two raw tracks, and use their common periodic lattice difference for complete base-solenoid equality. Nonerasing forward persistence extends tile-disjointness to every raw level. The unbounded actual trace surplus now supplies two distinct stable companions at a common positive raw return, and `base_stable_fork` has the exact earlier `C4StrictAssembly` fork type without extra seed legality, pair-recovery or steady relation premises. The combined new empty-output replay accepted 51 complete canonical modules, 338 axiom receipt lines (337 distinct names; 117 new endpoints including 58 final-fork, 66 retained geometry endpoints); all use only standard axioms or none. All six byte/receipt refusal controls pass. Exact declaration slices avoid the unneeded historic import chain; full independent physical/stack/eigenphase/interval and Twin/ER assembly, stable uniqueness, unit/higher-rank cases and governed C4/PSC remain separate. [Final fork](../archive/2026-12-08/c4-final-fork/README.md) · [source decision](c4-final-periodic-fork-stop-go-2026-12-08.md).

- **2026-12-08 — C4 actual nonunit rank-two Twin/ER assembly (local source-bound candidate).** Full literal phase detection supplies RP and no-small-dense-shift; full actual raw-cut grid, stationary graph injection, literal physical paths and rational vectors supply interval certificates and independent stable uniqueness. Rebuild the previously accepted strict fork against the full restored stable relation, degree-one and strict assembly modules; both original Twin consumer arguments are constructed. Primitive raw seam occurrence gives both ER endpoint projections. General relative BD cohomology plus arbitrary finite graph rank-nullity and the actual ER vertex/edge equivalences gives `dim BDH1 + |V(ER)| = 4 + |E(ER)|`, without ER connectedness. Actual H4 and three independent rational circle classes give dimension at least three; the actual rank-three wall with constructed interval/RP inputs excludes equality under rank two. Thus actual ER cycle and all three EventualRange fields follow, and `theoremR_rankTwo_nonunit_actual` and the odd-determinant obstruction carry no separate ER/dimension/stack/fork premise. Stated primitive recognizable nonunit irreducible ternary Pisot and actual rank-two inputs retained. 59 complete canonical modules, one exact quotient slice, 145 complete archive modules; 1165 receipt lines (1162 distinct names, 32 new endpoints), standard axioms only, five explicit source repairs and six refusal controls. Original archives and claim statuses unchanged; unit/higher-rank, independent transfer of standing geometric hypotheses, general C4/PSC and publication remain separate. [Actual assembly and source replay](../archive/2026-12-08/c4-rank-two-assembly/README.md) · [source decision](c4-rank-two-assembly-stop-go-2026-12-08.md).

- **2026-12-05 — Rectangle origin; no rank-two residue under the named inputs.** #675's written route from seam twins to padded words is formalized over #689's factorization. Common vertices `aᵢ < 0 ≤ bⱼ` on the shared rays give the cell words and pads (`exists_word`, `inflate_word`, `left_pads`, `right_pads`). The literal factorization gives one cut `z`, and agreement extends across `p i` and `q j` to `(-∞, z)` and `(z, ∞)`. `separator_zero` forces `z = 0`, so `RectangleOrigin` holds under an irreducible nonunit incidence, without the nilpotence-mod-two premise. Theorem R's even determinant makes `|det| > 1` automatic for an irreducible incidence, so `Twin` and `EventualRange` exclude an irreducible incidence outright (`no_rank_two_residue`). The 16 Lean endpoints are standard-axiom. An exact bounded replay over the 7794 substitutions checks 3133728 seam rectangles, each with its only factorization cut at the origin. Negative controls: equal rows always admit a cut left of the origin, and a letter strictly inside its own image gives a fixed tiling with the origin inside a tile (3312 substitutions). Tooling pitfall: `omega` needs the sign half of `abs_cases`, not only `|d| = ±d`. `Twin` and `EventualRange` remain inputs; H4, C4 and PSC status are unchanged. Locators: [origin note](../archive/2026-12-02/padded-obstruction/rectangle-origin.md), [research path §7](c4-rank-two-research-path-and-foundations-2026-11-30.md#7-next-steps).

- **2026-12-07 — Residue assembly: EventualRange reduced to its cycle bound.** Under primitivity (`∃ k, ∀ c a, a ∈ σᵏ(c)`), every letter has a legal successor and predecessor inside `σ^(2k)(c)`, and six flaps carry a seam to periodic letters on three letters (`g⁶∘g⁶ = g⁶`, by `decide`). So Lemma 7(2), the vertex fields of `EventualRange`, is proved. An irreducible incidence gives `det M ≠ 0`, so the model's `incT = Mᵀ` is injective and H3's step 4 applies: `no_twin` needs only a connected eventual range and `dim BDH1 ≥ 4`, and `no_twin_of_cycle` only the finite cycle bound. The 19 Lean endpoints are standard-axiom. An exact replay closes the legal seams under the flap. Over the 7794 substitutions, 7746 are primitive and all satisfy Lemma 7(2). 3156 meet the cycle bound, and all 3156 have a connected ER graph. Among all 59319 substitutions, Lemma 7(2) fails for 7881, none primitive. Tooling pitfalls: an index rewrite inside `l[i]` needs `getElem_append_right` followed by `congr 1; omega`, not `rw` on the index; a finite statement about all maps `Fin 3 → Fin 3` closes by `decide`. `Twin` (C4) remains; H4, C4 and PSC status are unchanged. Locators: [assembly note](../archive/2026-12-02/padded-obstruction/residue-assembly.md), [research path §7](c4-rank-two-research-path-and-foundations-2026-11-30.md#7-next-steps).

- **2026-12-08 — Correction to the two entries above (merge with main after #692–#700).** #692 had independently archived the same geometric half under the same names (`RectangleOriginDraft.lean`, `rectangle-origin.md`). At merge, main's archive is kept unchanged, and this branch's parallel module and its `check_rectangle_origin.py` replay are not merged: the 2026-12-05 entry's 16 endpoints and 3133728-rectangle replay are no longer archived. Its new content survives in the [residue assembly](../archive/2026-12-02/padded-obstruction/residue-assembly.md), now built on #692's `no_twin_eventualRange_nonunit`: Theorem R's even determinant discharges `|det| > 1` (`det_ne_zero_of_irreducible`, `one_lt_norm_det`, `no_rank_two_residue`). Process pitfall: check `origin/main` for a parallel archive of the same obligation before naming a new archive file.

- **2026-12-08 — Second correction (merge with main after #702).** #702's `C4EventualRangeProjections` (`archive/2026-12-08/c4-rank-two-assembly/`) independently proves Lemma 7(2) as the left/right projections, the injective incidence cochain and cycle⇔dimension, without assuming a connected eventual-range graph. So this branch's Words, Seams and Fin3 sections of `ResidueAssemblyDraft.lean` (19 endpoints, `no_twin_of_cycle`, `no_twin`) and `check_residue_assembly.py` are not merged. Only the determinant discharge stays: `det_ne_zero_of_irreducible`, `one_lt_norm_det` and `no_rank_two_residue` (Theorem R's even determinant plus irreducibility gives `|det| ≥ 2`, #692's nonunit premise), 3 endpoints (`VERIFIED_ENDPOINT_RECEIPTS 3`). The retired replay's finite observation is worth not recomputing: over images of length 1–3 with irreducible incidence and `|det| > 1`, 7794 substitutions, 7746 primitive, all satisfying Lemma 7(2); 3156 meet the cycle bound `|L| + |R| ≤ |E|`, all with connected eventual-range graph; over all 59319 substitutions Lemma 7(2) fails for 7881, none primitive (removed script, recoverable at `a67a196`).

- **2026-12-08 — Direct actual nonunit ternary rank-two exclusion after #702 and #701.** The two actual witness bodies from #702 compose with #692's rectangle-origin contradiction on the identical original incidence matrix; no parity case split, connected-ER assumption, or new geometry premise is needed. A fresh finite-splitting-field norm replacement of the tensor fixed-vector proof retains the exact old ordered tensor section; all twelve downstream archive sources replay verbatim. At determinant one the common root norm is one, so that argument cannot exclude the unit case. The integer determinant corollary restricts the remaining rank-two branch to absolute determinant one. Archive-only, human review pending, no general C4/PSC promotion. Locator: [direct exclusion](../archive/2026-12-08/c4-nonunit-exclusion/README.md).

- **2026-12-08 — Repository-first C4 unit frontier decision.** [Endpoint audit and continuation](c4-unit-frontier-and-endpoint-audit-2026-12-08.md): #703's actual scoped nonunit rank-two exclusion is archived. Reuse older Lemma U/NI, Mod3Sieve and the strict-system reductio wrappers before new algebra. Separate raw scattered-count leading defects from nonunit coherent-label lifts; prioritize actual swap-odd cofactor transport and the equal-weight unit obstruction, with the independent conditional Twin/ER parity route. No new theorem or governed status. [Route preflight policy](research-route-preflight.md) requires current repository consultation and a source-bound receipt before new routes, backed by a staged Git hook and PR check. Historical failed/pending receipts remain.

- **2026-12-09 — Unit leading-defect milestone after #704 (archived candidate).** The determinant-independent raw word layer uses actual ordered sublists; lower-degree equality makes the nonlinear word substitution's first layer the ordered tensor. The literal red columns retain repeats and order. Under actual swap closure, the signed lift factors transport through the unsigned Parikh kernel, not an identification of the entire kernel with the odd subspace. Transitive cubic conjugacy and the unit root product force equal exponents for torsion; incidence resonance adds exactly one coordinate and requires the determinant sign at the actual power. Conditional legal-track periodic injection leaves flat degrees 3m/3m+1 and odd degrees 3m (with the precise coordinate conditions). Repeated/omitted/reordered occurrence, non-Pisot/reducible, both unit signs/Galois types and degree-5 controls. Fresh post-reset hosted Lean and Mojo replay [48278392033](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48278392033) at `9826ee534dc925c21c99de7669055717b846c35d` passed: 119 new audited named endpoints, 206 predecessor receipts, 32 complete canonical modules, and 1,449 independently checked ordered coordinates. The first attempted replay stopped on a stale merged #704 proof-bank source-line pointer, since regenerated. No unit carrier extraction, geometry recovery, degree bound, governed promotion or C4 closure. [Archive and replay](../archive/2026-12-08/c4-unit-leading/README.md) · [stop/go](c4-unit-leading-stop-go-2026-12-08.md).

- **2026-12-10 — positive determinant-two family extension.** Reuse the existing square certificate for k=1 via the actual ordered reduction and even/odd descendant bridge; the 11 edge occurs in sigma²(2) for k=1. The 48-pair uniform carrier includes k=4, and the narrower origin-cycle classification remains unchanged. No claim beyond exact Lean and endpoint replay; see [positive parameter extension](c4-family-positive-parameter-2026-12-10.md).

- **2026-12-10 — Raw literal degree-three layer bound to the canonical determinant sector (archived candidate).** `StrictSystem.deg23_iii` already holds for *every* strict system through its swap closure and `lexNorm`, flat carriers included; do not reprove the sector for flat/unit cases. #705's raw columns are the canonical `K₃` and its literal first degree is `defectDegree C`. Consequences on the actual ordered occurrence operator: `D₃ N = det M · D₃`, integral det-harmonic `K₃` coordinates, `1 ≤ rank D₃ ≤ 2`, with no unit/swap/injectivity premise. The sector `Lie₃ ∩ ker(Φ₃ − det M)` has exact dimension 2 for both unit PIP fixtures and `011/2/120`, so no shuffle-only contradiction exists; the census state is a non-harmonic refusal control. `#print axioms` names containing a prime break `check_receipts.py`'s quote regex; audit unprimed endpoints. Lean search paths need one object root per package: merge replayed slices and full canonical objects into a single `PscVerif` directory. [Archive and replay](../archive/2026-12-10/c4-raw-degree-three/README.md) · [stop/go](c4-raw-degree-three-stop-go-2026-12-10.md).

- **2026-12-05 — H4 ordinary-hull Čech comparison (written, not promoted).** Use the closed exact open-collar relation in `LocalHull`, realize precisely the legal tile/flap intervals including boundary and parallel-edge cases, and keep the actual geometric bonding map for the inverse limit. Cofinal finite open covers and onto nerve comparison give Čech continuity in both directions; cofinal subdivided graph stars and the endpoint-fixed cellular homotopy give the cochain path sums, including transient flaps. Primitivity and recognizable expanding literal inflation remain explicit, as do H3's additional hypotheses. The earlier exploratory local compilation inventory survived only as a written checkpoint, not source-bound receipts. Reconstruct the eight modules and the finite-graph naturality comparison before formal H4 or any governed promotion; no C4/PSC closure. [Written proof and verification boundary](../archive/2026-12-05/h4-closure/README.md), [stop/go](h4-ordinary-hull-stop-go-2026-12-05.md).

- **2026-12-11 — Correction to the entry above (merge of #693 with main after #707).** Its remaining formal debt (reconstruct the H4 modules and the finite-graph naturality comparison) was discharged at the explicit primitive expanding recognizable scope by the later [h4-topology](../archive/2026-12-05/h4-topology/README.md) and [h4-edge-sums](../archive/2026-12-05/h4-edge-sums/README.md) archives (`H4Closure.h4`, `H4Closure.h4_equivariant`). The written checkpoint is retained as a historical record only; no new obligation and no promotion.

- **2026-12-11 — Best–Peres independent replay and research redirection.** Pinned external source `84f475a9b5fa8d0163fb2604c584fbd2ad70ce65`, fresh separate Lean 4.24.0 replay [48860772376](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/48860772376), both endpoint propositions and exact five/four literature-axiom sets. Tagged unmatched-tile count bounds noncommon length; use existing seed-patch occurrence/density equivalence for all actual swap seeds, not a duplicate spectral proof. Preserve the distinction between a credible external closure candidate, the native standard-only proof bank, and independent human validation. Native constructive/source/parameter and C4/H4 obligations and genuinely nonstationary S-adic uniformity remain. [Audit and correspondence](best-peres-2026-12-11-audit.md).

- **2026-12-12 — Classical stationary theorem and research redirect.** Liu–Liu / PaperLib at `c563da3cfb34c6d5f92a43ef54308b0029b3ff4e` supplies the finite-alphabet irreducible stationary shift and suspension theorem with standard-only axiom verification reported by independent maintainers. Source identity checked at the pinned revision. Register the external theorem; preserve the separate native source correspondence, constructive/finite-support certificates, effective bounds, C4/H4 and nonstationary objectives. [Pinned audit](psc-external-closure-2026-12-12.md).
- **2026-12-12 — Executable contraction candidate (uncompiled).** Indexed literal rows and exact cubic block checks proposed; five independent rational calibration tests passed. Native toolchain and Lean reflection remain outstanding. [Scope and replay](best-peres-executable-contraction-2026-12-12.md).

- **2026-12-12 — Uniform literal/greedy beta nonconjugacy (written corollary and native candidate).** The actual connected eventual flap graphs are a square for the literal determinant-two family and stars for the greedy comparator; rational first Čech ranks are 4 versus 3 for k≥2 and 4 versus 5 at k=1 (the greedy digits are 20102, not 122). Barge–Diamond Theorem 4 gives nonhomeomorphism of the tiling spaces, hence symbolic nonconjugacy. The candidate also discharges native comparator recognition by unique placed markers and exclusion of consecutive unmarked parent labels, proves the actual unit-suspension/positive-roof homeomorphism and composes H4. `Psc.C4FamilyNonconjugacyFinal.every_positive_parameter_no_shift_conjugacy` has only the positive parameter hypothesis. The written theorem and archived local Lean acceptance are separate from hosted CI and proof-bank registration; no general PSC or spectral status changes. [Derivation and exact replay](c4-family-nonconjugacy-2026-12-12.md).
- **2026-12-12 — Literal rank binding candidate (uncompiled).** Native offset injectivity and decreasing-rank path proof source; six independent oracle tests pass. Serialized cubic comparison and complete carrier lifting remain pending. [Scope and replay](best-peres-rank-binding-2026-12-12.md).
- **2026-12-12 — Exact coefficient and integral-lift candidate (uncompiled).** Independent serialized Tribonacci replay passes, including forged witness controls. Native cubic recurrence reflection and integral lattice code proposed; actual Lean payload reflection remains pending. [Scope](best-peres-field-binding-2026-12-12.md).

- **2026-12-12 — BH aligned-swap membership elaboration (tooling pitfall).** The private-definition membership proof did not simplify as expected; use the canonical nested constructor at the literal aligned-swap membership step rather than unfolding or repeatedly simplifying the private definition. The corrected native BH module compiled with `-DautoImplicit=false -DwarningAsError=true`, and all 17 dedicated recursive receipts were standard-only. No mathematical premise changed. [Exact proof and replay note](../archive/2026-12-12/c4-quantitative-realization/BH-proof-notes.md#controls).

- **2026-12-12 -- G1 direct source transfer (route refinement and tooling pitfall).** Extract positive-rank small-cycle construction from pinned PaperLib rather than apply a prefix-specific literature megatheorem or translate full hull dynamics. Local broader Mathlib cache acquisition exceeded memory; narrow dependencies to the direct proof, retain exact fresh cross-source replay as acceptance. [Scope and source](psc-native-g1-correspondence-2026-12-12.md). No mathematical promotion by this note.

- **2026-12-12 — G1 post-merge verification repair (candidate).** The externally merged #717 had no successful 37-endpoint cross-source replay at inspection. The historical hosted failure at Cyclicity exposed stale native dependency binding after the compatibility proof was merged; the extracted comparison header also misbound the upstream proof's `hℓ` name. Retain all failed and native-only receipts, anchor native source pins to actual merged main, repair only the binder, and preserve full exact upstream/receipt checks. No #44 or #46 closure or mathematical status promotion. [Repair boundary](../archive/2026-12-12/paperlib-native-g1/README.md#post-merge-verification-repair).

- **2026-12-12 — Successor repository register.** Separate quantitative, S-adic, homological, spatial, Rauzy/adelic and rigidity research from the stationary theorem; use the existing S-adic name, share finite-math-kernels, retain conditional coincidence-rate and geometry boundaries, and stop the blanket nonunit homological/strong finiteness inferences. [Research design and name register](psc-successor-repository-register-2026-12-12.md). No repository creation or claim promotion.
- **2026-12-13 — Native G1 generated-inventory repair (integration).** Historical #717 replays failed closed on stale proof-bank inventory following the merged Cyclicity compatibility change. Regenerate both inventories canonically and include inventory-only changes in the affected replay path filters; retain unchanged test bodies and the 37-receipt source gate. [Evidence boundary](psc-native-g1-correspondence-2026-12-12.md#generated-inventory-repair-after-722). No mathematical promotion.

- **2026-12-12 — G1 Lean 4.36 closed-index reduction pitfall (candidate repair).** Exact #722-head run 49049594494 passed the pinned PaperLib build and source controls and freshly compiled fifteen native predecessors, then left nine vector-indexed polynomial goals in `wedge2_transpose_mul_mul`. Keep the same lookup table and theorem but express the closed `Fin 3` lookups with equality conditionals so the existing `fin_cases; simp; ring` route normalizes indices on both toolchains. Preserve the exact failed log and require a fresh 37-receipt replay; no G1, #44 or P0.2 promotion follows from the repair. [Failure and controls](../archive/2026-12-12/paperlib-native-g1/README.md#post-merge-verification-repair).

- **2026-12-13 — Combined G1 cross-toolchain repair.** The conditional-table #727 candidate failed the full actual native module at later trace/determinant identities. Preserve public vector definitions and six kernel-checked closed-entry lemmas; strict native compile and four recursive identity receipts pass. Combine #724 generated-source and replay-trigger changes, regenerate the actual new inventory, and require both independent native geometry and full 37-receipt cross-source replay. [Combined evidence](../archive/2026-12-12/paperlib-native-g1/README.md#combined-source-and-inventory-repair). No claim promotion.

- **2026-12-13 — Laurent chain and native wedge moment (route refinement).** PaperLib's positioned signed edge chain admits an exact degree-two moment dictionary with native K2; the complete ordered reduction translates each child by the actual cumulative prefix. The distinct balanced words 0110/1001 have equal degree-two counts but nonzero full Laurent chain, so reject a converse from moment zero or wedge rank to the full chain. [Candidate scope and proof route](psc-paperlib-intermediate-correspondence-2026-12-13.md). No mathematical promotion before independent cross-source replay.

- 2026-12-13: #46 packet-premise reflection separates finite literal support from redundant serialized row/seed-ID metadata; unresolved interval signs refuse rather than approximate. See `archive/2026-12-13/renewal-packet-premise-reflection/README.md`.

- 2026-12-13: #46/#728 hosted archive replay must set Lean `--root` to the recovered upstream-source directory or the archive-source directory, not the native package CWD. Both #721 (run 49051748123) and #725 (run 49057778100) completed native build then refused the out-of-root source. This is an invocation repair, not a proof or claim-status change; see `archive/2026-12-13/renewal-packet-premise-reflection/README.md`.

- 2026-12-13: #728 repaired head 8ffaca8 completed its hosted native packet-premise reflection (run 49096399206, fifteen named standard-only receipts, two positive fixtures, eight Lean refusals); route correctly refused the moved main after #729. Reconcile without replacing #729 or the immutable packet-source pins; preserve historical receipt in `archive/2026-12-13/renewal-packet-premise-reflection/receipts/hosted-8ffaca8.md`. Fresh checks and upstream acceptance remain gates.

- **2026-12-12 — Exact Best–Peres metric source/toolchain boundary (candidate).** The original tagged-word definitions elaborate at native Lean 4.34.0-rc2; the unrelated upstream Laurent algebra uses the Lean 4.24.0 Mathlib Finsupp API, which no longer elaborates unchanged. Extract the literal source declarations through aligned byte-for-byte; verify the full original upstream source and projected inequality separately at its original toolchain. The native adapter retains the projected estimate as an explicit proposition hypothesis and has 17 local standard-only recursive receipts, not a cross-toolchain proof import; no new project axiom, canonical promotion or external literature-input discharge. [Proof and replay](best-peres-source-binding-2026-12-12.md).

- **2026-12-13 — Best–Peres source correspondence reconciliation after #727/#729/#728.** The earlier reconciled head failed the native replay and dependent repository gates on the stale generated proof-bank inventory. Preserve the latest accepted generated inventory, kernel-checked Cyclicity compatibility lemmas and all ledger entries, then re-pin the fresh actual-source replay and route receipt to current main. Original source projection and controls passed on the historical head; new exact-head gates remain mandatory. No candidate proof statements or literature inputs changed. [Scope and evidence](../archive/2026-12-12/best-peres-source-binding/README.md#reconciliation-after-727-729-and-728).

- **2026-12-12 — Ordered renewal certificate and recovered long witness (candidate).** The actual standing-PIP specimen index 540 is `01/22/100`; the old 48,020-letter length now has both literal words and a 47-step ordered factor ancestry from swap seed `21/12` (maximum infinity-norm prefix discrepancy 12). Independent exact replay finds 1,502 normalized / 3,002 ordered terminal states and verifies the retained words. The Mojo export candidate reuses the normalized bounded builder, reconstructs literal multiplicities and cut addresses, and refuses caps. Thirty independent controls passed; local Mojo is unavailable and serialized native Lean binding remains open. [Scope and evidence](renewal-certificate-2026-12-12.md).
- **2026-12-13 — Laurent chain and native wedge moment (route refinement).** PaperLib's positioned signed edge chain admits an exact degree-two moment dictionary with native K2; the complete ordered reduction translates each child by the actual cumulative prefix. The distinct balanced words 0110/1001 have equal degree-two counts but nonzero full Laurent chain, so reject a converse from moment zero or wedge rank to the full chain. [Candidate scope and proof route](psc-paperlib-intermediate-correspondence-2026-12-13.md). No mathematical promotion before independent cross-source replay.

- **2026-12-13 — Higher Laurent symmetric prefix moments and strict growth obstruction.** Distinguish the permutation sum of ordered defect coordinates from the full tensor: repeated prefix labels require falling-factor corrections and multiplicities; arbitrary alternating prefix tensors are invisible. A complete literal strict system yields a real disjoint positioned cut pair and hence a fast-growth closed chain; finite-cycle comparison transfers the lower bound to every specified nonzero closed chain. Keep the separate pinned small-cycle replay and exact native/source gates. [Mathematics and evidence](psc-paperlib-higher-moments-2026-12-13.md). No status promotion before acceptance.

- **2026-12-13 — Higher Laurent current-base reconciliation.** Incorporate the independent renewal/Best–Peres/roadmap main changes; all 20 actual native sources, six PSC parcel pins and 21 external source pins are unchanged and rechecked. Preserve prior three narrow diagnostics and the original hosted queue; the adjacent Cyclicity 4.36 failure is recorded separately and the open #730 repair is not presumed accepted. Require both fresh exact-head jobs and all gates, with no widened theorem or proof-bank change. [Evidence](psc-paperlib-higher-moments-2026-12-13.md#current-base-integration-reconciliation).

- **2026-12-13 — Correction: rewrite the whole Fin-3 lookup table before polynomial expansion.** Exact-main PaperLib 4.36 run 49096136013 showed that the six private point equalities in the earlier combined-repair entry still leave nine `pairFst`/`pairSnd` applications after matrix expansion, so `ring` cannot close `wedge2_transpose_mul_mul`. Keep the public vector definitions, but use two kernel-proved whole-function equalities and explicitly reduce their finite conditionals in all four polynomial identities. The failed private-entry receipt is retained; strict 4.34 module compilation is only a preflight, and the 37-receipt 4.36 cross-source gate remains required. [Failure and successor](../archive/2026-12-12/paperlib-native-g1/README.md#whole-table-rewrite-repair-after-exact-main-replay). No G1, #44, #46 or P0.2 promotion.

- **2026-12-13 — Native G1 Lean 4.36 whole-table conditional reduction (candidate repair).** Exact-head run 49121112306 rebuilt pinned PaperLib and passed independent native geometry, but its cross-source job retained closed `Fin 3` equality conditionals after whole-function rewriting in `wedge2_transpose_mul_mul`. Preserve the exact failed log; explicitly reduce finite equalities/conditionals before `ring`, regenerate inventory, refresh dependent source pins/plans, and rerun all exact-head gates. Native Lean 4.34 strict compilation remains a preflight, not the required 37-receipt proof. [Evidence](../archive/2026-12-12/paperlib-native-g1/README.md#explicit-closed-conditional-reduction-after-exact-head-run-49121112306). No G1, #44, #46 or P0.2 promotion.

- **2026-12-13 — Lean 4.36 requires numeral normalization after the whole-table rewrite.** Exact-head run 49159017461 rebuilt the pinned PaperLib closure, passed native geometry and compiled fifteen native predecessors, but `simp` with `Fin.reduceEq`/`reduceIte` still retained closed numeral equalities inside the nine `wedge2_transpose_mul_mul` cases. Preserve that failed receipt. Use `norm_num` on the already `fin_cases`-closed indices before `ring`; do not change the public tables or theorem statement. A fresh 37-receipt cross-source replay remains mandatory. [Evidence](../archive/2026-12-12/paperlib-native-g1/README.md#numeral-normalization-after-exact-head-run-49159017461). No G1, #44, #46 or P0.2 promotion.

- **2026-12-12 — Exact positive-factor cancellation (tooling pitfall).** #714's native field audit failed at `mul_le_mul_right hpow`/`.mp` under pinned Mathlib. Construct the cross-multiplied inequality explicitly by ring identities and cancel with `le_of_mul_le_mul_right hcross hpow`; the isolated algebra proof passed exact Lean with standard-only axioms. The full repaired archive receipt remains pending dedicated replay, with old failure preserved. [Correction and scope](best-peres-field-binding-2026-12-12.md#december-12-post-merge-replay-repair-candidate).

- **2026-12-14 — Post-merge G1 verification and full-hash pin pitfall.** #730 was externally merged while exact-head jobs remained queued. Subsequent review found that the higher-moment replay stored an intermediate-helper digest with the correct prefix but an incorrect suffix, so exact source binding refused before Lean compilation. Rebind the G1, intermediate and higher-moment gates to exact current main, retain the malformed digest as a negative control, and require a fresh same-head PaperLib 4.36 37-receipt replay plus every dependent gate. [Evidence and scope](../archive/2026-12-12/paperlib-native-g1/README.md#post-merge-verification-after-730-and-719). No G1, #44, #46 or P0.2 promotion.

- **2026-12-14 — Dimension-generic finite coincidence contract.** Extend the reviewed cubic contraction interface using vendored rational polynomial division and interval signs; keep full signed Parikh vectors for arbitrary alphabet sizes and all literal occurrence ordinals. A sign-changing root bracket does not prove irreducibility; the inverse check certifies units only, and unresolved signs refuse. Full exact replay and independent Lean semantics have separate acceptance surfaces. [Contract and controls](generic-coincidence-2026-12-14.md). No spectral or governed claim promotion.

- **2026-12-14 — Degree-generic serialized geometry reflection (follow-up candidate).** Export the actual modulus, bracket, words, lengths and seed packets; directly parse all FIELD/CASE/ROW data in a standalone exact Lean checker, with mathematical soundness in a separate import of the very same checker. Prior emitted rows with independently reconstructed field data pass all six geometry replays and nine refusals; fresh canonical export and clean exact-head proof receipts are still required. Root existence is not uniqueness, irreducibility or Pisot certification; no global realized-carrier or native G1/C4/Best–Peres promotion. [Scope and controls](generic-coincidence-2026-12-14.md#serialized-field-and-literal-geometry-reflection--follow-up-candidate).
