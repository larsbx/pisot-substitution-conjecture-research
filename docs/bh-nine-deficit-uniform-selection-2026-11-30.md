# Uniform interval selection for the nine-deficit net-two and net-three cells

November 30, 2026. Repository baseline `95d99e24` (main after #664 and #665), merged
forward to `efb2419e`.

## Result

Lean module: [`BHNineDeficitSelection.lean`](../proof/PscVerif/PscVerif/BHNineDeficitSelection.lean).

Every chart cell at \(Q_1(2,s)\) whose least end omission has net at most three
has a uniform exit. The theorem quantifies over every rank list and every
placement of the two A marks, with a single statement for these cells.

- If some width-\(j\) omission has net at most one, the exit is direct.
- Otherwise, an end omission of net \(e\in\{2,3\}\) is followed by a return gap
  of \(s+e-2\) ranks with net at most \(2-e\). The gap has net at most \(0\)
  after a net-two entry and negative net after a net-three entry.

Both alternatives lower the rank. The exit is a literal path of one or two cuts
at actual C marks of the long image, and every packet on it is strict for the
companion lengths.

The bound three is sharp for these moves. A `decide`-checked standing list with
least end net four has no exit of either kind.

The proof is one residue-rotation lemma, used with two parameter sets:

| Cell | Gap length \(G\) | Low threshold \(c\) | Gain per \(G\)-window \(d\) |
| --- | --- | --- | --- |
| net two | \(s\) | \(0\) | \(1\) |
| net three | \(s+1\) | \(-1\) | \(0\) |

It does not split on the centre length, and it uses no surplus budget and no
mark tie-break. The written case analyses of
[the net-three note](bh-permanent-two-net-three-2026-11-29.md) are still
correct. That includes its net-two fallback and its short- and long-centre
net-three cells. For these two cells they are no longer needed.

| Endpoint | Content |
| --- | --- |
| `no_two_window_walk` | the rotation lemma on an integer walk, with threshold \(c\) and gain \(d\ge0\) |
| `exists_admissible_exit` | interval selection over arbitrary rank lists, least end net \(\le3\) |
| `Exit.bounds` | excess in \([0,2]\), counter in \([0,s]\), rank below \(10s+9\) |
| `Exit.literal_path` | one or two literal C-mark cuts from \(Q_1(2,s)\) to the exit chart |
| `exists_lengths` | companion lengths for every rank list, via the shared `exists_companion_lengths_of_incidence` |
| `exists_strict_rank_lowering_exit` | the composite: admissible exit, rank decrease, strict `OverlapReach` |
| `calibration_*` | a net-three cell with no direct exit, checked by `decide` |
| `sharpness_*` | a least-net-four cell with no exit of either kind, checked by `decide` |

## Source decision

The route, its chart conventions and its prior art are those of the
[net-three note's source decision](bh-permanent-two-net-three-2026-11-29.md#source-decision).
That note covers Minervino–Thuswaldner, Akiyama–Lee and Barge–Štimac–Williams,
and it decided to proceed with the cut-to-occurrence interpretation. The only
new ingredient is combinatorial: windows of two lengths, \(K\) non-increasing
and \(G\) gaining \(d\), force a residue orbit of \(K\) modulo \(G\). This is
the two-period reasoning behind Fine and Wilf, *Uniqueness theorems for
periodic functions*, Proc. AMS 16 (1965). It is used here as an inequality
version on a bounded interval, with no periodicity claimed. Decision: proceed.
Novelty is restricted to this specialization and its literal composition.

## Work shown

### Assumptions and hypotheses

A rank is `C A^a B^b`. A list \(R=(a_i,b_i)_{i=1}^{L}\) gives
\[
W=B\,(C A^{a_1}B^{b_1})\cdots(C A^{a_L}B^{b_L})\,C,\qquad
\sigma=(A\mapsto B,\ B\mapsto C,\ C\mapsto W).
\]
The weight of rank \(i\) is \(w_i=b_i-1\ge-1\). Write \(S(k)=\sum_{i\le k}w_i\)
and \(A(k)=\sum_{i\le k}a_i\). The C mark \(k\in[0,L]\) has prefix vector
\((A(k),\,1+k+S(k),\,k)\). Mark \(0\) is the initial C.

`Standing R s` assumes:

- \(s\ge12\) and \(L\ge s\);
- \(A(L)=2\) and \(S(L)=2\), so \(W\) has counts \((2,r+2,r)\) with \(r=L+1\);
- at most nine B-free ranks.

The hypothesis \(L\ge s\) replaces the earlier \(L\ge s-1\). It excludes only
\(L=s-1\), where every omission has net two and no gap exists. The companion
geometry \(L=2(s-2)+C\) with \(C>0\) gives \(L\ge 2s-3\).

The cell hypothesis is \(\min(\mathrm{om}(0),\mathrm{om}(j))\le3\), where
\(j=s-1\). The two arguments are the suffix and prefix end omissions. The
omission with prefix \(p\le j\) is
\[
\mathrm{om}(p)=S(p)+S(L)-S(K+p),\qquad K=L-j .
\]
The A marks may sit anywhere, including both in one rank. Nothing about the
centre length is assumed.

The chart conventions and the rank \(10t+5f+4-a\) are those of the net-three
note. `qRank` is shared with `BHCompanionNetThree`, now public.

### Derivation / reduction

**Rotation lemma.** Let \(G\ge2\), \(K\ge1\), \(K+G-2\le L\) and \(d\ge0\).
Assume:

- \(S(0)+d>c\), \(S(G-1)>c\) and \(S(K)\le c\);
- \(S(K+x)\le S(x)\) for \(x\le G-2\);
- \(S(x)+d\le S(x+G)\) whenever \(x+G\le L\).

Then there is a contradiction.

*Proof.* Call \(y\) low when \(S(y)\le c\). A low \(y\le L\) has a low
\(y\bmod G\), and if \(y\ge G\) then even \(S(y\bmod G)\le c-d\), because at
least one \(G\)-window is crossed. A low residue \(r\le G-2\) gives a low
\(K+r\le L\), hence a low \((r+K)\bmod G\). By induction every
\((i+1)K\bmod G\) is low. None of these residues is \(G-1\), because
\(S(G-1)>c\).

At \(i=G-1\) the residue is \(GK\bmod G=0\). It is reached from
\(y=K+r\equiv0\), and \(y\ge K\ge1\) forces \(y\ge G\). So
\(S(0)\le c-d\), which contradicts the first assumption. ∎

**Selection.** Suppose no exit is admissible. Then \(\mathrm{om}(p)\ge2\) for
all \(p\le j\), which says \(S(K+p)\le S(p)\). In particular
\(S(K)=2-\mathrm{om}(0)\le0\) and \(S(j)=\mathrm{om}(j)\ge2\). The least end
net is therefore two or three.

- **Net two.** Some end omission has net \(2\). Every \(s\)-gap has net
  \(\ge1\). Apply the lemma with \(G=s\), \(c=0\), \(d=1\):
  - \(S(0)+1=1>0\);
  - \(S(s-1)=S(j)\ge2>0\);
  - \(S(K)\le0\).
- **Net three.** Both ends have net \(\ge3\), so \(S(K)\le-1\). Every
  \((s+1)\)-gap is nonnegative. Apply the lemma with \(G=s+1\), \(c=-1\),
  \(d=0\):
  - \(S(0)=0>-1\);
  - \(S(s)\ge S(j)-1\ge2\);
  - \(S(K)\le-1\).

In both cases \(K=L-j\ge1\) because \(L\ge s\).

The two exits are:

- `direct p`: \(p\le j\) and \(\mathrm{om}(p)\le1\);
- `viaReturn e p v`: \(e\in\{2,3\}\), \(\mathrm{om}(p)=e\),
  \(v+s+e-2\le L\) and \(S(v+s+e-2)-S(v)\le2-e\).

**Rank.** A window with \(d\) B-free ranks has net at least \(-d\). This is
because \(k\mapsto S(k)+\#\{\text{B-free ranks}\le k\}\) is monotone. Hence
\(\mathrm{om}(p)\ge-9\), gap nets are at least \(-9\), and A counts lie in
\([0,2]\).

- `direct`: the result is \(T_1(2+a',\,s-1+e)\) with \(e\le1\).
- `viaReturn`: the result is \(Q_1(2+p',\,s+e-3-a'+w)\) with \(e+w\le2\). Its
  counter lies in \([s-12,\,s-1]\subseteq[0,s-1]\).

Both ranks are below \(10s+9\).

**Literal cuts.** Cutting \((C,C,u)\) at top mark \(i\) and bottom mark \(k\)
gives \((C,C,\,Mu+P(k)-P(i))\), where \(M(x,y,z)=(2z,\,x+(r+2)z,\,y+rz)\).

- **Entry**, with \(i=K+p\), \(k=p\): sends \(Q_1(2,s)\) to
  \(T_1(2+a',\,s-1+e)\).
- **Return**, with gap length \(\ell=s+e-2\), \(i=v+\ell\), \(k=v\): sends
  \(T_1(2+a',\,\ell+1)\) to \(Q_1(2+p',\,\ell-1-a'+w)\).

`gap_cut` proves the return for every \(\ell\).

**Strictness.** The cubic \(X^3-rX^2-(r+2)X-2\) has a root
\(\beta\in(r+1,r+2)\). Put \(\gamma=\beta^2-(r+1)\beta-1\); then
\(\gamma(\beta+1)=1\), so \(0<\gamma<1\). For \(2\le x\le4\) and
\(0\le t\le r\), both \(T_1(x,t)\) and \(Q_1(x,t)\) satisfy \(|\ell|<\beta^2\)
for the length functional \(\ell\). `overlap_reach_of_literal_path` propagates
strictness back to the root.

### Evidence and replay

```sh
cd proof/PscVerif
lake build PscVerif.BHNineDeficitSelection      # warning-free
lake build PscVerif && lake env lean ProofBankAudit.lean   # full axiom audit
cd ../.. && python3 tools/make_proof_bank.py --check
```

The module compiles with no warnings. An axiom audit of every declaration in
the module reports only `propext`, `Classical.choice` and `Quot.sound`. The
full-library audit passed at the net-three revision with 22,532 declarations;
CI reruns it from clean sources. The proof bank is regenerated.

The cubic-root construction is shared through
`exists_companion_lengths_of_incidence`. That lemma covers any incidence that
acts as the companion matrix of trace \(r\).

Exploratory searches preceded the formalization; they are evidence of nothing
beyond guiding the statement.

- **Annealing.** Simulated annealing over standing sequences with
  \(s\in\{12,\dots,16\}\) and centre lengths from \(1\) to \(3s\) used the four
  route types of #664: width-\(j\) and width-\(u\) direct, net-two return and
  net-three return. It found no exit-free sequence with least end net two or
  three. Its targeted runs with least end net four produced the sharpness
  family below.
- **Interval bound propagation.** For \(3\le j<30\) and \(1\le C<50\), with
  either end equal to two, propagation refuted "all \(s\)-gaps have net
  \(\ge1\)". The traces suggested the threshold-and-gain form of the lemma.

### Negative controls

- **Sharpness at least end net four.** `sharpness` has \(s=12\), \(L=30\),
  centre length ten, nine B-free ranks, eleven surplus units, and A's in ranks
  15 and 29.
  - `sharpness_no_exit` proves that every width-11 omission has net
    \(\ge4\), so no exit of either kind exists.
  - An independent Python check of the same list also finds no width-\(u\)
    omission of net \(\le1\), or of net two containing an A. So all four route
    types of #664 fail.
  - Cells with least end net \(\ge4\) need further moves, and the theorem's
    hypothesis \(\le3\) is the exact boundary for these exits.
- **No direct exit in the net-three cell.** `calibration_no_direct`
  (\(s=12\), \(L=28\), both A's in rank 25) shows that every exit there must use
  a return.
- **Zero gaps do not lower rank after net three.**
  `unmarked_zero_gap_preserves_rank` explains the asymmetric gap condition
  \(w\le2-e\). After net two a zero gap lowers the counter by one plus the
  omitted marks, because the entry counter is \(s+1\) rather than \(s+2\).

### Non-claims / remaining gaps

- Cells whose least end omission has net \(\ge4\) are not covered, and
  `sharpness` shows that the present moves cannot cover them. The finite traces
  of the other nine-deficit cells are not formalized either.
- The result is one rank-lowering step from \(Q_1(2,s)\). Iterating to a
  terminal chart, other starting charts, and end-to-end permanent-two BH remain
  open.
- Universal BH (#139), residual A1′ (#138), one-seed productivity (#84) and
  general C4 (#461) keep their recorded scopes. No claim status changes.
