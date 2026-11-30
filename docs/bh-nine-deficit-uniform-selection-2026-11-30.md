# Uniform interval selection for the nine-deficit net-three cell

November 30, 2026. Repository baseline `95d99e24` (main after #664 and #665).

## Result

Lean module: [`BHNineDeficitSelection.lean`](../proof/PscVerif/PscVerif/BHNineDeficitSelection.lean).

The net-three cell at \(Q_1(2,s)\) has a uniform exit. The theorem quantifies
over every rank list and every placement of the two A marks. Either some
width-\(j\) omission has net at most one, or a net-three end omission is
followed by a return gap of \(s+1\) ranks with **negative** net. Both
alternatives lower the rank. The exit is a literal path of one or two cuts at
actual C marks of the long image. Every packet on it is strict for the
companion lengths.

The proof is a residue-rotation lemma modulo \(s+1\). It does not split on
the centre length, and the condition \(C>0\) is not used. It uses no surplus
budget and no mark tie-break. The written short- and long-centre case analysis
of [the net-three note](bh-permanent-two-net-three-2026-11-29.md) is still
correct. For this cell it is no longer needed.

| Endpoint | Content |
| --- | --- |
| `no_two_window_walk` | the rotation lemma on an integer walk |
| `exists_admissible_exit` | interval selection over arbitrary rank lists |
| `Exit.bounds` | excess in \([0,2]\), counter in \([0,s]\), rank below \(10s+9\) |
| `Exit.literal_path` | one or two literal C-mark cuts from \(Q_1(2,s)\) to the exit chart |
| `exists_lengths` | companion lengths for every rank list, via the shared `exists_companion_lengths_of_incidence` |
| `exists_strict_rank_lowering_exit` | the composite: admissible exit, rank decrease, strict `OverlapReach` |
| `calibration_*` | a cell instance with no direct exit, checked by `decide` |

## Source decision

The route, its chart conventions and its prior art are those of the
[net-three note's source decision](bh-permanent-two-net-three-2026-11-29.md#source-decision).
That note covers Minervino–Thuswaldner, Akiyama–Lee and Barge–Štimac–Williams,
and it decided to proceed with the cut-to-occurrence interpretation. The only
new ingredient is combinatorial. Windows of two lengths, \(K\) nonpositive and
\(G\) nonnegative, force a residue orbit of \(K\) modulo \(G\). This is the
two-period reasoning behind Fine and Wilf, *Uniqueness theorems for periodic
functions*, Proc. AMS 16 (1965). It is used here as an inequality version
on a bounded interval, with no periodicity claimed. Decision: proceed. Novelty
is restricted to this specialization and its literal composition.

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

`Standing R s` assumes the following.

- \(s\ge12\) and \(L\ge s-1\).
- \(A(L)=2\) and \(S(L)=2\), so \(W\) has counts \((2,r+2,r)\) with \(r=L+1\).
- At most nine ranks have \(b_i=0\).

The cell hypothesis is
\(\min(\mathrm{om}(0),\mathrm{om}(j))=3\), where \(j=s-1\). The two arguments
are the suffix and prefix end omissions. The omission with prefix \(p\le j\) is
\[
\mathrm{om}(p)=S(p)+S(L)-S(K+p),\qquad K=L-j .
\]
The A marks may sit anywhere, including both in one rank. Nothing about the
centre length \(C=L-2(s-2)\) is assumed.

The chart conventions and rank \(10t+5f+4-a\) are those of the net-three note.
`qRank` is shared with `BHCompanionNetThree`, now public.

### Derivation / reduction

**Rotation lemma.** Let \(S:\mathbb N\to\mathbb Z\), \(G\ge2\),
\(L=K+G-2\). Assume \(S(0)\ge0\), \(S(G-1)\ge0\) and \(S(K)<0\). Assume
\(S(K+x)\le S(x)\) for \(x\le G-2\) and \(S(x)\le S(x+G)\) whenever
\(x+G\le L\). Then there is a contradiction.

*Proof.* Call \(y\) negative when \(S(y)<0\). The \(G\)-windows carry
negativity down, so a negative \(y\le L\) has a negative \(y\bmod G\). A
negative residue \(r\le G-2\) gives a negative \(K+r\le L\), hence a negative
\((r+K)\bmod G\). Start from \(K\bmod G\). Induction on \(i\) shows that
\((i+1)K\bmod G\) is negative. At each step the current residue is not
\(G-1\), because \(S(G-1)\ge0\). At \(i=G-1\) the residue is \(GK\bmod G=0\),
contradicting \(S(0)\ge0\). ∎

**Selection.** Suppose no exit is admissible. Then
\(\mathrm{om}(p)\ge2\) for all \(p\le j\), which is
\(S(K+p)\le S(p)\). For a net-three entry \(p_0\), every
\((s+1)\)-window is also nonnegative. Apply the lemma with \(G=s+1\), so
\(G-2=j\) and \(K+G-2=L\).

- \(S(0)=0\).
- \(S(K)=S(L)-\mathrm{om}(0)\le-1\).
- \(S(G-1)=S(j+1)\ge S(j)-1=\mathrm{om}(j)-1\ge2\).

The contradiction gives an admissible exit:

- `direct p`: \(p\le j\) and \(\mathrm{om}(p)\le1\);
- `viaNetThree p v`: \(\mathrm{om}(p)=3\), \(v+s+1\le L\) and
  \(S(v+s+1)-S(v)<0\).

Only the suffix end condition \(\mathrm{om}(0)\ge3\) and the prefix condition
\(\mathrm{om}(j)\ge1\) enter the lemma. The latter follows from
\(\mathrm{om}(j)\ge2\). The cell supplies the net-three entry itself.

**Rank.** A window of \(k\) ranks with \(d\) B-free ranks has net at least
\(-d\). This follows because \(k\mapsto S(k)+\#\{\text{B-free ranks}\le k\}\)
is monotone. Hence \(\mathrm{om}(p)\ge-9\), the gap net is at least \(-9\),
and the omitted and gap A counts lie in \([0,2]\).

- `direct`: the result is \(T_1(2+a',\,s-1+e)\) with \(e\le1\), and
  \(10(s-1+e)+4-a'<10s+9\).
- `viaNetThree`: the result is \(Q_1(2+p',\,s-a'+w)\) with \(w\le-1\), and
  \(10(s-a'+w)+9-p'<10s+9\).

Both counters lie in \([1,s]\).

**Literal cuts.** Cutting \((C,C,u)\) at top mark \(i\) and bottom mark \(k\)
gives \((C,C,\,Mu+P(k)-P(i))\), where
\(M(x,y,z)=(2z,\,x+(r+2)z,\,y+rz)\).

- The entry uses \(i=K+p\) and \(k=p\). It sends
  \((-2,-(r+1+s),2)\) to \((2+a',\,r+1+(s-1+e),\,-1)\).
- The return uses \(i=v+s+1\) and \(k=v\). It sends
  \((2+a',\,r+1+(s+2),\,-1)\) to \((-(2+p'),\,-(r+1+s-a'+w),\,2)\).

Lean checks the identities through `longImage_split`, which writes \(W\) as
the mark prefix followed by C, and `incidence_vec`.

**Strictness.** The cubic \(X^3-rX^2-(r+2)X-2\) has a root
\(\beta\in(r+1,r+2)\). For \(\gamma=\beta^2-(r+1)\beta-1\) one has
\(\gamma(\beta+1)=1\), so \(0<\gamma<1\). Write \(\ell(x,y,z)=x+\beta y+\beta^2 z\).
For \(2\le x\le4\) and \(0\le t\le r\), both \(T_1(x,t)\) and \(Q_1(x,t)\)
satisfy \(|\ell|<\beta^2\). This is the C–C interior condition. Here
\(\beta>r+1\ge s\ge12\) covers the slack. The target is therefore strict.
`overlap_reach_of_literal_path` propagates strictness back along the path,
including the intermediate \(T_1(2+a',s+2)\) and the root \(Q_1(2,s)\).

### Evidence and replay

```sh
cd proof/PscVerif
lake build PscVerif.BHNineDeficitSelection      # warning-free
lake build PscVerif && lake env lean ProofBankAudit.lean   # full axiom audit
cd ../.. && python3 tools/make_proof_bank.py --check
```

The module compiles with no warnings. The full audit of every compiled
`PscVerif` declaration reports only `propext`, `Classical.choice` and
`Quot.sound`. That includes all declarations of this module and the
refactored `BHCompanionPeriodicExit`. The proof bank is regenerated.

The refactor moved the cubic-root construction into
`exists_companion_lengths_of_incidence`. It takes any incidence acting as the
companion matrix of trace \(r\). `exists_companion_lengths` for the periodic
family now uses it, and so does `exists_lengths` here.

Before formalizing, the statement was stress-tested by simulated annealing.
The search targeted sequences that satisfy the cell and the no-direct
hypotheses and have as few negative \((s+1)\)-windows as possible, for
\(s\in\{12,\dots,16\}\) and centre lengths from \(1\) to \(3s+1\). None
reached zero; the minimum was three. Interval bound propagation of the four
hypotheses refuted every \((n,C)\) with \(2\le n<30\), \(1\le C<60\). Those
refutation traces were Euclid-type chains, which led to the rotation lemma.
These searches are exploratory and are not evidence for the theorem; the
Lean proof is.

### Negative controls

- **No direct exit in the cell.** `calibration` has \(s=12\), \(L=28\),
  centre length eight, nine B-free ranks, eleven surplus units and both As in
  rank 25. `calibration_no_direct` proves that no width-11 omission has net at
  most one, using `interval_cases` and `decide`. Every exit therefore uses the
  net-three return. `calibration_return` exhibits the prefix entry and the gap
  after rank three, of net \(-2\).
- **Zero gaps do not lower rank.** `unmarked_zero_gap_preserves_rank` from the
  net-three note shows that a zero unmarked gap keeps the rank. The selection
  therefore insists on a strictly negative window, which the rotation lemma
  supplies.

### Non-claims / remaining gaps

- The theorem covers the net-three cell: least end omission exactly three. The
  net-two cell, where both end omissions are two and the written fallback uses
  any width-\(j\) omission of net two, is not formalized here. Neither are the
  other nine-deficit chart cells or their finite traces.
- The result is one rank-lowering step from \(Q_1(2,s)\). Iterating to a
  terminal chart, and the end-to-end BH composition for general permanent-two
  companions, remain open.
- Universal BH (#139), residual A1′ (#138), one-seed productivity (#84) and
  general C4 (#461) keep their recorded scopes. No claim status changes.
