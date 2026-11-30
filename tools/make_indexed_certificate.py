#!/usr/bin/env python3
"""Generate the indexed KLOSW balanced-pair certificate modules for sigma_k^2.

This is a data generator, not a mathematical oracle: the generated Lean modules
carry no weight until the kernel re-checks them (`decide +kernel`). The method
and its pitfalls are documented in docs/indexed-kernel-certificates-2026-11-30.md.

Pipeline (each stage is a pure function of the previous one):

1. closure   -- the KLOSW balanced-pair closure of the seed (0y, y0) under
                phi = sigma_k^2, coincidences first, then discovery order;
2. witnesses -- child indices, a rank witness (a child of rank one less), a
                generation witness (a parent at the previous depth), the seed's
                factor indices;
3. chunks    -- consecutive pairs, at most `budget` first-component letters each;
4. parts     -- chunks packed into `parts` modules by measured seconds (or by a
                letter-count proxy), arranged in `chains` import chains, so that
                at most `chains` kernel checks run at once;
5. render    -- the data module (numeral-encoded), the part modules, and the
                assembly module.

Usage:
  make_indexed_certificate.py --k 1 --timings tools/data/indexed-certificate-k1-seconds.json
  make_indexed_certificate.py --k 1 --timings ... --check     # committed files are current
  make_indexed_certificate.py --k 1 --measure OUT.json        # time each chunk with Lean
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT / "proof/PscVerif"
OUT_DIR = PROJECT / "PscVerif"
SOURCE_NOTE = "Source decision: `docs/beta-klosw-balanced-pairs-stop-go-2026-11-29.md`."

Word = tuple[int, ...]
Pair = tuple[Word, Word]


# -- 1. closure -----------------------------------------------------------------

def sigma(k: int) -> dict[int, Word]:
    """sigma_k = (1, 0 1^k 2, 0 0 1)."""
    return {0: (1,), 1: (0,) + (1,) * k + (2,), 2: (0, 0, 1)}


def square(s: dict[int, Word]) -> dict[int, Word]:
    return {a: tuple(c for b in s[a] for c in s[b]) for a in s}


def image(t: dict[int, Word], w: Word) -> Word:
    return tuple(c for a in w for c in t[a])


def split(u: Word, v: Word) -> list[Pair]:
    """Factor an aligned pair at every balanced prefix (as `split` in Lean)."""
    out, start, diff = [], 0, [0, 0, 0]
    for j, (a, b) in enumerate(zip(u, v)):
        diff[a] += 1
        diff[b] -= 1
        if diff == [0, 0, 0]:
            out.append((u[start:j + 1], v[start:j + 1]))
            start = j + 1
    return out


def first_return(t: dict[int, Word]) -> Word:
    """y with 0 y 0 a prefix of the fixed word of t starting with 0."""
    u: Word = (0,)
    while 0 not in u[1:]:
        u = image(t, u)
    return u[1:u.index(0, 1)]


def closure(t: dict[int, Word], seed: Pair) -> list[Pair]:
    seen: dict[Pair, None] = {}
    queue = list(dict.fromkeys(split(*seed)))
    seen.update(dict.fromkeys(queue))
    i = 0
    while i < len(queue):
        for c in split(image(t, queue[i][0]), image(t, queue[i][1])):
            if c not in seen:
                seen[c] = None
                queue.append(c)
        i += 1
    return [p for p in queue if p[0] == p[1]] + [p for p in queue if p[0] != p[1]]


# -- 2. witnesses ---------------------------------------------------------------

@dataclass(frozen=True)
class Certificate:
    k: int
    y: Word
    pairs: list[Pair]
    children: list[list[int]]
    rank: list[int]
    rank_witness: list[int]
    seed: list[int]
    depth: list[int]
    parent: list[int]


def certificate(k: int) -> Certificate:
    t = square(sigma(k))
    y = first_return(t)
    pairs = closure(t, ((0,) + y, y + (0,)))
    index = {p: i for i, p in enumerate(pairs)}
    children = [[index[c] for c in split(image(t, a), image(t, b))] for a, b in pairs]
    seed = [index[c] for c in split((0,) + y, y + (0,))]
    n = len(pairs)
    # Ranks: 0 at coincidences; repeated sweeps assign the least-rank listed child.
    rank: list[int | None] = [0 if a == b else None for a, b in pairs]
    witness = [0] * n
    changed = True
    while changed:
        changed = False
        for i in range(n):
            if rank[i] is None:
                ranked = [j for j in children[i] if rank[j] is not None]
                if ranked:
                    best = min(ranked, key=lambda j: rank[j])
                    rank[i], witness[i], changed = rank[best] + 1, best, True
    if None in rank:
        raise SystemExit("some pair reaches no coincidence: no certificate")
    # Depths: breadth-first from the seed's factors.
    depth: list[int | None] = [None] * n
    parent = [0] * n
    frontier = []
    for i in seed:
        if depth[i] is None:
            depth[i] = 0
            frontier.append(i)
    while frontier:
        nxt = []
        for i in frontier:
            for j in children[i]:
                if depth[j] is None:
                    depth[j], parent[j] = depth[i] + 1, i
                    nxt.append(j)
        frontier = nxt
    assert None not in depth
    return Certificate(k, y, pairs, children, rank, witness, seed, depth, parent)


# -- 3./4. chunks and parts -----------------------------------------------------

def chunks(cert: Certificate, budget: int) -> list[list[int]]:
    out: list[list[int]] = [[]]
    size = 0
    for i, (a, _) in enumerate(cert.pairs):
        if out[-1] and size + len(a) > budget:
            out.append([])
            size = 0
        out[-1].append(i)
        size += len(a)
    return out


def parts(costs: list[float], n_parts: int) -> list[list[int]]:
    """Longest-processing-time packing, parts ordered by their first chunk."""
    bins: list[list[int]] = [[] for _ in range(n_parts)]
    load = [0.0] * n_parts
    for j in sorted(range(len(costs)), key=lambda j: -costs[j]):
        b = min(range(n_parts), key=lambda b: load[b])
        bins[b].append(j)
        load[b] += costs[j]
    return sorted((sorted(b) for b in bins if b), key=lambda b: b[0])


# -- 5. render ------------------------------------------------------------------

def encode(w, base: int) -> int:
    """Little-endian base-`base` numeral, each digit one more than the entry."""
    n = 0
    for c in reversed(w):
        n = n * base + c + 1
    return n


def round_up(n: int, step: int) -> int:
    return (n // step + 1) * step


@dataclass(frozen=True)
class Names:
    k: int

    @property
    def stem(self) -> str: return f"BetaFamilyBalancedPairsK{self.k}"
    @property
    def ns(self) -> str: return f"Psc.BetaFamilyBalancedPairs.K{self.k}"
    def module(self, suffix: str = "") -> str: return f"PscVerif.{self.stem}{suffix}"


def lst(v) -> str:
    return "[" + ",".join(map(str, v)) + "]"


def render_data(c: Certificate) -> str:
    nm, k, n = Names(c.k), c.k, len(c.pairs)
    longest = max(len(a) for a, _ in c.pairs)
    word_fuel = round_up(longest, 1000)
    child_fuel = round_up(max(map(len, c.children)), 100)
    base = 1 << (n + 1).bit_length()
    y_str, y_sp = "".join(map(str, c.y)), " ".join(map(str, c.y))
    pairs = ",\n".join(f"  ({encode(a, 4)}, {encode(b, 4)})" for a, b in c.pairs)
    kids = ",\n".join(f"  {encode(ch, base)}" for ch in c.children)
    return f'''import PscVerif.BetaFamilyIndexed

/-!
# Data for the balanced-pair certificate of `σ_{k}²`

The closure of the KLOSW balanced-pair algorithm for `k = {k}` on the seed `(0y, y0)`, `y = {y_str}`:
{n} pairs with components of length up to {longest}, and the child indices of each pair. Words and
index lists are stored as numerals, little-endian, each digit one more than the entry
(`decB`), since long list literals are expensive to elaborate. Checked in
`{nm.module()}`.

The data were produced by an external computation and carry no weight.

{SOURCE_NOTE}
-/

set_option autoImplicit false

namespace {nm.ns}

open Psc.BetaFamilyBalancedPairs

/-- Little-endian base-`b` digits, each one more than the entry, read until `0`, with fuel. -/
def decB (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else (n % b - 1) :: decB b f (n / b)

/-- `y = {y_sp}`, the first return word of `0`. -/
def y{k} : W := [{", ".join(map(str, c.y))}]

/-- The closure, words encoded in base 4. -/
def gN : List (Nat × Nat) := [
{pairs}]

/-- The closure. -/
def cert{k} : List (W × W) := gN.map fun p => (decB 4 {word_fuel} p.1, decB 4 {word_fuel} p.2)

/-- Child indices of each pair, encoded in base {base}. -/
def cN : List Nat := [
{kids}]

/-- Child indices of each pair, in order. -/
def cS : List (List Nat) := cN.map (decB {base} {child_fuel})

/-- Ranks for the coincidence condition. -/
def rS : List Nat := {lst(c.rank)}

/-- A child of rank one less. -/
def wS : List Nat := {lst(c.rank_witness)}

/-- The seed's factors. -/
def sS : List Nat := {lst(c.seed)}

/-- Generation depths. -/
def dS : List Nat := {lst(c.depth)}

/-- A parent at the previous depth. -/
def pS : List Nat := {lst(c.parent)}

/-- One pair's closure check. -/
def closedAt (i : Nat) : Bool :=
  (cS.getD i []).all (· < {n}) && children {k} (at' cert{k} i) == (cS.getD i []).map (at' cert{k})

/-- Base-4 digits decode to letters: `n % 4 - 1 ≤ 2`. -/
theorem decB_four_lt : ∀ (f n a : Nat), a ∈ decB 4 f n → a < 3
  | 0, _, _, h => by simp [decB] at h
  | f + 1, n, a, h => by
    unfold decB at h
    split at h
    · simp at h
    · rcases List.mem_cons.1 h with rfl | h
      · omega
      · exact decB_four_lt f _ a h

/-- Every word of the closure is over `{{0, 1, 2}}`, by construction rather than evaluation. -/
theorem letters_cert{k} : lettersB cert{k} = true := by
  rw [lettersB, List.all_eq_true]
  intro p hp
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨decB_four_lt _ _, decB_four_lt _ _⟩

end {nm.ns}
'''


def chunk_theorem(j: int, ch: list[int]) -> str:
    return f"theorem closed_{j} : (List.range' {ch[0]} {len(ch)}).all closedAt = true := by\n  decide +kernel\n"


def render_part(c: Certificate, b: int, js: list[int], chs: list[list[int]], chains: int) -> str:
    nm, k = Names(c.k), c.k
    longest = max(len(a) for a, _ in c.pairs)
    imp = nm.module("Data") if b < chains else nm.module(f"Closed{b - chains}")
    body = "\n".join(chunk_theorem(j, chs[j]) for j in js)
    return f'''import {imp}

/-!
# Closedness of the `σ_{k}²` certificate, part {b}

Chunks {", ".join(map(str, js))} of the closedness check of
`{nm.module()}`, by kernel evaluation (`decide +kernel`). Comparing
children of length up to {longest} needs a raised `maxRecDepth`. The parts are separate modules
{chain_words(chains)}.

{SOURCE_NOTE}
-/

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace {nm.ns}

{body}
end {nm.ns}
'''


def num_word(n: int) -> str:
    return {1: "one", 2: "two", 3: "three", 4: "four"}.get(n, str(n))


def chain_words(chains: int) -> str:
    if chains == 1:
        return "in a single import chain, so that they build one at a time, each in its own process"
    split = "even and odd parts" if chains == 2 else f"parts congruent mod {chains}"
    return (f"in {num_word(chains)} import chains ({split}), so that {num_word(chains)} build in "
            "parallel, each in its own process")


def render_assembly(c: Certificate, n_parts: int, chs: list[list[int]]) -> str:
    nm, k, n = Names(c.k), c.k, len(c.pairs)
    imps = "\n".join(f"import {nm.module(f'Closed{b}')}" for b in range(n_parts))
    ranges = " ++\n    ".join(f"List.range' {ch[0]} {len(ch)}" for ch in chs)
    thms = ",\n      ".join(
        ", ".join(f"closed_{j}" for j in range(a, min(a + 8, len(chs))))
        for a in range(0, len(chs), 8))
    seed_l = "".join(map(str, (0,) + c.y))
    seed_r = "".join(map(str, c.y + (0,)))
    return f'''{imps}

/-!
# The balanced-pair certificate for `σ_{k}²`

For `k = {k}` the KLOSW balanced-pair algorithm on the seed `(0y, y0)`, `y = {"".join(map(str, c.y))}`, closes after
{n} pairs (`{nm.module("Data")}`). The membership checkers of
`PscVerif.BetaFamilyBalancedPairsData` do not scale to this size, so the certificate is checked
with the indexed checkers of `PscVerif.BetaFamilyIndexed`: closedness in {len(chs)} chunks of pairs,
spread over the modules `{nm.module("Closed0")}` to `…Closed{n_parts - 1}`, the other
conditions here, all by kernel evaluation (`decide +kernel`).

Lemma 8 of Kebis–Luca–Ouaknine–Scoones–Worrell and Theorem 9 remain external.

{SOURCE_NOTE}
-/

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace {nm.ns}

open Psc.BetaFamilyBalancedPairs

theorem range_chunks : List.range {n} =
    {ranges} := by decide

theorem length_cert{k} : cert{k}.length = {n} := by decide +kernel

theorem closedIdx_cert{k} : closedIdxB {k} cert{k} cS = true := by
  have h : (List.range {n}).all closedAt = true := by
    rw [range_chunks]
    simp only [List.all_append, {thms},
      Bool.and_self]
  rw [closedIdxB, length_cert{k}]
  exact h

theorem rank_cert{k} : rankIdxB cert{k} cS rS wS = true := by decide +kernel

theorem seed_cert{k} : seedIdxB ([0] ++ y{k}, y{k} ++ [0]) cert{k} sS = true := by decide +kernel

theorem depth_cert{k} : depthIdxB cert{k} cS sS dS pS = true := by decide +kernel

/-- The KLOSW balanced-pair certificate for `σ_{k}²` on the seed `({seed_l}, {seed_r})`. -/
theorem certificate{k} : Certificate {k} ([0] ++ y{k}, y{k} ++ [0]) cert{k} :=
  certificate_of_idx (by decide) (by decide) closedIdx_cert{k} letters_cert{k} rank_cert{k} seed_cert{k}
    depth_cert{k}

end {nm.ns}
'''


def render(c: Certificate, budget: int, n_parts: int, chains: int,
           seconds: list[float] | None) -> dict[str, str]:
    chs = chunks(c, budget)
    costs = seconds if seconds is not None else [sum(len(c.pairs[i][0]) for i in ch) for ch in chs]
    if len(costs) != len(chs):
        raise SystemExit(f"timings list {len(costs)} chunks, the certificate has {len(chs)}")
    ps = parts(costs, n_parts)
    nm = Names(c.k)
    files = {f"{nm.stem}Data.lean": render_data(c)}
    files |= {f"{nm.stem}Closed{b}.lean": render_part(c, b, js, chs, chains) for b, js in enumerate(ps)}
    files[f"{nm.stem}.lean"] = render_assembly(c, len(ps), chs)
    return files


# -- measurement ----------------------------------------------------------------

def measure(c: Certificate, budget: int, jobs: int) -> list[float]:
    """Kernel-check each chunk in its own `lake env lean` process; the data module must be built."""
    nm = Names(c.k)
    chs = chunks(c, budget)
    with tempfile.TemporaryDirectory() as tmp:
        probes = []
        for j, ch in enumerate(chs):
            p = Path(tmp) / f"probe{j}.lean"
            p.write_text(f"import {nm.module('Data')}\nset_option maxRecDepth 1000000\n"
                         f"namespace {nm.ns}\n{chunk_theorem(j, ch)}end {nm.ns}\n")
            probes.append(p)

        def run(p: Path) -> float:
            start = time.monotonic()
            r = subprocess.run(["lake", "env", "lean", str(p)], cwd=PROJECT,
                               capture_output=True, text=True)
            if r.returncode:
                raise SystemExit(f"{p.name} failed:\n{r.stdout}{r.stderr}")
            return round(time.monotonic() - start, 2)

        with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
            return list(pool.map(run, probes))


# -- command line ---------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--k", type=int, default=1)
    ap.add_argument("--budget", type=int, default=6000, help="first-component letters per chunk")
    ap.add_argument("--parts", type=int, default=8)
    ap.add_argument("--chains", type=int, default=1, help="parallel import chains")
    ap.add_argument("--timings", type=Path, help="measured seconds per chunk (JSON)")
    ap.add_argument("--out-dir", type=Path, default=OUT_DIR)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="fail if the files are not current")
    mode.add_argument("--measure", type=Path, metavar="OUT", help="time each chunk, write JSON")
    ap.add_argument("--jobs", type=int, default=2, help="parallel probes for --measure")
    args = ap.parse_args(argv)

    cert = certificate(args.k)
    summary = (f"k={args.k}: {len(cert.pairs)} pairs, longest {max(len(a) for a, _ in cert.pairs)}, "
               f"{len(chunks(cert, args.budget))} chunks, max rank {max(cert.rank)}, "
               f"max depth {max(cert.depth)}")
    if args.measure:
        seconds = measure(cert, args.budget, args.jobs)
        args.measure.write_text(json.dumps({"k": args.k, "budget": args.budget, "seconds": seconds},
                                           indent=1) + "\n")
        print(f"{summary}; measured {sum(seconds):.0f} s in total")
        return 0
    seconds = None
    if args.timings:
        recorded = json.loads(args.timings.read_text())
        if (recorded["k"], recorded["budget"]) != (args.k, args.budget):
            raise SystemExit("timings were measured for another k or budget")
        seconds = recorded["seconds"]
    files = render(cert, args.budget, args.parts, args.chains, seconds)
    if args.check:
        stale = [n for n, text in files.items()
                 if not (args.out_dir / n).exists() or (args.out_dir / n).read_text() != text]
        if stale:
            print("stale or missing: " + ", ".join(stale), file=sys.stderr)
            return 1
        print(f"OK: {len(files)} modules are current ({summary})")
        return 0
    for name, text in files.items():
        (args.out_dir / name).write_text(text)
    print(f"wrote {len(files)} modules ({summary})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
