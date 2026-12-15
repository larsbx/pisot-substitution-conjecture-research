#!/usr/bin/env python3
"""Fresh source-bound replay of the exact Best–Peres native metric adapter.

Only the pinned toolchain and manifest-pinned external package object cache may
be reused. Every reached PSC and selected quantitative archive module is read from its
exact Git blob and rebuilt in a fresh isolated directory. Candidate modules
are snapshotted from --candidate, compiled from those bytes, and hashed.
Each candidate Audit*.lean or *Audit.lean is run; no missing, duplicate or
non-standard axiom receipts are accepted. No network, git writes, or Lake
cache fetches are performed.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

BASE = "3a0a40efb656a272d0a9926236237b0a3d7dce66"
BASE_TREE = "e731e185a4fcda7d7b4caeef57a103fb96d9eced"
LEAN_VERSION = "4.34.0-rc2"
LEAN_COMMIT = "6a10ac8c22beadecabdbb0919c2b50214762f91d"
PROJECT = "proof/PscVerif/"
ARCHIVES = (
    "archive/2026-12-12/c4-quantitative-realization/",
    "archive/2026-12-11/best-peres-native-transfer/",
    "archive/2026-12-11/best-peres-reverse-quantitative/",
    "archive/2026-12-02/h4-foundation/",
    "archive/2026-12-05/collar-path/",
    "archive/2026-12-05/h4-topology/",
    "archive/2026-12-05/h4-edge-sums/",
)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(args, *, cwd=None, env=None):
    return subprocess.check_output([str(a) for a in args], cwd=cwd, env=env)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def audit_name(path: Path):
    return path.name.startswith("Audit") or path.stem.endswith("Audit")


def lean_code(src):
    """Strip nested block comments/line comments and strings, retaining lines."""
    result = []
    i = depth = 0
    in_string = False
    while i < len(src):
        c = src[i]
        pair = src[i:i+2]
        if depth:
            if pair == "/-":
                depth += 1
                result.extend("  ")
                i += 2
                continue
            if pair == "-/":
                depth -= 1
                result.extend("  ")
                i += 2
                continue
            result.append("\n" if c == "\n" else " ")
        elif in_string:
            if c == "\\" and i + 1 < len(src):
                result.extend("  ")
                i += 2
                continue
            if c == '"':
                in_string = False
            result.append("\n" if c == "\n" else " ")
        elif pair == "/-":
            depth = 1
            result.extend("  ")
            i += 2
            continue
        elif pair == "--":
            end = src.find("\n", i)
            if end < 0:
                end = len(src)
            result.extend(" " * (end - i))
            i = end
            continue
        elif c == '"':
            in_string = True
            result.append(" ")
        else:
            result.append(c)
        i += 1
    if depth or in_string:
        raise ValueError("unterminated Lean comment/string")
    return "".join(result)


def imports(data):
    code = lean_code(data.decode("utf-8"))
    found = []
    for m in re.finditer(r"^\s*(?:(?:public|private|meta)\s+)*import[ \t]+([^\n]+)", code, re.M):
        found.extend(m[1].split())
    return found


def audit_receipts(data, log):
    code = lean_code(data.decode("utf-8"))
    expected = re.findall(r"^\s*#print[ \t]+axioms[ \t]+(\S+)\s*$", code, re.M)
    if not expected or len(set(expected)) != len(expected):
        raise ValueError("empty or duplicate #print axioms specification")
    if re.search(r"sorryAx|uses [\x27\x22]sorry[\x27\x22]|(?:^|\n).*error:", log):
        raise ValueError("unproved or failed audit declaration")
    rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log, re.S)
    rows += [(n, "") for n in re.findall(r"'([^']+)' does not depend on any axioms", log)]
    if len(rows) != len(expected) or len({n for n, _ in rows}) != len(rows):
        raise ValueError(f"expected {len(expected)} unique receipts; received {len(rows)}")
    remaining = dict(rows)
    result = []
    for name in expected:
        # Lean reports a fully-qualified name even when an audit uses 'open'.
        matches = [n for n in remaining if n == name or n.endswith("." + name)]
        if len(matches) != 1:
            raise ValueError(f"missing or ambiguous endpoint receipt: {name}")
        resolved = matches[0]
        ax = {a.strip() for a in remaining.pop(resolved).split(",") if a.strip()}
        if not ax <= STANDARD_AXIOMS:
            raise ValueError(f"non-standard axioms for {resolved}: {sorted(ax)}")
        result.append({"name": resolved, "axioms": sorted(ax)})
    if remaining:
        raise ValueError("unexpected endpoint receipts")
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", type=Path, required=True, help="Git object store containing the pinned PSC base")
    ap.add_argument("--candidate", type=Path, required=True, help="archive source root; PscVerif/*.lean plus flat H4 module/audit files")
    ap.add_argument("--lean", type=Path, required=True, help="pinned Lean executable")
    ap.add_argument("--packages", type=Path, required=True, help="manifest-pinned .lake/packages cache (external only)")
    ap.add_argument("--out", type=Path, required=True, help="fresh, nonexisting output directory")
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--plan-only", action="store_true", help="materialize pinned sources and validate DAG, but do not compile")
    args = ap.parse_args()
    repo, candidate, lean, packages, out = (p.resolve(strict=True) if name != "out" else p.resolve()
        for name, p in (("repo", args.repo), ("candidate", args.candidate), ("lean", args.lean), ("packages", args.packages), ("out", args.out)))
    if args.jobs < 1:
        raise ValueError("--jobs must be positive")
    if not candidate.is_dir() or not packages.is_dir():
        raise ValueError("candidate and packages must be directories")
    if out.is_relative_to(candidate) or out.is_relative_to(packages) or out.is_relative_to(repo):
        raise ValueError("output must be outside the source repository, candidate, and external cache")
    out.mkdir(parents=True, exist_ok=False)

    def git(*a):
        return run(["git", "-C", repo, *a])
    def blob(path):
        return git("show", f"{BASE}:{path}")
    if git("rev-parse", "--verify", BASE + "^{commit}").decode().strip() != BASE:
        raise ValueError("missing pinned base")
    tree = git("rev-parse", BASE + "^{tree}").decode().strip()
    if tree != BASE_TREE:
        raise ValueError("unexpected pinned base tree")
    toolchain = blob(PROJECT + "lean-toolchain").decode().strip()
    if toolchain != "leanprover/lean4:v" + LEAN_VERSION:
        raise ValueError("unexpected pinned toolchain")
    version = run([lean, "--version"]).decode().strip()
    if "version " + LEAN_VERSION + "," not in version or "commit " + LEAN_COMMIT + "," not in version:
        raise ValueError(f"wrong Lean version/commit: {version}")
    manifest_bytes = blob(PROJECT + "lake-manifest.json")
    manifest = json.loads(manifest_bytes)
    if manifest.get("name") != "PscVerif":
        raise ValueError("wrong project manifest")
    package_info = []
    cache_dirs = []
    for entry in manifest["packages"]:
        name, rev = entry["name"], entry["rev"]
        p = packages / name
        cache = p / ".lake/build/lib/lean"
        actual = run(["git", "-C", p, "rev-parse", "HEAD"]).decode().strip()
        dirty = run(["git", "-C", p, "status", "--porcelain", "--untracked-files=no"]).decode()
        if rev != actual or dirty:
            raise ValueError(f"package mismatch/dirty tracked source: {name}, expected {rev}, actual {actual}")
        if (cache / "PscVerif").exists():
            raise ValueError(f"contaminated package cache {cache}")
        # Lake may leave an unused dependency (e.g. Cli) unbuilt.
        # Include only existing manifest-pinned external cache roots; a missing
        # object needed by Lean will fail during the fresh source replay.
        if cache.is_dir():
            cache_dirs.append(cache)
        package_info.append({"name": name, "revision": rev,
                             "cache": str(cache) if cache.is_dir() else None})

    # Build a module-source map using only exact canonical or specified archive
    # paths, not working-tree files or any project .olean.
    sources = {}
    def add(module, origin, data, relative, candidate_path=None):
        if module in sources:
            raise ValueError(f"ambiguous module {module}: {sources[module]['origin']} and {origin}")
        sources[module] = {"origin": origin, "data": data, "relative": relative,
                           "candidate_path": candidate_path}

    all_paths = git("ls-tree", "-r", "--name-only", BASE).decode().splitlines()
    for p in all_paths:
        if p.startswith(PROJECT + "PscVerif/") and p.endswith(".lean"):
            rel = p.removeprefix(PROJECT)
        elif any(p.startswith(a) for a in ARCHIVES) and p.endswith(".lean") and not audit_name(Path(p)):
            rel = Path(p).name
        else:
            continue
        module = rel.removesuffix(".lean").replace("/", ".")
        # Lazy loading avoids reading unrelated base files.
        add(module, f"git:{BASE}:{p}", None, rel)

    candidate_modules, audits = [], {}
    for path in sorted(candidate.rglob("*.lean")):
        if path.is_symlink():
            raise ValueError(f"symlinked candidate source: {path}")
        rel = path.relative_to(candidate).as_posix()
        data = path.read_bytes()
        code = lean_code(data.decode("utf-8"))
        if re.search(r"\b(?:sorry|admit)\b|^\s*(?:(?:private|protected)\s+)*axiom\b", code, re.M):
            raise ValueError(f"unproved declaration or added axiom in candidate {rel}")
        module = rel.removesuffix(".lean").replace("/", ".")
        if audit_name(path):
            audits[module] = {"origin": f"candidate:{rel}", "data": data, "relative": rel, "candidate_path": path}
        else:
            add(module, f"candidate:{rel}", data, rel, path)
            candidate_modules.append(module)
    if not candidate_modules or not audits:
        raise ValueError("candidate directory must contain both modules and audit files")

    srcdir, logdir = out / "src", out / "logs"
    srcdir.mkdir(); logdir.mkdir()
    builtins = ("Init", "Lean", "Std", "Mathlib", "Aesop", "Batteries", "Qq", "ProofWidgets", "Plausible", "LeanSearchClient", "ImportGraph", "Cli")
    dag = {}
    visiting = set()
    def materialize(src):
        if src["data"] is None:
            p = src["origin"].split(":", 2)[2]
            src["data"] = blob(p)
            src["git_blob_sha"] = git("rev-parse", BASE + ":" + p).decode().strip()
        target = srcdir / src["relative"]
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(src["data"])
        src["sha256"] = sha(src["data"])

    def visit(module):
        if module in visiting:
            raise ValueError(f"cyclic import: {module}")
        if module in dag:
            return
        visiting.add(module)
        src = sources[module]
        materialize(src)
        deps = set()
        for m in imports(src["data"]):
            if m in sources:
                visit(m)
                deps.add(m)
            elif not m.startswith(tuple(x + "." for x in builtins)) and m not in builtins:
                # Do not silently satisfy a missing PSC or archived dependency.
                raise ValueError(f"{module}: unknown import {m}")
        visiting.remove(module)
        dag[module] = deps
    for m in candidate_modules:
        visit(m)
    for name, a in audits.items():
        materialize(a)
        for m in imports(a["data"]):
            if m in sources:
                visit(m)
            elif not m.startswith(tuple(x + "." for x in builtins)) and m not in builtins:
                raise ValueError(f"{name}: unknown audit import {m}")

    def public_source(m, src):
        row = {"module": m, "origin": src["origin"], "path": src["relative"],
               "sha256": src["sha256"]}
        if "git_blob_sha" in src:
            row["git_blob_sha"] = src["git_blob_sha"]
        return row
    provenance = {"base": BASE, "tree": tree, "lean": version, "manifest_sha256": sha(manifest_bytes),
                  "packages": package_info, "external_artifact_boundary": "manifest-pinned external package .olean cache; all reached native and pinned archive project sources compiled afresh",
                  "modules": [public_source(m, sources[m]) | {"deps": sorted(dag[m])} for m in sorted(dag)],
                  "audits": [public_source(m, a) for m, a in sorted(audits.items())]}
    (out / "provenance.json").write_text(json.dumps(provenance, indent=2) + "\n")
    (out / "lake-manifest.json").write_bytes(manifest_bytes)
    print(f"PIN {BASE} TREE {tree}")
    print(f"DAG {len(dag)} modules, including {len(candidate_modules)} candidate modules; {len(audits)} audit scripts")
    sys.stdout.flush()
    if args.plan_only:
        print("PLAN ONLY: no compilation or theorem acceptance")
        return

    # New source/output root first, external manifest caches next; replace any
    # inherited LEAN_PATH and remove LEAN_SRC_PATH. No local PSC objects reused.
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [srcdir, *cache_dirs])))
    env.pop("LEAN_SRC_PATH", None)
    env.pop("LEAN_PATH_EXT", None)

    def lean_module(name):
        source = srcdir / sources[name]["relative"]
        dest = source.with_suffix(".olean")
        proc = subprocess.run([str(lean), "-j1", "-o", str(dest), str(source.relative_to(srcdir))],
                              cwd=srcdir, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = proc.stdout
        (logdir / (name + ".log")).write_text(log)
        print(f"BUILD {name} {proc.returncode}", flush=True)
        if proc.returncode != 0 or re.search(r"sorryAx|uses [\x27\x22]sorry[\x27\x22]|(?:^|\n).*error:", log):
            raise RuntimeError(f"build failed {name}: {log}")
        if not dest.is_file():
            raise RuntimeError(f"object missing after successful compilation: {name}")
        return name

    done = set()
    running = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as executor:
        while len(done) < len(dag):
            for name in sorted(set(dag) - done - set(running.values())):
                if dag[name] <= done and len(running) < args.jobs:
                    running[executor.submit(lean_module, name)] = name
            if not running:
                raise RuntimeError("DAG scheduler made no progress")
            completed, _ = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
            for f in completed:
                done.add(f.result())
                del running[f]

    all_receipts = {}
    total = 0
    for name, audit in sorted(audits.items()):
        proc = subprocess.run([str(lean), "-j1", audit["relative"]], cwd=srcdir,
                              env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = proc.stdout
        (logdir / (name + ".log")).write_text(log)
        if proc.returncode != 0:
            raise RuntimeError(f"audit failed {name}: {log}")
        result = audit_receipts(audit["data"], log)
        all_receipts[name] = result
        total += len(result)
        print(f"AUDIT {name}: {len(result)} standard-only receipts", flush=True)

    # Confirm that materialized source and all candidate input bytes remained
    # identical throughout compilation. Existing module blobs are immutable.
    for src in [*(sources[m] for m in dag), *audits.values()]:
        if sha((srcdir / src["relative"]).read_bytes()) != src["sha256"]:
            raise RuntimeError("materialized source changed: " + src["origin"])
        if src["candidate_path"] and src["candidate_path"].read_bytes() != src["data"]:
            raise RuntimeError("candidate changed during replay: " + src["origin"])
    report = {"compiled_modules": len(done), "candidate_modules": len(candidate_modules),
              "audits": all_receipts, "audit_receipts": total,
              "unique_audited_endpoints": len({r["name"] for result in all_receipts.values() for r in result})}
    (out / "receipts.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"PASS: {len(done)} fresh source modules; {total} standard-only receipts "
          f"({report['unique_audited_endpoints']} unique audited endpoints)", flush=True)


if __name__ == "__main__":
    try:
        main()
    except Exception as e:
        print("REPLAY FAILED:", e, file=sys.stderr, flush=True)
        sys.exit(1)
