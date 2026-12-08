"""Independent refusal controls for the archived audit/byte gates.

Mutations are made only to temporary log or source copies. The real Lean
proof sources and the original kernel receipts are never modified.
"""
from pathlib import Path
import hashlib
import re
import subprocess
import sys
import tempfile

src = Path(__file__).resolve().parent
root = src.parents[2]
out = Path(sys.argv[1]).resolve()
checker = root / "archive/2026-12-02/padded-obstruction/check_receipts.py"
audit = src / "AuditC4LegalStrictRestriction.lean"
source = src / "C4LegalStrictRestriction.lean"
log = out / "fork/logs/AuditC4LegalStrictRestriction.log"
s = log.read_text()
match = re.search(r"^'Psc\.C4LegalStrictRestriction\.periodic_fork_of_strict' depends on axioms: \[[^\]]*\]", s, re.M)
assert match, "missing the exact final fork receipt"
row = match.group(0)
assert "Classical.choice" in row
variants = {
    "omitted_final_endpoint": s[:match.start()] + s[match.end():],
    "duplicated_final_endpoint": s + row + "\n",
    "substituted_endpoint_name": s.replace(row, row.replace("periodic_fork_of_strict", "other_fork"), 1),
    "unexpected_axiom": s.replace(row, row.replace("Classical.choice", "unapproved_fork_axiom"), 1),
    "sorry_receipt": s.replace(row, row.replace("Classical.choice", "sorryAx"), 1),
}
good = subprocess.run([sys.executable, str(checker), str(audit), str(log)],
                      capture_output=True, text=True, check=True)
print("POSITIVE", good.stdout.strip())
with tempfile.TemporaryDirectory() as d:
    d = Path(d)
    for name, altered in variants.items():
        p = d / (name + ".log")
        p.write_text(altered)
        r = subprocess.run([sys.executable, str(checker), str(audit), str(p)],
                           capture_output=True, text=True)
        assert r.returncode != 0, f"accepted {name}"
        print("REFUSED", name + ":", (r.stdout+r.stderr).strip())
    rel = source.relative_to(root).as_posix()
    records = (src / "evidence/source.sha256").read_text().splitlines()
    expected = next(r.split("  ", 1)[0] for r in records if r.split("  ", 1)[1] == rel)
    assert hashlib.sha256(source.read_bytes()).hexdigest() == expected
    p = d / source.name
    manifest = d / "source.sha256"
    p.write_bytes(source.read_bytes())
    manifest.write_text(expected + "  " + source.name + "\n")
    subprocess.run(["sha256sum", "--check", "--strict", manifest.name], cwd=d,
                   capture_output=True, check=True)
    p.write_bytes(source.read_bytes() + b"\n-- substituted byte control\n")
    r = subprocess.run(["sha256sum", "--check", "--strict", manifest.name],
                       cwd=d, capture_output=True, text=True)
    assert r.returncode != 0, "accepted substituted source"
    print("REFUSED substituted_source:", r.stdout.strip())
print("VERIFIED_REFUSAL_CONTROLS", len(variants)+1)
