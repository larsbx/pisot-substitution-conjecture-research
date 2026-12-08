"""Refuse a missing or substituted axiom receipt, or a nonstandard axiom."""
import subprocess, sys, tempfile
from pathlib import Path
root, log = map(Path, sys.argv[1:])
src = Path(__file__).resolve().parent
checker = root / "archive/2026-12-02/padded-obstruction/check_receipts.py"
audit = src / "AuditC4RankTwoNonunitExclusion.lean"
s = log.read_text()
lines = s.splitlines(keepends=True)
assert len(lines) == 16
with tempfile.TemporaryDirectory() as d:
    p = Path(d) / "mutated.log"
    for tag, mutant in [
        ("omitted endpoint", "".join(lines[:-1])),
        ("substituted endpoint", s.replace("Psc.C4RankTwoNonunitExclusion.rankTwo_absDet_eq_one", "Psc.Fake.rankTwo_absDet_eq_one")),
        ("nonstandard axiom", s.replace("Quot.sound", "sorryAx", 1)),
    ]:
        assert mutant != s
        p.write_text(mutant)
        r = subprocess.run([sys.executable, str(checker), str(audit), str(p)], capture_output=True)
        assert r.returncode != 0, tag
        print("REFUSED", tag)
