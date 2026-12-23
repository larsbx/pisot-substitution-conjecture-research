"""Refuse missing, repeated or nonstandard recursive Lean axiom receipts."""
import pathlib
import re
import sys

NAMES = {
    'mem_terminalRow', 'check_iff', 'forward_closed', 'discovery_reachable',
    'exact_carrier', 'finite_carrier', 'productive_of_hit', 'terminates_of_check',
    'seedList_iff', 'hit_path', 'hit_le_path', 'bounded_selected_hit',
    'exists_pathN', 'nonproductive_of_none', 'discovery_path', 'depth_le_path',
    'AcceptedProjection.exact', 'AcceptedProjection.finite',
}
expected = {'Psc.RenewalReflection.' + n for n in NAMES}
standard = {'propext', 'Classical.choice', 'Quot.sound'}
text = '\n'.join(pathlib.Path(p).read_text() for p in sys.argv[1:])
actual = {}
for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S):
    assert name not in actual, name
    actual[name] = {v.strip() for v in axioms.split(',') if v.strip()}
for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
    assert name not in actual, name
    actual[name] = set()
assert set(actual) == expected, (expected-set(actual),set(actual)-expected)
assert all(v <= standard for v in actual.values()), actual
print(f'RENEWAL_REFLECTION_STANDARD_ONLY_RECEIPTS {len(actual)}')
