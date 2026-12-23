"""Refuse missing, repeated or nonstandard recursive Lean axiom receipts."""
import pathlib, re, sys

names = {'mem_layer_iff','fixed_exact','fixed_at_card_bound','exact_at_card_bound',
         'scan_sound','scan_native_exact','scan_native_complete',
         'productive_hit_card_bound','enumerateNative','enumerateNative_exact',
         'mem_wordBall','card_wordBall_le','card_pairBall_le','scan_with_length_budget',
         'productive_hit_length_bound'}
expected = {'Psc.RenewalEnumeration.' + n for n in names}
actual = {}
text = pathlib.Path(sys.argv[1]).read_text()
for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S):
    assert name not in actual, name
    actual[name] = {v.strip() for v in axioms.split(',') if v.strip()}
for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
    assert name not in actual, name
    actual[name] = set()
assert set(actual) == expected, (expected-set(actual),set(actual)-expected)
assert all(v <= {'propext','Classical.choice','Quot.sound'} for v in actual.values()), actual
print(f'RENEWAL_EFFECTIVE_STANDARD_ONLY_RECEIPTS {len(actual)}')
