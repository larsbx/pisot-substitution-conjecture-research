"""Refuse missing, repeated or nonstandard recursive Lean axiom receipts."""
import pathlib, re, sys
names = {'zero_tileCut','prepend_tileCut','rank_tileCut','common_tileCut','rank_diagonal',
         'beta_le_imageBound','primitive_ratio','actual_length_bound','certified_enumeration',
         'certified_selected_hit','primitiveCheck_iff'}
expected = {'Psc.RenewalPacketBound.' + n for n in names}
text = pathlib.Path(sys.argv[1]).read_text()
actual = {}
for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S):
    assert name not in actual, name
    actual[name] = {v.strip() for v in axioms.split(',') if v.strip()}
for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
    assert name not in actual, name
    actual[name] = set()
assert set(actual) == expected, (expected-set(actual),set(actual)-expected)
assert all(v <= {'propext','Classical.choice','Quot.sound'} for v in actual.values()), actual
print(f'RENEWAL_PACKET_BOUND_STANDARD_ONLY_RECEIPTS {len(actual)}')
