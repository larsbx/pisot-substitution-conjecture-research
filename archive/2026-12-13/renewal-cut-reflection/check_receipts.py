"""Validate the exact recursively checked declaration set, with only standard axioms."""
import pathlib
import re
import sys

cut_names = {'coords_injective', 'residual_zero_iff', 'address_locate', 'address_unique',
             'address_prefix', 'cut_affine', 'cut_zero_return', 'cut_is_native_boundary',
             'mem_cutPositions', 'check_iff', 'complete_cuts', 'coords_parikh_sum',
             'coords_residual_sum', 'cut_index_delta', 'cutPositions_nodup',
             'accepted_cut_nodup', 'AcceptedMetadata.row_exact', 'AcceptedMetadata.complete'}
join_names = {'AcceptedBoth.exactRows', 'AcceptedBoth.reachable_metadata',
              'AcceptedBoth.reachable_complete_cuts'}
expected = {'Psc.RenewalCutReflection.' + n for n in cut_names} | {
    'Psc.RenewalJoinedReflection.' + n for n in join_names}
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
print(f'RENEWAL_CUT_JOINED_STANDARD_ONLY_RECEIPTS {len(actual)}')
