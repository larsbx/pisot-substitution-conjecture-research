"""Independent collared Anderson--Putnam calibration of the new ER replay."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'oracles' / 'python'))
import h1_census_ap as ap  # noqa: E402
from c4_family_nonconjugacy import literal, from_parry_digits, greedy_digits

for k in (1, 2, 3, 4, 16):
    for tag, words in [('literal', literal(k)),
                       ('greedy', from_parry_digits(greedy_digits(k)))]:
        sigma = [tuple(c for c, m in word for _ in range(m)) for word in words]
        result = ap.analyse(sigma)  # compares both collared vertex presentations
        expected = 4 if tag == 'literal' else (5 if k == 1 else 3)
        if result['dimH1'] != expected or result['det'] != 2:
            raise ValueError((k, tag, result))
        print(f'k={k} {tag}: independent AP dimH1={result["dimH1"]} det={result["det"]}')
