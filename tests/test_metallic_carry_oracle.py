"""Independent Python oracle for the metallic carry automaton.

The canonical decision is kernel/psc/metallic_carry.mojo, pinned by
kernel/tests/test_metallic_carry.mojo. This test runs the stdlib oracle
oracles/python/metallic_carry.py, which compares exact values in
Q(sqrt(m^2 + 4)) instead of running the seven-state automaton, and checks
it against the same pinned counts of equal-value lasso pairs.
"""
import runpy
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
ORACLE = runpy.run_path(str(ROOT / "oracles/python/metallic_carry.py"))

# m: ordered lasso pairs with equal value, from the Mojo test table.
PINNED = {1: 270, 2: 690, 3: 1420}


def test_self_check():
    ORACLE["self_check"]()


@pytest.mark.parametrize("m", sorted(PINNED))
def test_equal_pair_counts(m):
    assert ORACLE["equal_pair_count"](m) == PINNED[m]


def test_refuses_malformed():
    with pytest.raises(ValueError):
        ORACLE["lasso_value"](2, (3,), (0,))
    with pytest.raises(ValueError):
        ORACLE["lasso_value"](2, (1,), ())
