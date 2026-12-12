from fractions import Fraction as Q
from pathlib import Path
import runpy
import pytest

m = runpy.run_path(str(Path(__file__).parents[1] / "oracles/python/best_peres_contraction.py"))
produce, verify = m["produce"], m["verify"]
sigma = ((0, 1), (0, 0), (2, 2))
lengths = (Q(1),)*3
beta = Q(2)
states = [(0, 1, 0), (1, 0, 0)]

def test_productive_literal():
    c = produce(sigma, lengths, beta, states)
    assert c[-2:] == (1, Q(3, 4))
    assert c[0] == [[(1, 1, 1)], [(0, 1, 1)]]
    c[0][0].append(c[0][0][0])
    with pytest.raises(ValueError, match="forged"):
        verify(sigma, lengths, beta, states, c)

def test_incomplete():
    with pytest.raises(ValueError, match="incomplete"):
        produce(sigma, lengths, beta, states[:1])

def test_closed_cycle():
    with pytest.raises(ValueError, match="closed"):
        produce(((0,0),(1,1),(2,2)), lengths, beta, states[:1])

def test_empty_boundary():
    assert produce(sigma, lengths, beta, [])[-2:] == (1, Q(1,2))
    with pytest.raises(ValueError, match="positive strict"):
        produce(sigma, lengths, beta, [(0,0,1)])

def test_false_block():
    c = produce(sigma, lengths, beta, states)
    with pytest.raises(ValueError, match="false block"):
        verify(sigma, lengths, beta, states, (*c[:-1], Q(1,4)))
