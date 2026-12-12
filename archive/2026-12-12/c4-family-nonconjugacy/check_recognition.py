"""Independent exact marker-recognition controls, not a topology proof.

Child coordinates here are ordered occurrence indices, not physical lengths.
The certificate (unique nonzero terminal marker, isolated final-type parent)
is checked symbolically for the k>=2 affine-run cell and exactly for k=1.
Finite legal windows are independent cross-checks, not the uniform proof.
"""
import sys
from pathlib import Path
from c4_family_nonconjugacy import (
    from_parry_digits, greedy_digits, legal_bigrams, parametric_words, require,
)

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'oracles' / 'python'))
from h1_census_ap import legal_words  # noqa: E402


def marker_contract(words):
    last = len(words) - 1
    require(words[last] == ((0, 2),), 'final parent is not exactly two zeros')
    marker_to_parent = {}
    for a, w in enumerate(words[:-1]):
        prefix = w[:-1]
        require(w[-1] == (a + 1, 1) and all(s == 0 for s, _ in prefix),
                'nonzero marker must occur exactly once at the terminal child')
        require(a + 1 not in marker_to_parent, 'ambiguous marker')
        marker_to_parent[a + 1] = (a, sum(m for _, m in prefix))
    require((last, last) not in legal_bigrams(words), 'consecutive unmarked parents legal')
    return marker_to_parent, last


def recover_anchored(track, contract):
    """Return parent label and child-index interval between marked anchors."""
    dictionary, last = contract
    marks = []
    for end, marker in enumerate(track):
        if marker == 0:
            continue
        require(marker in dictionary, 'unknown marker')
        a, n = dictionary[marker]
        start = end - n
        require(start >= 0 and all(v == 0 for v in track[start:end]),
                'missing literal marker prefix')
        marks.append((a, start, end + 1))
    require(bool(marks), 'no anchor')
    result = [marks[0]]
    for parent in marks[1:]:
        right = result[-1][2]
        gap = parent[1] - right
        require(gap in (0, 2), 'overlap or repeated unmarked parent')
        if gap:
            require(track[right:right+2] == (0, 0), 'forged unmarked image')
            result.append((last, right, right + 2))
        result.append(parent)
    return result


def finite_calibration(k):
    words = from_parry_digits(greedy_digits(k))
    contract = marker_contract(words)
    sigma = tuple(tuple(s for s, m in w for _ in range(m)) for w in words)
    windows = sorted(legal_words(sigma, 5))
    checked = 0
    for parent in windows:
        original = []
        track = []
        for a in parent:
            start = len(track)
            track.extend(sigma[a])
            original.append((a, start, len(track)))
        marks = [i for i, p in enumerate(original) if p[0] != contract[1]]
        if not marks:
            continue
        expected = original[marks[0]:marks[-1]+1]
        require(recover_anchored(tuple(track), contract) == expected,
                'actual ordered parent recovery mismatch')
        checked += 1
    print(f'k={k}: {checked} legal parent windows with a marker; exact anchored recovery')


def controls():
    # At the affine-cell base k=2, symbolically preserve runs and endpoint
    # maps: every growing multiplicity has constant term >=2; only zero
    # prefixes vary, so markers, adjacency closure and final image are fixed.
    pwords = parametric_words(True)
    for a, w in enumerate(pwords):
        for s, (b, slope) in w:
            require(b >= 1 and slope >= 0 and (slope == 0 or (s == 0 and b >= 2)),
                    'affine support or marker drift')
    require(pwords[-1] == ((0, (2, 0)),), 'final parent length drifts')
    base = tuple(tuple((s, b) for s, (b, _) in w) for w in pwords)
    marker_contract(base)
    print('SYMBOLIC k=2+n: unique markers and no final-final legal adjacency')
    for k in (1, 2, 3, 16):
        finite_calibration(k)

    contract = marker_contract(base)
    sigma = tuple(tuple(s for s, m in w for _ in range(m)) for w in base)
    repeated = sigma[0] + sigma[-1] + sigma[-1] + sigma[0]
    for label, track in [
            ('repeated final parent', repeated),
            ('unanchored zero word', (0, 0, 0, 0)),
            ('missing zero prefix', (1,)),
            ('unknown marker', (0, 0, 3)),
            ('overlapping marked parents', (0, 0, 1, 1))]:
        try:
            recover_anchored(track, contract)
        except ValueError:
            print('REJECT', label)
        else:
            raise ValueError('accepted malformed control: ' + label)
    # Without legality, two distinct partitions of the periodic all-zero
    # child grid yield the same image. Labels are the final parent type.
    n = 8
    p0 = frozenset(range(0, n, 2))
    p1 = frozenset(range(1, n, 2))
    def children(parents):
        return frozenset((p + i) % n for p in parents for i in (0, 1))
    require(p0 != p1 and children(p0) == children(p1) == frozenset(range(n)),
            'unrestricted parent ambiguity witness failed')
    print('CONTROL unrestricted all-zero periodic tiling admits two parent partitions')


if __name__ == '__main__':
    controls()
