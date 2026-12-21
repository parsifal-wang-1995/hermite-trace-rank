"""Four-label inverse for arbitrary E6 height germs on a real splitting disk.

Input six distinct labels ordered by increasing height. Ties may be broken
arbitrarily. delta(S) gives the projected colength and positive(S,i,j) the
binary answer with distinguished entries i,j. S is a frozenset in both calls.
Return the Morse indices in the supplied order, without any split squares.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "foundation"))
from signed_lattice import complementary_split

WORDS = {
    (0, 1, 1): "000111",
    (0, 1, 0): "001011",
    (0, 0, 1): "001101",
    (0, 0, 0): "001112",
    (1, 0, 1): "010011",
    (1, 1, 0): "010101",
    (1, 1, 1): "010112",
}


def recover(labels, delta, positive, sigma=1):
    labels = tuple(labels)
    if len(labels) != 6 or len(set(labels)) != 6 or sigma not in (-1, 1):
        raise ValueError("Supply six different labels and the central sign.")
    if sigma == -1:
        inverse = recover(labels[::-1], delta, positive)
        return tuple(2 - k for k in inverse[::-1])
    bits = []
    for a, b in ((0, 1), (2, 3), (2, 4)):
        i, j = labels[a], labels[b]
        edge = complementary_split(labels, delta, i, j, 4)
        if edge is None:
            raise ValueError("No complementary comparison. Inconsistent E6 table.")
        J, K = edge
        bits.append(positive(J | {i, j}, i, j) == positive(K | {i, j}, i, j))
    if tuple(bits) not in WORDS:
        raise ValueError("The determinant signs are inconsistent with the height order.")
    return tuple(map(int, WORDS[tuple(bits)]))
