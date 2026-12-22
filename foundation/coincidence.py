"""Equality patterns in Cartesian powers and polynomial tests on configurations.

Words are tuples of sheet labels. A common permutation of each block is
applied to all positions. No numerical coefficients enter a selected subset.
"""

from itertools import permutations, product


def framed(blocks, queries):
    """Expand the finite mask in the proof for small examples.

    Supply tuples (subset of words, repetitions). The first positions give
    an ordered list of all but one label in each block.
    """
    blocks = tuple(tuple(g) for g in blocks)
    labels = sum(blocks, ())
    if any(not g for g in blocks) or len(labels) != len(set(labels)):
        raise ValueError("Expected disjoint nonempty blocks")
    base = tuple(i for G in blocks for i in G[:-1])
    tail = []
    for S, m in queries:
        S = tuple(map(tuple, S))
        if m < 0 or not S or len(set(map(len, S))) != 1:
            raise ValueError("Need a nonempty word set and a nonnegative count")
        tail.extend([S] * m)
    if not tail:
        raise ValueError("Choose at least one positive count")
    mask = set()
    for images in product(*(permutations(g) for g in blocks)):
        perm = dict(zip(labels, sum(images, ()), strict=True))
        for words in product(*tail):
            mask.add(tuple(perm[j] for j in base + sum(words, ())))
    return frozenset(mask)


def pattern(word):
    """Canonical equality pattern for one block."""
    seen = {}
    return tuple(seen.setdefault(i, len(seen)) for i in word)


def cubic_mask():
    return frozenset(w for w in product(range(3), repeat=3) if len(set(w)) != 2)


def quartic_mask():
    def keep(i, j, u, v):
        if u != v:
            return i == j
        return len({i, j, u}) != 2

    return frozenset(w for w in product(range(3), repeat=4) if keep(*w))


class Relations:
    """Encode a linear system as affine dependencies of words.

    A variable is the weight at a positive position. A second position is
    forced to have the opposite weight. Each new coordinate imposes one
    vector relation. The points numbered 0 through d are the affine basis.
    """

    def __init__(self, dimension):
        if dimension < 1:
            raise ValueError("Need positive affine dimension")
        self.d = dimension
        self.slots = 0
        self.maps = []
        self.start = self.variable()

    def variable(self):
        i = self.slots
        self.slots += 2
        self.maps.append({i: 1, i + 1: 1})
        return i

    def copy(self, x):
        z = self.variable()
        self.maps.append({x: 1, z + 1: 1})
        return z

    def add(self, x, y, subtract=False):
        if x == y:
            y = self.copy(y)
        z = self.variable()
        self.maps.append({x: 1, y + int(subtract): 1, z + 1: 1})
        return z

    def multiply(self, x, point, axis):
        """Compute all coordinates times x and keep the requested output."""
        if point <= self.d or not 0 <= axis < self.d:
            raise ValueError("Expected a nonbasis point and a zero-based axis")
        outputs = [self.variable() for _ in range(self.d)]
        self.maps.append({x: point, **{z + 1: j + 1 for j, z in enumerate(outputs)}})
        return outputs[axis]

    def multiple(self, x, m):
        if m < 1:
            raise ValueError("Need a positive multiple")
        y = x
        for bit in bin(m)[3:]:
            y = self.add(y, y)
            if bit == "1":
                y = self.add(y, x)
        return y

    def finish(self, result):
        self.maps.append({result: 1})
        return tuple(tuple(con.get(i, 0) for con in self.maps) for i in range(self.slots))


def relation_words(d, polynomial):
    """Test a polynomial with integer coefficients in normalized coordinates.

    Terms are (coefficient, iterable of (point index, axis index)). For
    example [(1, [(2,0)]), (-2, [])] tests x_2 - 2 for a triple on a line.
    Keep the number of returned rows even if two words happen to coincide.
    """
    M = Relations(d)
    total = M.add(M.start, M.start, True)
    for coeff, factors in polynomial:
        if not coeff:
            continue
        x = M.multiple(M.start, abs(coeff))
        for i, j in factors:
            x = M.multiply(x, i, j)
        total = M.add(total, x, coeff < 0)
    return M.finish(total)
