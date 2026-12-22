"""Finite checks of the weighted Hall criterion over F_2.

Bit vectors represent columns. A matrix is a tuple of columns, and a space
is represented by its reduced basis. All weights are positive integers,
normalized only for comparisons. Enumerators are for small dimensions.
"""

from functools import cache
from itertools import combinations, product


def basis(vectors):
    """Canonical binary echelon basis with highest nonzero bit as pivot."""
    rows = {}
    for v in vectors:
        for j in sorted(rows, reverse=True):
            if v & (1 << j):
                v ^= rows[j]
        if v:
            h = v.bit_length() - 1
            for i, previous in rows.items():
                if previous & (1 << h):
                    rows[i] ^= v
            rows[h] = v
    return tuple(rows[j] for j in sorted(rows))


@cache
def subspaces(n):
    spaces = {()}
    for v in range(1, 1 << n):
        spaces |= {basis((*s, v)) for s in spaces}
    return tuple(sorted(spaces))


@cache
def coordinate_bases(space, n):
    possibilities = []
    for indices in combinations(range(n), len(space)):
        mask = sum(1 << i for i in indices)
        if len(basis(v & mask for v in space)) == len(space):
            possibilities.append(indices)
    return possibilities


@cache
def extrema(space, weights):
    # Enumerate all coordinate bases rather than using the greedy proof.
    costs = [sum(weights[i] for i in I) for I in coordinate_bases(space, len(weights))]
    return min(costs), max(costs)


def apply(matrix, v):
    result = 0
    for i, column in enumerate(matrix):
        if (v >> i) & 1:
            result ^= column
    return result


@cache
def image(matrices, space):
    return basis(apply(matrix, v) for matrix in matrices for v in space)


def defect(matrices, p, q):
    """Positive iff some subspace violates the criterion."""
    return max(
        sum(q) * extrema(s, p)[0] - sum(p) * extrema(image(matrices, s), q)[1]
        for s in subspaces(len(p))
    )


def products(p, q):
    return tuple(x * y for x in p for y in q)


def kronecker(x, y, target_dim):
    """Tensor product of two binary matrices. The inner target has target_dim rows."""
    return tuple(
        sum(v << (target_dim * i) for i in range(u.bit_length()) if (u >> i) & 1)
        for u in x
        for v in y
    )


def binary_spaces():
    return [tuple((m & 3, m >> 2) for m in space) for space in subspaces(4)]


def products_test():
    families = binary_spaces()
    w = [(1, 1), (1, 2), (2, 1)]
    assert len(families) == 67
    valid = [(a, p, q) for a, p, q in product(families, w, w) if not defect(a, p, q)]
    pairs = 0
    for i, (a, p, q) in enumerate(valid):
        for b, r, t in valid[: i + 1]:
            mats = tuple(kronecker(x, y, 2) for x in a for y in b)
            assert defect(mats, products(p, r), products(q, t)) == 0
            pairs += 1
    print(
        f"{len(valid)} admissible spaces with weights, {pairs} unordered products, all 67 subspaces of each input"
    )
    return len(valid), pairs


def three_sites():
    # Transposes of E12, E21 and E13+E31.
    compressed = ((2, 0, 0), (0, 1, 0), (4, 0, 1))
    alternating = ((2, 1, 0), (4, 0, 1), (0, 4, 2))
    equal = (1, 1, 1)
    unequal = (2, 1, 1)
    for a in compressed, alternating:
        ranks = [len(basis(tuple(apply(cols, v) for cols in zip(*a)))) for v in range(8)]
        assert max(ranks) == 2
    assert defect(compressed, equal, equal) == 3
    assert defect(compressed, unequal, unequal) == 0
    assert defect(alternating, equal, equal) == 0
    # Explicit 2 by 2 matrix substitution in the alternating example gives rank six.
    e12, e21, identity = (0, 1), (2, 0), (1, 2)
    blocks = [kronecker(x, y, 2) for x, y in zip(alternating, (identity, e12, e21))]
    assert len(basis(x ^ y ^ z for x, y, z in zip(*blocks))) == 6
    print(
        "Two spaces of ordinary rank two, different Hall weights and an invertible alternating blow-up"
    )


if __name__ == "__main__":
    three_sites()
    assert products_test() == (331, 54946)
