"""From raw polynomial rows to a flag, then hide every available label.

The reference answer groups roots by their first different coefficient.
A separate row reduction yields all leading spaces without child recursion.
"""

from itertools import count
from random import Random

from flag_contacts import node, recover
from flint import fmpq_poly
from sympy import Matrix, Rational, diag, eye


def history(labels, words, ids=None):
    if ids is None:
        ids = list(range(len(labels)))
    if len(ids) == 1:
        return labels[ids[0]]
    for i in count(0):
        parts = {}
        for j in ids:
            parts.setdefault(words[j][i], []).append(j)
        if len(parts) > 1:
            return node(i, [history(labels, words, G) for G in parts.values()])


def leading_flag(words):
    roots = list(map(fmpq_poly, map(list, words)))
    n = len(roots)
    stack = [[x**j for x in roots] for j in range(n)]

    def order(row):
        return next(i for i in count(0) if any(x[i] for x in row))

    stack = [(order(row), row) for row in stack]
    basis = []
    residue = []
    out = {}
    while stack:
        stack.sort(key=lambda z: -z[0])
        d, row = stack.pop()
        for v, e, s in basis:
            coeff = row[v][d] / s[v][e]
            if coeff:
                row = [x - y.left_shift(d - e) * coeff for x, y in zip(row, s, strict=True)]
        lead = [Rational(str(x[d])) for x in row]
        if any(lead):
            basis.append((next(i for i, a in enumerate(lead) if a), d, row))
            residue.append(lead)
            out[d] = Matrix(residue)
        else:
            stack.append((order(row), row))
    return sorted(out.items())


def hide(m, rng):
    if m == 1:
        return eye(1)
    if m == 2:
        return Matrix([[0, 1], [1, 0]]) if rng.randrange(2) else eye(2)
    u, v = rng.sample(range(1, 10), 2)
    w = Matrix([u, v, -u - v])
    return eye(3) - 2 * w * w.T / w.dot(w)


def example(sizes, words, rng):
    labels = [g for g, m in enumerate(sizes) for _ in range(m)]
    words = [tuple(z) for z in words]
    assert len(set(words)) == len(words) == len(labels)
    expected = history(labels, words)
    data = leading_flag(words)
    H = diag(*(hide(m, rng) for m in sizes))
    assert H.T * H == eye(len(labels)) and H * Matrix([1] * len(labels)) == Matrix(
        [1] * len(labels)
    )
    tree = recover(sizes, [(j, F * H) for j, F in data])
    assert tree == expected, (tree, expected, sizes, words)


def examples():
    # One occurrence per child, three distinguishable subtrees.
    yield (
        (3, 3),
        [(0, i, 0, 0, 0) for i in range(3)]
        + [(0, i, *[int(h == i) for h in range(3)]) for i in (2, 0, 1)],
    )
    # One occurrence per child, three identical subtrees.
    yield (3, 3), [(0, i, 0) for i in range(3)] + [(0, i, 1) for i in (2, 0, 1)]
    # Each color occurs once and twice. Choose a nonsymmetric tree.
    yield (3, 3), [(0, 0, 0), (0, 1, 0), (0, 1, 1), (0, 1, 3), (0, 0, 1), (0, 1, 2)]
    # Equal profile on two single children and another, mixed class.
    yield (3, 3, 2), [(1, 0), (2, 0), (3, 0), (2, 1), (1, 1), (3, 1), (3, 2), (3, 3)]
    # A triple inside a much later node of the tree.
    yield (1, 3, 1), [(0, 0, 3, 0), (0, 0, 1, 0), (0, 0, 1, 1), (0, 0, 2, 1), (0, 1, 0, 0)]
    # A split with one occurrence and two occurrences in every color.
    yield (3,), [(0, 1, 0), (0, 1, 1), (0, 2, 2)]
    yield (3, 2), [(0, 1, 0), (0, 1, 1), (0, 2, 2), (0, 2, 0), (0, 3, 0)]


def check_gram():
    """Leading Gram coefficients after removing the common dilation."""
    from itertools import combinations

    from sympy import Poly, Symbol, prod, sqrt

    e = Symbol("e")
    X = (0, 1, 1 + e, 1 - e)
    Y = (0, 8 * sqrt(3) * e**2 / 9, sqrt(3) / 2, sqrt(3) / 2 + 4 * e / sqrt(3))
    for values in (X, Y):
        for i, (power, leading) in enumerate(((0, 4), (0, 3), (2, 6), (6, 4)), 1):
            gram = sum(
                prod((x - y) ** 2 for x, y in combinations(take, 2))
                for take in combinations(values, i)
            )
            assert Poly(gram, e).terms()[-1] == ((power,), leading)
    print("All Gram leading terms for both four-root tuples checked.")


def main():
    check_gram()
    rng = Random(981733)
    tested = 0
    for sizes, words in examples():
        example(sizes, words, rng)
        tested += 1
    print(f"{tested} fixed trees including repeated child profiles checked.")
    for j in range(60):
        sizes = tuple([3] + [rng.randint(1, 3) for _ in range(rng.randrange(1, 4))])
        n = sum(sizes)
        words = [
            (0,) * (j % 3) + tuple(rng.randrange(2) for _ in range(5)) + (i,) for i in range(n)
        ]
        example(sizes, words, rng)
        tested += 1
    print(f"Recovered {tested} trees from orthogonally changed flags.")


if __name__ == "__main__":
    main()
