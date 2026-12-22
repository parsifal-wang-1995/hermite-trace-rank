"""Enumerate contact trees and verify the inverse against all within-pair flips."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from random import Random

from block_contacts import four_block_example, recover


def partitions(labels):
    # All ways to split a cluster into children at one further precision.
    if not labels:
        yield ()
        return
    x = labels[0]
    for p in partitions(labels[1:]):
        yield ((x,), *p)
        for j in range(len(p)):
            yield (*p[:j], (x, *p[j]), *p[j + 1 :])


def histories(n):
    for first in partitions(tuple(range(n))):
        for second in product(*(partitions(G) for G in first)):
            M = [[int(i != j) for i in range(n)] for j in range(n)]
            for G in (*first, *sum(second, ())):
                for i, j in combinations(G, 2):
                    M[i][j] += 1
                    M[j][i] += 1
            yield tuple(map(tuple, M))


@cache
def arrangements(sizes):
    groups = tuple(tuple(range(sum(sizes[:i]), sum(sizes[: i + 1]))) for i in range(len(sizes)))
    choices = [
        (
            k,
            [
                tuple(combinations(sum(chosen, ()), 2))
                for chosen in product(*(combinations(G, h) for G, h in zip(groups, k, strict=True)))
            ],
        )
        for k in product(*(range(m + 1) for m in sizes))
    ]
    flips = [sum(p, ()) for p in product(*(permutations(G) for G in groups))]
    return choices, flips


def table(M, sizes):
    choices, _ = arrangements(sizes)
    return {k: min(sum(M[i][j] for i, j in S) for S in sets) for k, sets in choices}


def check(M, sizes):
    data = table(M, sizes)
    asked = set()

    def ask(k):
        assert sum(x > 0 for x in k) <= 4
        asked.add(k)
        return data[k]

    answer = recover(sizes, ask)
    _, flips = arrangements(sizes)
    assert any(
        all(M[v[i]][v[j]] == answer[i][j] for i, j in combinations(range(len(M)), 2)) for v in flips
    ), (M, answer, sizes, data)
    assert len(asked) <= 10 * len(sizes) ** 2
    return max((sum(x > 0 for x in k) for k in asked), default=0)


def four_blocks():
    sizes = (2,) * 4
    first, second = map(four_block_example, (True, False))
    A, B = table(first, sizes), table(second, sizes)
    assert all(A[k] == B[k] for k in A if 0 in k)
    assert (A[1, 1, 2, 2], B[1, 1, 2, 2]) == (22, 21)
    for M in (first, second):
        assert check(M, sizes) == 4
        assert all(M[i][j] >= min(M[i][h], M[h][j]) for i, j, h in permutations(range(8), 3))
    print("Two eight-root trees agree on every three-block table, then give 22 and 21.")


def random_tree(n, rng):
    words = [tuple(rng.randrange(2) for _ in range(8)) + (i,) for i in range(n)]

    def entry(i, j):
        if i == j:
            return 0
        return next(2 * d for d, (x, y) in enumerate(zip(words[i], words[j])) if x != y)

    return tuple(tuple(entry(i, j) for j in range(n)) for i in range(n))


def matrices():
    """Check the rank-one trace examples and the integral coordinate change."""
    from check_orders import order
    from sympy import Matrix, Symbol, cancel, diag, eye, ones, prod, zeros

    for v in (Matrix([2, -1]), Matrix([2, 2, -1]) / 3):
        m = len(v)
        u = eye(m)[:, 0]
        e = ones(m, 1)
        H = (
            (eye(m) + e * e.T) / 3
            if m == 2
            else eye(m) - (u - v) * (u - v).T / ((u - v).dot(u - v) / 2)
        )
        assert H * e == e and H.T * e == e and H.T * v == u
        assert (H.T * H == eye(m)) == (m == 3)
    t = Symbol("t")

    def powers(values, n):
        return Matrix([[x**r for x in values] for r in range(n)])

    def integral(M):
        for y in M:
            if y:
                num, den = cancel(y).as_numer_denom()
                assert order(num) >= order(den)

    for b, h, pad in [(1, 1, 0), (2, 3, 0), (3, 1, 1)]:
        s, f = t**b, t**h
        X = [s, s * (1 + f), s * f * f]
        extra = [i * t for i in range(1 + pad)]
        Y = [s * f, s * f / 2, s * (2 - f / 2 + f * f)]
        corrected = powers(Y, 3)
        extra_values = Matrix([[prod(y - z for z in extra) for y in Y]])
        correction = cancel((sum(x**2 for x in X) - sum(y**2 for y in Y)) / sum(extra_values))
        corrected[2, :] += correction * extra_values
        U = (powers(X, 3).inv() * corrected).applyfunc(cancel)
        assert (ones(1, 3) * U - ones(1, 3)).applyfunc(cancel) == zeros(1, 3)
        assert (U * ones(3, 1) - ones(3, 1)).applyfunc(cancel) == zeros(3, 1)
        integral(U)
        integral(U.inv())
        n = len(extra) + 3
        # Interpolate after moving the three evaluations. Working in Q(t)
        # checks the actual two-sided change over the discrete valuation ring.
        for left, right, V in ((X, Y, U), (Y, X, U.inv())):
            # Lagrange interpolation on all nodes, computed columnwise.
            image = powers(left + extra, n) * diag(V, eye(len(extra)))
            nodes = right + extra
            for row in image.tolist():
                values = list(map(cancel, row))
                for j in range(n):
                    integral(values[:1])
                    values = [
                        cancel((v - values[0]) / (nodes[i + j + 1] - nodes[j]))
                        for i, v in enumerate(values[1:])
                    ]
    print("Trace changes and both directions of three integral interpolation maps verified.")


def four_roots():
    from fractions import Fraction as Q

    for A in (True, False):
        d = [(1, 1, 1, 1) for _ in range(4)]
        d = [list(row) for row in d]
        d[0][1] = d[1][0] = 2
        if A:
            d[2][3] = d[3][2] = 3
        else:
            for i in (0, 1):
                d[i][3] = d[3][i] = 2
        quota = table(d, (3, 1))
        if A:
            first = quota
        else:
            assert quota == first
        vectors = set()
        for pi in permutations(range(4)):
            x = [None] * 4
            for j, i in enumerate(pi):
                x[i] = Q(1, 2) ** sum(d[i][v] for v in pi[:j])
            vectors.add(tuple(x))
        maximum = max(sum(v) for v in vectors)
        assert maximum == Q(53, 32)
        face = [v for v in vectors if sum(v) == maximum]
        if A:
            totals = [x + y for x, y, _, _ in face]
            assert min(totals) < maximum / 2 < max(totals)
        else:
            assert min(v[2] for v in face) > maximum / 4
    print("Four roots: identical quotas and distinct optima at q=1/2 for every placement.")


def main():
    matrices()
    four_roots()
    four_blocks()
    counts = Counter()
    for n in range(1, 7):
        for M in histories(n):
            for k in range(n // 2 + 1):
                counts[check(M, (2,) * k + (1,) * (n - 2 * k))] += 1
    print(
        "Exhaustive contact levels 1,2,3 through six roots",
        sum(counts.values()),
        sorted(counts.items()),
    )
    rng = Random(483290)
    for _ in range(100):
        n = rng.randrange(7, 11)
        k = rng.randint(1, n // 2)
        check(random_tree(n, rng), (2,) * k + (1,) * (n - 2 * k))
    print("100 further random trees through ten roots checked.")


if __name__ == "__main__":
    main()
