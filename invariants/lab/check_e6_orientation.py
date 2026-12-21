"""Exact checks of the complementary decoder at rank six and the cutoff in general."""

import sys
from functools import cmp_to_key, lru_cache
from itertools import combinations, product
from math import inf
from pathlib import Path

from e6_orientation import recover
from flint import fmpq_poly

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "foundation"))
from signed_lattice import (
    SignedLattice,
    complementary_split,
    complete_table,
    signed_from_projections,
    subsets,
)

t = fmpq_poly([0, 1])


def valuation(x):
    return next((i for i, a in enumerate(x) if a), inf)


def sign(x):
    return (1 if x[valuation(x)] > 0 else -1) if x else 0


def minors(rows):
    """All colengths and conditional signs by cofactor expansion in Q[t]."""
    labels = tuple(range(len(rows)))

    @lru_cache(None)
    def minor(I, S):
        if not I:
            return fmpq_poly(1)
        return sum(
            (-1) ** (len(I) - 1 - j) * rows[i][S[-1]] * minor(I[:j] + I[j + 1 :], S[:-1])
            for j, i in enumerate(I)
        )

    table = {
        S: min(valuation(minor(I, tuple(sorted(S)))) for I in combinations(labels, len(S)))
        for S in subsets(labels)
    }
    assert all(d < inf for d in table.values())

    @lru_cache(None)
    def positive(J, i, j):
        # A minimal minor on J+i gives a row by expansion in its last column.
        # After division by the content on J, it attains m_i. If gamma > 0
        # it also attains m_j, with the required relative sign.
        a, b = table[J | {i}], table[J | {j}]
        assert table[J | {i, j}] + table[J] > a + b
        for I in combinations(labels, len(J) + 1):
            x = minor(I, (*sorted(J), i))
            if valuation(x) == a:
                y = minor(I, (*sorted(J), j))
                assert valuation(y) == b
                return x[a] * y[b] > 0
        raise AssertionError("No minimal cofactor.")

    return table, positive


def check_arcs(a, b, c, d, e, positions):
    labels = tuple(range(6))
    heights = []
    indices = []
    jacobians = []
    for x, y in positions:
        A = a * y**2 + b * y + c
        slope = 2 * a * y + b
        P = y**4 / 4 + d * y**2 / 2 + e * y
        assert x * x + A == 0 and x * slope + y**3 + d * y + e == 0
        J = 2 * x * (2 * a * x + 3 * y**2 + d) - slope**2
        assert J
        heights.append(x**3 / 3 + x * A + P)
        indices.append(1 if sign(J) < 0 else (0 if sign(x) > 0 else 2))
        jacobians.append(J)
    rows = [[x**i * y**j for x, y in positions] for i in range(2) for j in range(3)]
    table, positive = minors(rows)

    def small(S):
        assert len(S) <= 4
        return table[S]

    def probe(J, i, j):
        assert len(J) <= 2
        return positive(J, i, j)

    assert complete_table(labels, small) == table
    assert (
        signed_from_projections(labels, small, probe).generators
        == SignedLattice(labels, table, positive).generators
    )
    blocked = 0
    for i, j in combinations(labels, 2):
        assert complementary_split(labels, small, i, j, 4)
        rest = frozenset(labels) - {i, j}
        for pair in combinations(rest, 2):
            J = frozenset(pair)
            K = rest - J
            gamma = table[J | {i, j}] + table[J] - table[J | {i}] - table[J | {j}]
            if not gamma:
                blocked += 1
                continue
            answer = probe(J, i, j) == probe(K, i, j)
            assert answer == (sign(jacobians[i] * jacobians[j]) < 0)

    def compare(i, j):
        return sign(heights[i] - heights[j])

    ties = len({str(h) for h in heights}) < 6
    for reverse in (False, True):
        order = sorted(labels[:: -1 if reverse else 1], key=cmp_to_key(compare))
        for sigma in (-1, 1):
            calls = []

            def ask(S, i, j, calls=calls):
                calls.append(len(S))
                return probe(S - {i, j}, i, j)

            L = order[::sigma]
            answer = recover(L, small, ask, sigma)
            assert calls == [4] * 6
            assert answer == tuple(indices[i] if sigma == 1 else 2 - indices[i] for i in L)
    return ties, blocked


def split():
    zero = fmpq_poly(0)
    for i, j in product(range(1, 8), range(1, 4)):
        for u, v in ((-(t**j), zero), (-2 * t**j - t ** (j + 2), t**j)):
            w = -u - v
            yield (
                zero,
                zero,
                -(t ** (2 * i)),
                u * v + v * w + w * u,
                -u * v * w,
                list(product((-(t**i), t**i), (u, v, w))),
            )


def coupled():
    # Prescribe y=v,u and their negatives, and two points over y=0.
    for k in range(1, 4):
        for h, j in product(range(k + 1), repeat=2):
            a = t ** (2 * k)

            def pair(degree, factor, k=k):
                r = t ** (3 * k + degree) * factor
                s = t ** (3 * k - degree) / factor
                return r - s, r + s

            V, R = pair(h, 2)
            U, S = pair(j, 3)
            v, u = (V + U) / 2, (V - U) / 2
            w = R * S // (4 * a)
            l = V * U // (4 * a)
            d = -(u**2 + v**2) / 2 - 2 * a**3
            zero = fmpq_poly(0)
            positions = [
                (w, zero),
                (-w, zero),
                (a * a + l, u),
                (a * a + l, -u),
                (a * a - l, v),
                (a * a - l, -v),
            ]
            yield a, zero, -w * w, d, zero, positions


def cutoff():
    for n in range(3, 15):
        h = n // 2
        first = [0] + [2] * (n - 2) + [4]
        other = [0] + [2] * (h - 1) + [3] * (n % 2) + [4] * (h - 1) + [6]
        assert first[:h] == other[:h] and first[h] != other[h]
        for weights in (first, other):
            assert all(weights[i] + weights[-i - 1] == weights[-1] for i in range(n))
            assert all(
                weights[min(i + j, n - 1)] <= x + y
                for i, x in enumerate(weights)
                for j, y in enumerate(weights)
            )

            def delta(S, w=weights, h=h):
                assert len(S) <= h + 1
                return sum(w[: len(S)])

            A = complete_table(range(n), delta)
            assert all(d == sum(weights[: len(S)]) for S, d in A.items())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    cutoff()
    tests = [check_arcs(*arc) for family in (split, coupled) for arc in family()]
    print(
        len(tests),
        "rational arcs,",
        sum(t for t, _ in tests),
        "with ties,",
        sum(b for _, b in tests),
        "vanishing differences.",
    )
    print("Both central signs and tie orders. Sharp colength examples through rank 14.")
