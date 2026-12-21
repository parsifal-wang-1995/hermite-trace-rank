"""A second exact calculation of Gaussian covariance degrees.

This uses the fixed points of the maximal torus on complete quadrics.
It does not use the kernel recurrence, Grassmannian formulas or Lascoux
coefficients of complete_quadrics.py. All fractions are exact.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import combinations, pairwise
from math import comb, prod

Partition = tuple[tuple[int, ...], ...]


def partitions(t: tuple[int, ...]):
    if not t:
        yield ()
    for i in (1, 2):
        for group in combinations(t, i):
            rest = tuple(x for x in t if x not in group)
            for tail in partitions(rest):
                yield (group, *tail)


def fixed_classes(blocks: Partition):
    labels = [b[0] + b[-1] for b in blocks]
    tangent = [x - y for a, b in combinations(blocks, 2) for x in a for y in b]
    for b in blocks:
        if len(b) == 2:
            i, j = b
            tangent += [i - j, j - i]
    normal = [x - y for x, y in pairwise(labels)]
    return labels[0], -labels[-1], tangent, normal


def degrees(weights: tuple[int, ...], copies: int = 1) -> tuple[list[int], int]:
    """copies=1 gives covariance, copies=0 gives the primal complement."""
    n = len(weights)
    N = n * (n + 1) // 2 - 1
    total = [Fraction(0) for _ in range(N + 1)]
    fixed = 0
    for blocks in partitions(weights):
        fixed += 1
        h, g, tangent, normal = fixed_classes(blocks)
        euler = prod(tangent + normal)
        assert euler and len(tangent) + len(normal) == N
        # f(z) = c_z(T(-log D)) / ((1+hz)^N (1+gz)^copies).
        f = [1] + [0] * N
        for w in tangent:
            for j in range(N, 0, -1):
                f[j] += w * f[j - 1]
        for v in [h] * N + [g] * copies:
            for j in range(1, N + 1):
                f[j] -= v * f[j - 1]
        # h^(N-s) times coefficient of z^s in f(z) (1+hz)^s.
        # The inverse binomial transform accounts for the sign (-1)^s.
        for i, x in enumerate(f):
            total[i] += Fraction(x * h ** (N - i), euler)
    assert all(x.denominator == 1 for x in total)
    values = [
        (-1) ** s * sum(comb(s, i) * int(total[i]) for i in range(s + 1))
        for s in range(N + 1)
    ]
    return values, fixed


def compare(extended: bool = False) -> None:
    from complete_quadrics import MORE, TABLE, check_table

    computed = {}
    for n in TABLE:
        result, fixed = degrees(tuple(2**i for i in range(n)))
        altered, _ = degrees(tuple(3**i - 4 for i in range(n)))
        assert result == altered
        if n == 6:
            assert fixed == 3690
        computed[n] = result
        print(n, "fixed points", fixed, "degrees", result, flush=True)
    check_table(computed)
    if extended:
        for n, expected in MORE.items():
            result, fixed = degrees(tuple(2**i for i in range(n)))
            print(n, "fixed points", fixed, "dimension 17", result[16], flush=True)
            assert result[16] == expected


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--extended",
        action="store_true",
        help="include all fixed points in sizes 7 and 8",
    )
    compare(parser.parse_args().extended)
