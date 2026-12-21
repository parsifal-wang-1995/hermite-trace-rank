"""Prime-square examples and their arithmetic lifts, using exact Smith factors.

For each prime, evaluate every term of the separating inequality as a
polynomial in the discount variable t. The length tests at all
precisions follow from the resulting coefficient identity.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache

from sympy import ZZ, Matrix, expand, isprime, symbols
from sympy.matrices.normalforms import smith_normal_form

t = symbols("t")


def frame(p):
    n = p + 1
    axes = [frozenset([i]) for i in range(n)]
    diagonals = [frozenset([n + i]) for i in range(n)]
    g, h = frozenset([2 * n]), frozenset([2 * n + 1])
    return axes, diagonals, g, h


def rank_test(p, rank):
    axes, diag, g, h = frame(p)

    def join(X):
        return frozenset().union(*X)

    def cond(x, y):
        return rank(x | y) - rank(y)

    def info(x, y, z=frozenset()):
        return cond(x, z) - cond(x, y | z)

    A = join(axes)
    V = [A - x for x in axes]
    n = len(axes)
    a, c = axes[0], axes[-1]
    d, e, f = join(diag[:-2]), diag[-2], diag[-1]
    k = sum(cond(y, z) + cond(g, x | y) for x, y, z in zip(axes, diag, V))
    u = sum(map(rank, V)) - (n - 1) * rank(A)
    excess = sum(map(rank, axes)) - rank(A)
    char_p = rank(e) - cond(g, axes[-2]) + k + u
    away = sum(map(rank, diag)) - sum(cond(g, z) for z in V) + n * k + u + excess
    r_p = 3 * cond(h, d | e | f) + info(d, a, f) + info(d | e, c) + info(d | e, g)
    r_n = info(h, a) + cond(g, f | c) + cond(c, f | g) + 2 * info(c, g)
    lhs = info(h, a, f) + info(h, c) + info(h, g)
    m = cond(f, d | e)
    return tuple(map(expand, (lhs, m, k, u, excess, char_p, away, r_p, r_n)))


def example(p: int):
    assert isprime(p)
    n = p + 1
    mat = Matrix.eye(n)
    g = Matrix.ones(n, 1)
    A = [mat[:, i] for i in range(n)]
    D = [g - a for a in A]
    cols = [*A, *D, g, D[-1] - p * A[0], p * A[-1]]

    @lru_cache(None)
    def rank(S):
        if not S:
            return 0
        selected = sorted(S) + ([2 * n + 2] if 2 * n + 1 in S else [])
        M = Matrix.hstack(*(cols[i] for i in selected))
        h = smith_normal_form(M, domain=ZZ)
        result = 0
        for x in h.diagonal():
            if x:
                i = 0
                while x % p == 0:
                    i += 1
                    x //= p
                result += t**i
        return result

    lhs, m, *errors = rank_test(p, rank)
    assert lhs == 3 * t - t**2 and m == t and not any(errors)
    # Tightness makes the same difference valid for the balanced inequality.
    ground = frozenset(range(2 * n + 2))
    assert rank(ground) == n
    assert all(rank(ground - {i}) == n for i in ground)
    difference = expand(lhs - 2 * m)
    for b in [1, 2, 3, 4, 8]:
        value = sum(int(difference.coeff(t, i)) * (b - i) for i in range(b))
        assert value == int(b >= 2)
    print(
        f"p={p}, {2 * n + 2} variables, {rank.cache_info().currsize} Smith computations, "
        "all errors zero, discrepancy t - t^2"
    )


def balance(p: int) -> dict:
    """Compute the exact coefficients on the finite supports required."""
    support = set()
    rank_test(p, lambda S: (support.add(S), 0)[1])

    def diff(s):
        lhs, m, _k, _u, _e, c, a, r, b = rank_test(p, lambda x: int(x == s))
        return int(lhs - 2 * m - r - b - c - 2 * a)

    v = {s: diff(s) for s in support if s}
    ground = frozenset(range(2 * p + 4))
    w = dict(v)
    for i in ground:
        k = sum(z for s, z in v.items() if i in s)
        assert k <= 0
        w[ground] = w.get(ground, 0) - k
        w[ground - {i}] = w.get(ground - {i}, 0) + k
    for i in ground:
        assert sum(z for s, z in w.items() if i in s) == 0
    return {s: z for s, z in w.items() if z}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primes", type=int, nargs="*", default=[2, 3, 5, 7, 11, 13])
    args = parser.parse_args()
    for p in args.primes:
        example(p)
    weights = balance(2)
    assert sum(abs(x) for x in weights.values()) == 221
    assert sum(abs(x) * (len(s) + int(7 in s)) for s, x in weights.items()) == 1134
    neg = sum(-x * (len(s) + int(7 in s)) for s, x in weights.items() if x < 0)
    pos = sum(x * (len(s) + int(7 in s)) for s, x in weights.items() if x > 0)
    assert pos == neg == 567
    # At the midpoint and t=1/2 the paired construction works as soon
    # as 2**k > 567, by the universal second-order remainder estimate.
    a = Fraction(1, 2)
    q = Fraction(1, 2)
    eps = q**10
    lower = a * eps * (q - q * q) - a * (1 - a) * eps**2 * pos / 2
    assert lower > 0 and 2**9 < pos < 2**10
    print("Twin bound p=2, k >= 10. Normalized margin at k=10 at least", lower)


if __name__ == "__main__":
    main()
