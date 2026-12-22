"""Polynomial measurements and optimality certificates in small formats.

Exhaust all pairs of binary 2-by-2 matrices of degree at most one.
Use direct row elimination and determinants of actual contractions.
Also test the sharp degree example against every flattening.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import inf, log

from sympy import Matrix, Symbol

from pencil_value import from_minima, pencil, t


def mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
    return z


def order(x):
    return (x & -x).bit_length() - 1 if x else inf


def det(M):
    a, b, c, d = M
    return mul(a, d) ^ mul(b, c)


def orders(M, N):
    a, b, c, d = M
    e, f, g, h = N

    def minors(cols):
        return min(order(det(s + t)) for s, t in combinations(cols, 2))

    return from_minima(
        min(map(order, M + N)),
        minors(((a, c), (b, d), (e, g), (f, h))),
        minors(((a, b), (c, d), (e, f), (g, h))),
        min(map(order, (det(M), det(N), det(tuple(i ^ j for i, j in zip(M, N)))))),
    )


def reduced(M, N):
    """Clear one pivot over the local ring in characteristic two.

    The common denominator of all formulas below is the unit pivot,
    after canceling the minimum power of t.
    """
    k = min(map(order, M + N))
    M, N = tuple(v >> k for v in M), tuple(v >> k for v in N)
    if not any(x & 1 for x in M):
        M, N = N, M
    p = next(i for i, x in enumerate(M) if x & 1)
    a, b, c, d = (M[i ^ p] for i in range(4))
    e, f, g, h = (N[i ^ p] for i in range(4))
    # Divide the pivot column and pivot row by unit factors as needed.
    # Diagonalize M and then clear the top left entry in N.
    C = mul(a, d) ^ mul(b, c)
    U = mul(a, g) ^ mul(c, e)
    V = mul(a, f) ^ mul(b, e)
    H = mul(a, h) ^ mul(c, f) ^ mul(b, g) ^ mul(d, e)
    return k, min(order(C), order(H)), order(U), order(V)


def exhaustive():
    full = 0
    profiles = set()
    for z in product(range(4), repeat=8):
        if not any(z):
            continue
        M, N = z[:4], z[4:]
        value = orders(M, N)
        profiles.add(value)
        k, h, u, v = reduced(M, N)
        assert value.content == k and value.left == min(u, h) and value.right == min(v, h)
        assert value.determinant == min(h, u + v)
        if value.determinant != inf:
            full += 1
            for a in (Q(1, 5), Q(1, 2), Q(3, 4)):
                x, y = value.spreads(a)
                assert x <= u and y <= v and x + y <= h and x + y == value.determinant
                # Endpoint of the permitted interval if the two marginal
                # probabilities differ. No transcendental comparison needed.
                if x < a * (x + y):
                    assert x == value.left
                if x > a * (x + y):
                    assert y == value.right
    print(f"65535 binary pencils, {full} with full endpoints, {len(profiles)} profiles")
    return full, len(profiles)


def larger_examples():
    # The only exceptional position of the second matrix is its last diagonal.
    for n in range(2, 7):
        m = n + 2
        for k in (m, m + 1, 2 * m):
            M = Matrix.diag(*([1] * (n - 1) + [t**k]))
            N = Matrix.ones(n) * t**m
            N[-1, -1] = 0
            for U, V in ((M, N), (M.T, N.T)):
                block = U.row_join(V)
                # A unit minor through rank n-1. Every n-minor is divisible
                # by t^m by its last row, and this one realizes that order.
                assert block[: n - 1, : n - 1].det() == 1
                assert block[:, [*range(n - 1), n]].det() == t**m
            assert M[0, 0] * N[-1, 0] - M[-1, 0] * N[0, 0] == t**m
            if n == 2:
                for prime in (None, 2, 3, 5):
                    p = pencil((M, N), prime=prime)
                    assert (p.left, p.right, p.determinant) == (m, m, k)
                    assert abs(p.log_value(log(2)) - log(1 + 2 ** (-k))) < 1e-12
    x = Symbol("x")
    data = ((x**2, 0, 0, 0), (0, x**7, 0, 0))
    case = pencil(data, x)
    assert case.spreads() == (inf, 5)
    assert pencil([(1, 0, 0, 0)], prime=2).spreads() == (inf, inf)


if __name__ == "__main__":
    assert exhaustive() == (64068, 21)
    larger_examples()
