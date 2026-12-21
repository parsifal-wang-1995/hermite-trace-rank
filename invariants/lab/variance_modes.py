"""Exact checks for a variance hyperplane with two groups of coordinates.

I has p entries with unit data, J has q entries with equal data T/q.
The rank-three example has seven rational stationary points. The remaining
tests isolate the algebraic equality of objective values and verify the
multiplicity of the symmetric point from a polynomial norm.
"""

from __future__ import annotations

import itertools
from math import comb, prod

from sympy import QQ, Matrix, Poly, Symbol, diag
from sympy import Rational as Q

X = Symbol("x")
Z = Symbol("z")


def turning(p, q, k):
    return k * (k + q), (p - k) * (p - k + q), 2 * k * (p - k) + p * q


def parameter(p, q, k, x):
    a, b, c = turning(p, q, k)
    return (a * x + b / x + c) / q


def positions(p, q, k, x):
    u = 1 + 1 / x
    v = (p - k + k * x) * u / q
    return [u * x] * k + [u] * (p - k) + [v] * q


def center(p, q, T):
    u = (p**2 + q * T) / (p * (p + q))
    return [u] * p + [u * p / q] * q


def score(p, q, T, y):
    n = p + q
    sample = [1] * p + [T / q] * q
    signs = [1] * p + [-1] * q
    assert len(y) == n and min(y) > 0
    assert sum(x * d for x, d in zip(y, signs)) == 0
    assert sum(h / x for x, h in zip(y, sample)) == n
    lam = [d * (x - h) / x**2 for x, h, d in zip(y, sample, signs)]
    assert len(set(lam)) == 1
    # An exact null-space basis for the variance constraint.
    B = Matrix.eye(n - 1).col_join(Matrix([signs[:-1]]))
    assert Matrix([signs]) * B == Matrix.zeros(1, n - 1)
    hessian = B.T * diag(*[(2 * h - x) / x**3 for h, x in zip(sample, y)]) * B
    assert hessian.det() != 0
    # The characteristic polynomial is real-rooted by symmetry.
    # Descartes is exact for such a polynomial after substituting -x.
    seq = [(-1) ** j * c for j, c in enumerate(hessian.charpoly().all_coeffs()) if c]
    return sum(bool(v * w < 0) for v, w in itertools.pairwise(seq))


def seven():
    p, q, T = 3, 1, Q(14)
    h = center(p, q, T)
    assert h == [Q(23, 12)] * 3 + [Q(23, 4)]
    assert score(p, q, T, h) == 0
    print("symmetric minimum", h, "determinant", prod(h))
    all_y = {tuple(h)}
    for x, index in [(Q(3, 2), 1), (Q(2), 0)]:
        assert parameter(p, q, 1, x) == T
        y = positions(p, q, 1, x)
        print("three permutations", y, "index", index, "determinant", prod(y))
        for j in range(3):
            v = y.copy()
            v[0], v[j] = v[j], v[0]
            assert score(p, q, T, v) == index
            all_y.add(tuple(v))
    assert len(all_y) == 7 and min(all_y, key=prod) == tuple(h)


def equality(p, q):
    """The determinant comparison on the one-large branch after clearing."""
    n = p + q
    a, b, c = turning(p, q, 1)
    num = a * X**2 + (p**2 + c) * X + b
    d = (p * n * (X + 1)) ** n * X * (p - 1 + X) ** q - p**q * num**n
    return Poly(d, X, domain="ZZ")


def test_tie(p, q):
    wall = 2 * p + Q(p * p, q)
    a, b, _ = turning(p, q, 1)
    poly = equality(p, q)
    # At the upper wall the second solution of T(x)=T(1) is b/a.
    assert poly.eval(Q(b, a)) < 0
    roots = []
    for (l, h), k in poly.intervals(eps=Q(1, 10**12), inf=1, sup=Q(b, a)):
        assert (l * l - b / Q(a)) * (h * h - b / Q(a)) > 0
        if l * l > b / Q(a):
            assert k == 1
            roots.append((l, h))
    assert len(roots) == 1
    l, h = roots[0]
    assert parameter(p, q, 1, l) > p and parameter(p, q, 1, h) < wall
    assert poly.eval(l) >= 0 and poly.eval(h) <= 0
    if (p, q) == (3, 1):
        exact = Poly(
            -48 * (X + 3) * (X - 1) ** 3 * (X**4 + 32 * X**3 - 30 * X**2 - 72 * X - 27),
            X,
        )
        assert poly == exact
        left, right = parameter(p, q, 1, l), parameter(p, q, 1, h)
        assert Q(14044300046, 10**9) < left < right < Q(14044300047, 10**9)
        print("four equal global maxima between T=14.044300046 and T=14.044300047")


def norm(p, q, T):
    """Eliminate the square roots by taking all sign choices on I.

    The two output polynomials give the product as u + v sqrt(1+T z/q).
    """
    r = QQ.poly_ring(Z)
    z = r.gens[0]
    n = p + q
    one = r.one
    w = one + QQ.convert(T / q) * z
    u, v = one, r.zero

    def multiply(a, b):
        nonlocal u, v
        u, v = u * a + w * v * b, v * a + u * b

    for k in range((p + 1) // 2):
        a = n**2 + q * q * w - (p - 2 * k) ** 2 * (1 - z)
        b = -2 * n * q * one
        for _ in range(comb(p, k)):
            multiply(a, b)
    if p % 2 == 0:
        for _ in range(comb(p, p // 2)):
            multiply(-n * one, q * one)
    return Poly.from_dict(dict(u), Z, domain=QQ), Poly.from_dict(dict(v), Z, domain=QQ)


def wall_check(p, q):
    T = 2 * p + Q(p**2, q)
    u, v = norm(p, q, T)
    f = Poly(1 + (T / q) * Z, Z, domain=QQ)
    total = u * u - f * v * v
    assert total.degree() == 2**p
    expected = 2 ** (p - 1) + (comb(p, p // 2) // 2 if p % 2 == 0 else 0)
    h = total
    m = 0
    while not h.eval(1):
        h = h.exquo(Poly(Z - 1, Z, domain=QQ))
        m += 1
    assert m == expected
    assert h.eval(0) == 0 and h.diff().eval(0)
    assert 1 + sum(comb(p, k) for k in range(1, (p + 1) // 2)) + expected == 2**p


if __name__ == "__main__":
    seven()
    for p in range(3, 11):
        for q in range(1, 7):
            test_tie(p, q)
            for k in range(1, p):
                for x in [Q(3, 2), Q(3)]:
                    a, b, _ = turning(p, q, k)
                    if a * x * x == b:
                        continue
                    t = parameter(p, q, k, x)
                    y = positions(p, q, k, x)
                    assert score(p, q, t, y) == k - bool(a * x * x > b)
    print("Global-mode transitions and restricted Hessians checked for 48 pairs.")
    for p in range(1, 8):
        for q in range(1, 4):
            wall_check(p, q)
    print("Symmetric multiplicities from polynomial norms checked for 21 pairs.")
