"""A positive data pencil with every odd count from one through seventeen.

The reduced discriminant can be checked from the single pencil in two
projections. Use --extended to recompute the two degree-160
discriminants, full inverses and Hessian indices at nine samples.
"""

from __future__ import annotations

import argparse
from itertools import pairwise
from math import comb, factorial, prod

from critical_certificates import SEPARATED
from morse_certificates import enumerate_points
from score_pencil import CONFIGS, polynomial, project, residual, verify_open, z
from sympy import Poly, Rational, symbols

t = symbols("t")
zvar = z.as_expr()
U = (101, 102, 103, 101, 109)
V = tuple(SEPARATED)
SCALARS = (None, 150000, 102000, 101000, 99000, 80000, 50000, 20000, 1000)
ALL = (
    (1, 0, 0),
    (2, 1, 0),
    (3, 2, 0),
    (4, 3, 0),
    (5, 4, 0),
    (6, 5, 0),
    (6, 6, 1),
    (6, 7, 2),
    (6, 8, 3),
)


def sample(k):
    if k is None:
        return U
    return tuple(k * x + y for x, y in zip(U, V))


def curve(center):
    forms = [(1, x, center + y - x) for x, y in CONFIGS["parabola"]]
    # The location of the projection center changes only the second factor.
    pieces = 0
    for i in range(6):
        h = [a + i * b for a, b in zip(U, V)]
        low = [1] * len(forms)
        mat, f = project(forms, h, low, 2, 1)
        assert mat.shape == (5, 5)
        if i == 0:
            verify_open(forms, h, low, 2, 1, mat, f, residual(forms, mat, 2, 1))
        pieces += mat.det().as_expr() * prod(
            (t - j) * Rational(1, i - j) for j in range(6) if i != j
        )
    p = Poly(pieces, zvar, t, domain="ZZ")
    assert p.degree_list() == (17, 5)
    # One extra node checks the degree-five interpolation.
    h = [a - 2 * b for a, b in zip(U, V)]
    mat, _ = project(forms, h, [1] * len(forms), 2, 1)
    assert p.eval(t, -2).to_field() == polynomial(mat.det())
    return p


def discriminant(p):
    # Newton interpolation at 0,1,...,160. Integral polynomial coefficients
    # imply exact division by k! at the kth forward difference.
    d = 2 * (p.degree() - 1) * p.degree(t)
    values = []
    for i in range(d + 1):
        q = p.eval(t, i)
        assert q.degree() == p.degree()
        values.append(q.discriminant())
    result = Poly(0, t, domain="ZZ")
    basis = Poly(1, t, domain="ZZ")
    for i in range(d + 1):
        c, rem = divmod(int(values[0]), factorial(i))
        assert rem == 0
        result += basis.mul_ground(c)
        basis *= Poly(t - i, t, domain="ZZ")
        values = [y - x for x, y in pairwise(values)]
    assert result.degree() == d and result.eval(-1) == p.eval(t, -1).discriminant()
    return result


def branch(p, projected):
    disc = discriminant(p)
    _, f = disc.sqf_list()
    assert [(a.degree(), j) for a, j in f] == [(44, 1), (58, 2)]
    real = f[0][0].intervals(inf=0)
    assert len(real) == 8
    assert len(f[1][0].intervals(inf=0)) == projected
    bounds = [Rational(0) if k is None else Rational(1, k) for k in SCALARS]
    for ((a, b), m), l, h in zip(real, bounds, bounds[1:]):
        assert l <= a <= b < h and m == 1 and f[0][0].eval(l)
    print(
        "discriminant factors",
        [(a.degree(), m) for a, m in f],
        "positive zeros",
        [len(a.intervals(inf=0)) for a, _ in f],
    )
    return [a.primitive()[1] for a, _ in f]


def projective_degrees():
    for n in range(3, 19):
        for r in range(2, n):
            c = n - r
            a = sum(2**j * comb(c - 1 + j, j) for j in range(r - 1))
            d = a + 2 ** (r - 1) * comb(c + r - 2, r - 1)
            b = (r - 1) * d + (2 * c + 1 - r) * a
            assert d == sum(
                comb(n, k) * (-1) ** (r + k) * 2 ** min(r, k) for k in range(n + 1)
            )
            assert d % 2 == 1 and b % 2 == 0
            if r == 3:
                assert (d, a) == (2 * c * c + 4 * c + 1, 2 * c + 1)
                assert 1 - d + b // 2 == c * (2 * c - 1)
            if r == 2:
                assert b == 2 * d - 2
    print("Degree and ramification identities checked through n=18.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true")
    args = parser.parse_args()
    projective_degrees()
    p = curve(2)
    for i, k in enumerate(SCALARS):
        param = 0 if k is None else Rational(1, k)
        poly = p.to_field().eval(t, param)
        assert poly.degree() == 17 and poly.is_sqf
        count = len(poly.intervals())
        assert count == 2 * i + 1
        print("t", param, "distinct real points", count)
        if args.extended:
            y = enumerate_points("parabola", sample(k))
            full = tuple(sum(b[-1] == j for b in y) for j in range(3))
            pd = tuple(sum(b[-1] == j and min(b[2]) > 0 for b in y) for j in range(3))
            assert full == ALL[i] and pd == ALL[min(i, 2)]
            print("  negative indices", full, "positive definite", pd)
    if args.extended:
        d, h = branch(p, 5)
        d1, h1 = branch(curve(3), 4)
        assert d == d1 and h.gcd(h1).degree() == 0
        print("The same degree-44 simple part survives both projections.")


if __name__ == "__main__":
    main()
