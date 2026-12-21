"""Exact checks for nested exceptional inverses on the original projections.

The two D4 examples and the smaller E6 factor are actual deformations.
The D7 check uses the leading terms of the scaled graph. Its extension to
an analytic E8 path follows from the local product chart in the text.
"""

from itertools import combinations, combinations_with_replacement, product
from math import prod

import sympy as sp
from check_e6_orientation import minors, sign, subsets, t, valuation
from exceptional_coefficients import WEIGHTS, cluster_types, leading_y, local_type
from flint import ctx, fmpq, fmpq_poly, fmpq_series


def rows(n, points, scale=1):
    v, u = WEIGHTS[n][1][1:3]
    assert n in (6, 8)
    return [
        [t ** (scale * (u * i + v * j)) * x**i * y**j for x, y in points]
        for i, j in product(range(2), range(n // 2))
    ]


def directions(n, points, heights, jacobians, expected):
    v, u = WEIGHTS[n][1][1:3]
    d, p = minors(rows(n, points))

    def delta(S):
        assert len(S) <= 3
        return d[S]

    def depth(i, j):
        return WEIGHTS[n][0] + valuation(heights[i] - heights[j])

    a, groups = cluster_types(n, depth, delta)
    assert a == v and sorted(kind for _, kind in groups) == sorted(expected)

    def coefficient(J, i, j):
        (k,) = J
        y = points[k][1]
        left = points[i][1] - y
        right = points[j][1] - y
        w = right[valuation(right)] / left[valuation(left)]
        assert p(J, i, j) == (w > 0)
        return w

    for C, kind in groups:
        if kind not in ("D4", "E6"):
            continue
        q = next(i for i in range(n) if i not in C)
        for i, j in combinations(C, 2):
            depth_ij, R = leading_y(i, j, q, v, u, delta, coefficient)
            x, y = (r - s for r, s in zip(points[j], points[i]))
            assert depth_ij == min(valuation(x), valuation(y))
            assert R == y[depth_ij] / (points[q][1] - points[i][1])[0]
            if kind == "D4":
                eps = p(frozenset(C) - {i, j}, i, j)
                assert eps == (sign(jacobians[i] * jacobians[j]) < 0)
    return d


def two_clusters(i, j, k, kind):
    one = fmpq_poly(1)
    if kind == "D4":
        roots = [-one - t**i, -one + t**i, one - t**j, one + t**j]
    else:
        roots = [-3 * t**i, -(t**i), 4 * t**i, one]
    coeffs = [one]
    for y in roots:
        coeffs = [x - y * z for x, z in zip([0, *coeffs], [*coeffs, 0])]
    points = list(product((-(t**k), t**k), roots))

    def primitive(y):
        return sum(x * y ** (i + 1) / (i + 1) for i, x in enumerate(coeffs))

    heights = [primitive(y) - 2 * x**3 / 3 for x, y in points]
    J = [2 * x * prod(y - z for z in roots if z != y) for x, y in points]
    return directions(8, points, heights, J, ("D4", "D4") if kind == "D4" else ("E6", "A2"))


def split_cubic(sgn):
    # X^3/3-X Y^2+Y^4/4+v(3 X^2/2+Y^2)
    ctx.cap = 80
    v = fmpq_series([0, sgn])
    points = [(fmpq_poly(0), fmpq_poly(0)), (-3 * sgn * t, fmpq_poly(0))]
    for small in (True, False):
        # Eliminate X=(Y^2+2v)/2. Newton in Y or Y/v at the two positive roots at zero.
        w = fmpq_series([2])
        for _ in range(7):
            if small:
                f = v * v * w**4 / 4 + (5 * v / 2 - 1) * w * w + 4
                g = v * v * w**3 + (5 * v - 2) * w
            else:
                f = w**4 / 4 + (5 * v / 2 - 1) * w * w + 4 * v * v
                g = w**3 + (5 * v - 2) * w
            assert g[0]
            w -= f / g
        y = v * w if small else w
        x = (y * y + 2 * v) / 2
        assert not (x * x - y * y + 3 * v * x) and x.prec == ctx.cap
        x, y = fmpq_poly(x.coeffs()), fmpq_poly(y.coeffs())
        points.extend([(x, y), (x, -y)])
    z = sgn * t
    heights = [x**3 / 3 - x * y * y + y**4 / 4 + z * (3 * x * x / 2 + y * y) for x, y in points]
    J = [(2 * x + 3 * z) * (-2 * x + 3 * y * y + 2 * z) - 4 * y * y for x, y in points]
    assert list(map(sign, J))[:4] == [1, -1, -1, -1]
    d = directions(6, points, heights, J, ("D4", "A1", "A1"))
    assert max(d.values()) < ctx.cap


def branches():
    X, Y, Z, B, L, k, R, T, D, E = sp.symbols("X Y Z B L k R T D E")
    F = k * Z**3 / 3 + L * Z * Z * Y + B * Z * Y**3 + R * Y**4 + T * Y**5
    g = -B * Y * Y / (2 * L)
    assert (
        sp.expand(
            F.subs(Z, g) - R * Y**4 - (T - B**2 / (4 * L)) * Y**5 + k * B**3 * Y**6 / (24 * L**3)
        )
        == 0
    )
    f = F.subs({k: 1, L: sp.Rational(5, 4), B: 1, R: 0, T: sp.Rational(1, 5)})
    assert f.subs({Z: -2, Y: 1}) == sp.Rational(8, 15)
    assert all(f.diff(s).subs({Z: -2, Y: 1}) == 0 for s in (Z, Y))
    assert f.subs(Z, -2 * Y**2 / 5).expand() == -8 * Y**6 / 375
    # Recover the two coefficients of the polynomial at a triple line.
    Q = X**3 / 3 + B * X * Y**3 + D * Y**4 / 4 + E * Y**5 / 5
    x = -Y * (D + E * Y) / (3 * B)
    p = (D + E * Y) ** 2 + 9 * B**3 * Y
    assert (
        sp.cancel(Q.diff(Y).subs(X, x)) == 0
        and sp.cancel(Q.diff(X).subs(X, x) - Y**2 * p / (9 * B**2)) == 0
    )
    assert (
        sp.cancel(Q.subs(X, x) - Y**4 * (5 * D - 4 * E * Y) / 180 - x**3 / 3 - B * x * Y**3 / 3)
        == 0
    )
    for m in range(5, 8):
        # Valuation alternatives at the pole up to depth 12.
        for depths in combinations_with_replacement(range(1, 13), m - 1):
            ds = tuple(sorted((max(depths), *depths), reverse=True))
            a = sum(ds)
            if a <= 2 * (ds[0] + ds[1]):
                continue
            if a > 2 * sum(ds[:3]):
                assert m == 7 and a < 2 * sum(ds[:4])
            assert local_type(m, 2 * (m - 1), 2) == f"D{m}"


def sharp():
    u = [fmpq(1, i) for i in (-7, -8, 5, 4, 3, 2, 1)]
    b2 = prod(u)
    assert b2 == fmpq(1, 6720) and sum(1 / x for x in u) == 0
    X = fmpq_poly([0, 1])
    P = ((-prod(X - x for x in u) - b2) // X**2).integral()
    assert P.derivative() * X**2 + b2 == -prod(X - x for x in u)
    h = [P(x) - b2 / x for x in u]
    assert [sorted(h).index(x) + 1 for x in h] == [7, 6, 3, 2, 4, 1, 5]
    # Unit changes of the two local coordinates have been suppressed.
    # Only the long tangent, its curvature, and the first transverse term
    # are used for the minors through four labels.
    points = [(fmpq(5, 4) * t**2 * x - fmpq(2, 5) * t**4 * x * x + t**5 / x, t**2 * x) for x in u]
    points.append((fmpq_poly(fmpq(-3, 4)), fmpq_poly(1)))
    A = rows(8, points, 2)
    d, positive = minors(A)
    neg, reverse = minors([[x(-t) for x in row] for row in A])
    assert neg == d
    signature = [[0, 0, 8, 22, 39, 61, 91, 129], [None, 0, 6, 18, 34, 55, 79, 109, 147]]
    assert all(d[S] == signature[int(7 in S)][len(S)] for S in d)
    assert all(x % 2 == 0 for S, x in d.items() if len(S) <= 3)
    changes = 0
    for S in subsets(range(8)):
        if len(S) > 5:
            continue
        for i, j in combinations(sorted(S), 2):
            J = S - {i, j}
            gamma = d[S] + d[J] - d[J | {i}] - d[J | {j}]
            if gamma and positive(J, i, j) != reverse(J, i, j):
                assert len(S) == 5 and gamma == 4 and j == 7
                changes += 1
    assert changes == 140
    return changes


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    branches()
    print("Double and triple lines verified.")
    for r in [(1, 1, 1), (1, 2, 3), (3, 1, 2), (4, 5, 1), (2, 6, 4)]:
        for kind in ("E6", "D4"):
            two_clusters(*r, kind)
    for eps in (1, -1):
        split_cubic(eps)
    print("Twelve analytic examples of corank two checked by projected minors.")
    print(sharp(), "changing signs on five labels, none on four.")
