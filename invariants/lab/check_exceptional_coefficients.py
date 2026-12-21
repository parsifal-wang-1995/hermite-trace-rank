"""Polynomial identities and first weighted separations in the exceptional inverse."""

from itertools import product

import sympy as sp
from check_e6_orientation import complete_table, minors, sign, subsets, t, valuation
from exceptional_coefficients import (
    WEIGHTS,
    Separation,
    critical_graphs,
    interpolate,
    parity_four_to_five,
)
from flint import ctx, fmpq, fmpq_poly, fmpq_series


def identities():
    z, d, e, f, k, w, a, b = sp.symbols("z d e f k w a b")

    def coefficients(expr, n):
        return [sp.factor(expr.expand().coeff(z, i)) for i in range(n)]

    # Page 241
    L = -1 + 3 * z / 2
    U = z**2 * (z - 1)
    p = z**5 / 5 - z**4 / 4
    residual = p - U**2 / (4 * L) - k * U**3 / (24 * L**3) - k**2 * U**4 / (64 * L**5)
    assert coefficients(sp.series(residual, z, 0, 6).removeO(), 6)[4:] == [0, sp.Rational(3, 40)]
    terms = coefficients(sp.series(residual.subs(z, 1 + z), z, 0, 5).removeO(), 5)
    assert terms[1:3] == [0, 0]
    assert sp.expand(terms[3] - sp.Rational(1, 2) + k / 3) == 0
    assert sp.expand(terms[4] + k * k / 2 - k + sp.Rational(3, 4)) == 0

    # Pages 242-244
    U = 1 + 2 * d * z + (2 * e + d * d) * z * z + (2 * f + 2 * d * e) * z**3
    X = sp.series(sp.sqrt(U), z, 0, 7).removeO()
    terms = coefficients(X * U.diff(z), 7)
    assert all(
        sp.expand(x - y) == 0
        for x, y in zip(
            terms[4:], [5 * e * (d * e + 2 * f), -2 * (e**3 - 3 * f**2), -7 * f * (d * f + e**2)]
        )
    )
    sub = {d: k, e: 3, f: 3}
    U = U.subs(sub)
    Q = sum(x.subs(sub) * z**j for j, x in enumerate(terms[:5]))
    R = 2025 * (k + 2) ** 2 * z * z + 216 * (k**3 + 3 * k * k + 8 * k + 21) * z + 252 * k * (k + 3)
    assert sp.expand(Q**2 - U * U.diff(z) ** 2 - z**6 * R) == 0
    B = k**4 - k**3 - 24 * k**2 - 36 * k + 36
    assert sp.discriminant(R, z).factor() == 11664 * (2 * k + 7) ** 2 * B
    q = -4 * (k**3 + 3 * k * k + 8 * k + 21) / (75 * (k + 2) ** 2)
    s = {k: -sp.Rational(7, 2), z: sp.Rational(14, 45)}
    assert q.subs(s) == s[z] and Q.subs(s) == U.diff(z).subs(s) == 0
    assert U.subs(s) == sp.Rational(832, 6075)
    h = U.diff(z).subs(z, q)
    for x in [q, h]:
        for r in sp.together(x).as_numer_denom():
            assert sp.gcd(B, r) == 1
    r = sp.cancel((Q.subs(z, q) / h - 1 - k * q) / (3 * q**2))
    num, den = r.as_numer_denom()
    alpha = sp.rem(num * sp.invert(den, B, k), B, k)
    M = sp.Matrix([[sp.rem(alpha * k**j, B, k).coeff(k, i) for j in range(4)] for i in range(4)])
    T = sp.symbols("T")
    char = M.charpoly(T).as_expr()
    assert sp.expand(3 * char - 3 * T**4 - 30 * T**3 + 150 * T**2 - 100 * T + 375) == 0
    assert sp.gcd(char, char.diff(T)) == 1

    # Page 245, on the graph with X(0)=w.
    A = a * z * z + b * z**3
    x = w * sp.series(sp.sqrt(1 - A / w**2), z, 0, 6).removeO()
    expected = [
        0,
        2 * a * w,
        3 * b * w,
        -(a**2) / w,
        -5 * a * b / (2 * w),
        -(a**3 + 6 * b * b * w * w) / (4 * w**3),
        -7 * a * a * b / (8 * w**3),
    ]
    assert all(sp.cancel(u - v) == 0 for u, v in zip(coefficients(x * A.diff(z), 7), expected))


def simple_product(n, xx, roots):
    # F=X^3/3-xx^2 X+P(Y) on the rescaled disk.
    f = [fmpq_poly(1)]
    for y in roots:
        f = [x - y * z for x, z in zip([0, *f], [*f, 0])]

    def primitive(y):
        return sum(a * y ** (j + 1) / (j + 1) for j, a in enumerate(f))

    points = list(product((-xx, xx), roots))
    heights = [primitive(y) - 2 * x**3 / 3 for x, y in points]
    return data(n, points, heights)


def data(n, points, h):
    s = WEIGHTS[n][1]
    if n == 7:
        exp = [(0, 0), (0, 1), (1, 0), (0, 2), (1, 1), (0, 3), (0, 4)]
    else:
        exp = sorted(product(range(2), range(n // 2)), key=lambda z: z[0] * s[2] + z[1] * s[1])
    rows = [[t**q * x**i * y**j for x, y in points] for q, (i, j) in zip(s, exp)]
    table, bits = minors(rows)

    def delta(S):
        assert len(S) <= n // 2 + 1
        return table[S]

    small = complete_table(range(n), delta)
    assert small == table

    def depth(i, j):
        return WEIGHTS[n][0] + valuation(h[i] - h[j])

    model = Separation(n, depth, small.__getitem__, full_check=True)

    def four(S):
        assert len(S) <= 4
        return table[S]

    direct = Separation(n, depth, four)
    assert direct.curvilinear == model.curvilinear and direct.parts == model.parts
    assert model.scale == 1
    return model, rows, bits


def coefficient_oracle(model, rows, calls):
    def ratio(J, i, j):
        k = len(J) + 1
        assert model.nonzero((*J, i)) and model.nonzero((*J, j))
        calls.append(k + 1)

        def cofactor(i):
            P = sp.Matrix(
                [[r[c][model.weights[h]] for c in (*sorted(J), i)] for h, r in enumerate(rows[:k])]
            )
            return P.det()

        return cofactor(j) / cofactor(i)

    return ratio


def rank7():
    # First scaled polynomial X^3/3-X+(X-1)(Y^3-147t^2Y-286t^3).
    one = fmpq_poly(1)
    positions = []
    h = []
    indices = []
    for c, sgn in [(-11, 1), (-7, 1), (-2, 1), (7, 1), (13, 1), (-7, -1), (7, -1)]:
        y = c * t
        d = y**3 - 147 * t * t * y - 286 * t**3
        x = sgn * sum(
            fmpq(int(s.p), int(s.q)) * (-d) ** j
            for j in range(16)
            for s in [sp.binomial(sp.Rational(1, 2), j)]
        )
        assert valuation(x * x - one + d) >= 48 and (x - one) * (3 * y * y - 147 * t * t) == 0
        # Truncation beyond all determinant orders is immaterial.
        J = 12 * x * y * (x - one) - (3 * y * y - 147 * t * t) ** 2
        indices.append(1 if sign(J) < 0 else 0 if sgn == 1 else 2)
        positions.append((x, y))
        h.append(x**3 / 3 - x + (x - one) * d)
    model, rows, positive = data(7, positions, h)
    assert indices == [1, 0, 1, 0, 1, 1, 2]
    assert model.parts == ((0, 1, 2, 3, 4), (5, 6)) and model.defect == 0
    assert max(model.delta(S) for S in subsets(range(7))) == 39
    assert model.positions(None) == {i: (0, int(i >= 5)) for i in range(7)}
    low = frozenset((4, 6))
    high = frozenset((0, 1, 2))
    assert positive(high, 3, 5) == parity_four_to_five(3, 5, low, indices, positive)
    assert positive(low, 3, 5)

    def ratio(J):
        k = len(J) + 1

        def cofactor(i):
            S = (*sorted(J), i)
            assert model.nonzero(S)

            def det(B):
                if not B:
                    return one
                return sum(
                    (-1) ** a * r[0] * det([z[1:] for z in B[:a] + B[a + 1 :]])
                    for a, r in enumerate(B)
                )

            d = det([[r[c] for c in S] for r in rows[:k]])
            return d[model.bound(S)]

        return cofactor(5) / cofactor(3)

    assert ratio(high) == fmpq(1, 567) and ratio(low) == fmpq(7, 3)
    return ratio(low)


def check():
    one = fmpq_poly(1)
    cases = 0
    for n in (6, 8):
        roots = [fmpq_poly(i) for i in ([-2, -1, 3] if n == 6 else [-5, -1, 2, 4])]
        model, rows, _ = simple_product(n, one, roots)
        calls = []
        recovered = model.positions(coefficient_oracle(model, rows, calls))
        assert max(calls) <= 4 and len(calls) <= 2 * n - 5
        y = [(i[0] - roots[0][0]) / (roots[1][0] - roots[0][0]) for i in roots]
        assert recovered == {i: (y[i % len(y)], int(i >= len(y))) for i in range(n)}
        cases += 1
        for r in (1, 2, 4):
            model, rows, _ = simple_product(n, t**r, roots)
            assert model.defect == 0 and all(len(P) == 2 for P in model.parts)
            model, rows, _ = simple_product(n, one, [t**r * y for y in roots])
            assert model.defect == 0 and list(map(len, model.parts)) == [n // 2] * 2
            cases += 2
    model, _, _ = simple_product(6, t, [one - t, one + t, -2 * one])
    assert model.defect > 0 and sorted(map(len, model.parts)) == [2, 4]
    return cases + 1


def four():
    """A genuine perturbation with one A4 cluster. The full minor has
    order 36, so coefficients through degree 43 suffice for all minima.
    Newton corrections start at simple roots in the coordinate Y/t
    or Y. Six steps give order at least 64 before truncation.
    """
    ctx.cap = 44
    t = fmpq_series([0, 1])
    T, Y = sp.symbols("t Y")
    U = 1 + 2 * Y + 2 * Y**2 / 3
    Q = 2 + 10 * Y / 3 + Y**2 + Y**3 / 9 + 5 * T**2 * (-10 * Y**2 + 9 * T**2) / 36
    R = sp.expand(Q**2 - U * U.diff(Y) ** 2)

    def evaluate(poly):
        terms = [(fmpq(int(u.p), int(u.q)) * t**j, i) for (i, j), u in sp.Poly(poly, Y, T).terms()]
        return lambda z: sum(r * z**j for r, j in terms)

    points = []
    h = []
    for scaled, starts in ((True, (-3, -1, 1, 3)), (False, (-3, -15))):
        S = (R.subs(Y, T * Y) / T**4).expand() if scaled else R
        f = evaluate(S)
        g = evaluate(S.diff(Y))
        for start in starts:
            z = fmpq_series([start])
            assert g(z)[0] and not f(z)[0]
            for _ in range(6):
                z -= f(z) / g(z)
            y = t * z if scaled else z
            x = evaluate(Q)(y) / evaluate(U.diff(Y))(y)
            assert x.prec == ctx.cap and not (x * x - evaluate(U)(y))
            F = -2 * x**3 / 3 + evaluate(sp.integrate(Q, Y))(y)
            h.append(fmpq_poly(F.coeffs()))
            points.append((fmpq_poly(x.coeffs()), fmpq_poly(y.coeffs())))
    return points, h


def ratio_oracle(model, rows):
    def ratio(J, i, j):
        assert model.nonzero((*J, i)) and model.nonzero((*J, j))
        return leading(J, j) / leading(J, i)

    def leading(J, i):
        S = (*sorted(J), i)

        def det(B):
            if not B:
                return fmpq_poly(1)
            return sum(
                (-1) ** a * r[0] * det([z[1:] for z in B[:a] + B[a + 1 :]]) for a, r in enumerate(B)
            )

        d = det([[r[c] for c in S] for r in rows[: len(S)]])
        return d[model.bound(S)]

    return ratio


def verify(n, points, h, polynomial):
    model, rows, _ = data(n, points, h)
    oracle = ratio_oracle(model, rows)
    assert not model.defect
    graphs = critical_graphs(model, oracle)
    coefs = interpolate(model, [v[0] for v in h], oracle)
    x, y = sp.symbols("x y")
    actual = sum(sp.Rational(c) * x**i * y**j for (i, j), c in coefs.items())
    # Compute the inverse change from the graph values.
    C = [S[0] for S in model.parts]
    M = sp.Matrix([[r[0], s[0], 1] for r, s in graphs])
    M0 = sp.Matrix([[points[j][0][0], points[j][1][0], 1] for j in C])
    if M.rank() == 3:
        q = (M.T * M).inv() * M.T * M0
    else:
        # All limiting X positions in these product examples are zero.
        assert M[:, 0].is_zero_matrix and M0[:, 0].is_zero_matrix
        q = sp.eye(3)
        m = M[:, 1:]
        q[1:, 1:] = (m.T * m).inv() * m.T * M0[:, 1:]
    assert M * q == M0
    X, Y, _ = sp.Matrix([[x, y, 1]]) * q
    assert sp.expand(polynomial(X, Y) - actual) == 0
    return actual


def fit_tests():
    for n in (6, 8):
        base = [-2, -1, 3] if n == 6 else [-5, -1, 2, 4]
        y = sp.Symbol("y")
        primitive = sp.integrate(sp.prod(y - j for j in base), y)
        for level in (0, 1):
            points = list(product((-(t**level), t**level), [fmpq_poly(i) for i in base]))

            def polynomial(X, Y, level=level, primitive=primitive, y=y):
                return X**3 / 3 - int(level == 0) * X + primitive.subs(y, Y)

            h = [-2 * x**3 / 3 + fmpq_poly(fmpq(str(primitive.subs(y, y0[0])))) for x, y0 in points]
            verify(n, points, h, polynomial)
    points, h = four()

    def quartic(X, Y):
        return (
            X**3 / 3 - X * (1 + 2 * Y + 2 * Y**2 / 3) + 2 * Y + 5 * Y**2 / 3 + Y**3 / 3 + Y**4 / 36
        )

    verify(6, points, h, quartic)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    identities()
    print("Exact elimination through the quartic and both common-projection expansions.")
    print("Rank seven complementary coefficient", rank7())
    print(check(), "product configurations, including a corank-two cluster.")
    fit_tests()
    print("Five exact interpolation checks in triangular coordinates.")
