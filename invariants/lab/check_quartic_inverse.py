"""Checks of the quartic inverse on pp. 280-296.

Verify graph coefficients, the two-center elimination and the exterior
polynomial of the four-label lower bound using exact rational arithmetic.
"""

from itertools import combinations

import sympy as s

x, y = s.symbols("x y")
Q = s.Rational


def graph():
    A, C, D, E, H = s.symbols("A C D E H")
    F = A * (x**4 / 4 - x**3 / 3) + C * x * (x - 1) * y * y + (D + E * x) * y**3 + H * y**4
    Y = F.subs(x, 1 - C * y * y / A).expand()
    assert s.cancel(Y.coeff(y, 3) - D - E) == 0
    assert s.cancel(Y.coeff(y, 4) - H + C**2 / (2 * A)) == 0
    assert s.cancel(Y.coeff(y, 5) + C * E / A) == 0
    Y = F.subs({C: 0, E: -D}).subs(x, 1 + D * y**3 / A).expand()
    assert s.cancel(Y.coeff(y, 6) + D**2 / (2 * A)) == 0
    w, z = s.symbols("w z")
    # The possible D6 sign on p. 292.
    W = F.subs({C: -A * w**2, D: -2 * A * w**3 / 3, E: 2 * A * w**3 / 3}).subs(x, z + w * y)
    part = W.expand().coeff(z, 0).coeff(y, 4)
    W = W.subs(H, s.solve(part, H)[0]).expand()
    assert W.subs(z, 0) == 0
    assert W.coeff(z, 2).coeff(y, 1) == -A * w
    assert s.cancel(W.coeff(z, 1).coeff(y, 3) + A * w**3 / 3) == 0


def compare():
    w, t, u, a, B, b, k, f, g, h, c = s.symbols("w t u a B b k f g h c")
    r = -k * t * t + b * t + a - 1
    F = (w + r) ** 2 + f * w + g * t + h
    crit = [F.diff(t), w * F.diff(w) - 4 * F]
    params = {g: -2 * a * b, h: a / 2 - a * a - 3 * f / 4}
    assert all(v.subs(params).subs({w: 1, t: 0}).expand() == 0 for v in crit)
    change = {w: a / u + 1 - a - B + B * u**2, t: 2 * B / b * (1 - u), k: b * b / (4 * B)}
    assert s.cancel(crit[0].subs(params).subs(change)) == 0
    P = s.Poly(s.cancel(u**2 * crit[1].subs(params).subs(change)), u)
    assert P.nth(1) == s.expand(a * (2 - 2 * a - 2 * B - 3 * f))
    assert P.nth(3) == -14 * a * B and P.nth(4) == -3 * f * B
    expected = {
        3: {B: -Q(1, 27), a: Q(7, 27), f: 0},
        4: {B: -Q(16, 75), a: Q(28, 75), f: -Q(98, 225)},
    }
    for m in (3, 4):
        equation = s.Poly(P.as_expr() + 2 * a**2 * (1 - u) ** m, u)
        sols = s.solve([equation.nth(j) for j in (1, 3, 4)], [a, B, f], dict=True)
        good = [sol for sol in sols if sol.get(B) != 0 and sol.get(a) != 0]
        assert good == [expected[m]]
        assert equation.as_expr().subs(expected[m]).expand() == 0

    # Zero coefficient of y^2 in the first graph.
    p, q = s.symbols("p q")
    J = w * w + (b + c * t) * w + (-2 - 3 * b) / 4 - c * t - c * p * t * t / 2 - c * q * t**3 / 3
    W = 1 + p * t + q * t**2
    assert J.diff(t).subs(w, W).expand() == 0
    P = s.Poly((w * J.diff(w) - 4 * J).subs(w, W), t)
    solutions = s.solve([P.nth(j) for j in (1, 2, 3)], [b, p, q], dict=True)
    assert [sol for sol in solutions if sol.get(q) != 0] == [
        {b: -Q(32, 15), p: -5 * c / 12, q: -25 * c**2 / 864}
    ]
    assert P.nth(4) == -2 * q * q


def lower():
    F = x**3 / 3 - x * y * y
    G = x**4 / 4 - x**3 * y / 10 - 3 * x**2 * y**2 / 2 + 3 * x * y**3 / 10 + 4 * y**4
    assert s.Poly(G.subs(x, 1), y).count_roots(-s.oo, s.oo) == 0
    assert s.discriminant(G.subs(x, 1), y) == Q(189976957, 4000000)
    z = s.Symbol("z")
    R = 160 * z**5 + 3 * z**4 - 130 * z**3 - 4 * z**2 + 10 * z + 1
    expr = F.diff(x) * G.diff(y) - F.diff(y) * G.diff(x)
    assert (10 * expr.subs({x: 1, y: z}) + R).expand() == 0
    assert s.Poly(R, z, modulus=3).is_irreducible
    endpoints = [-1, -Q(1, 2), -Q(1, 4), -Q(1, 5), 0, Q(1, 2), 1]
    assert all(R.subs(z, endpoints[i]) * R.subs(z, endpoints[i + 1]) < 0 for i in [0, 2, 3, 4, 5])
    g = G.diff(y).subs({x: 1, y: z})
    assert s.gcd(R, g) == 1
    assert s.gcd(R, z * (z**4 - 4 * z**2 + 1)) == 1
    # An independent check of all ten area conditions over the field of
    # roots. Enclose each root within 10^-8 and use outward rational bounds.
    intervals = [a for a, _ in s.intervals(R, eps=Q(1, 10**8))]

    def add(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def sub(a, b):
        return (a[0] - b[1], a[1] - b[0])

    def mul(a, b):
        v = [u * w for u in a for w in b]
        return min(v), max(v)

    def evaluate(f, v):
        ans = (0, 0)
        for c in s.Poly(f, z).all_coeffs():
            ans = add(mul(ans, v), (c, c))
        return ans

    pts = []
    for v in intervals:
        den = evaluate(g, v)
        assert den[0] * den[1] > 0
        X = mul(add(v, v), (1 / den[1], 1 / den[0]))
        pts.append((X, mul(v, X)))
    for (A, B), (C, D), (E, H) in combinations(pts, 3):
        r = sub(mul(sub(A, C), sub(H, D)), mul(sub(B, D), sub(E, C)))
        assert r[0] * r[1] > 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    graph()
    compare()
    lower()
    print("Both graph charts, the two-center equations and all ten exterior areas verified.")
