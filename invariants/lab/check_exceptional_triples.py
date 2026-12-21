"""Exact four-label lower bounds for the exceptional indices, pp. 267-271.

Check the exterior positions in all ranks and lift both sign choices at E6
over Q(sqrt(2),sqrt(3)). Optionally export the actual series coefficients.
The third power of t is the inner scale. The translated scaled E6 polynomial
is X^3/3 + A X Y^2 + Y^4/4 + h Y^3 + c3 Y^2 + c1 X + c2 Y + c0.
The CSV includes these six coefficients and the positions before removal
of the Y^3 term. The original variables are scaled by t^4 and t^3 and
the original potential is multiplied by t^12.
"""

import csv
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations

import sympy as sp
from flint import fmpq, fmpq_mat, fmpq_poly

N = 48
ZERO = fmpq_poly(0)


class Series:
    """Coefficients in the ordered basis 1,sqrt(2),sqrt(3),sqrt(6), modulo t^N."""

    def __init__(self, a=0, b=0, c=0, d=0):
        self.parts = tuple(fmpq_poly(x).truncate(N) for x in [a, b, c, d])

    def conjugate(self):
        a, b, c, d = self.parts
        return Series(a, b, -c, -d)

    def coefficient(self, j):
        return tuple(x[j] for x in self.parts)

    def order(self):
        return min((j for p in self.parts for j, x in enumerate(p) if x), default=N)

    def __add__(self, q):
        if not isinstance(q, Series):
            q = Series(q)
        return Series(*(x + y for x, y in zip(self.parts, q.parts)))

    __radd__ = __add__

    def __neg__(self):
        return Series(*(-x for x in self.parts))

    def __sub__(self, q):
        return self + (-q)

    def __rsub__(self, q):
        return (-self) + q

    def __mul__(self, q):
        if not isinstance(q, Series):
            return Series(*(z * q for z in self.parts))
        a, b, c, d = self.parts
        e, f, g, h = q.parts
        return Series(
            a * e + 2 * b * f + 3 * c * g + 6 * d * h,
            a * f + b * e + 3 * (c * h + d * g),
            a * g + c * e + 2 * (b * h + d * f),
            a * h + d * e + b * g + c * f,
        )

    __rmul__ = __mul__

    def __truediv__(self, q):
        return Series(*(z / q for z in self.parts))

    def __pow__(self, n):
        r = Series(1)
        for _ in range(n):
            r = r * self
        return r


t = Series([0, 1])
tau = t**3
root2 = Series(0, 1)
root3 = Series(0, 0, 1)
axis = (Series(1), root2, root3, root2 * root3)


def equations(W):
    A, h, c0, c1, c2, c3 = W[:6]
    result = []
    for i in range(6):
        x, y = W[6 + 2 * i : 8 + 2 * i]
        if i < 4:
            r, u, v, w = c0, c1, c2, c3
            target = [fmpq(-2, 3), fmpq(2, 3), 0, tau][i]
            m = tau
        else:
            r, u, v, w = c0 * tau**3, c1 * tau**2, c2 * tau**2, c3 * tau
            target = fmpq(-4, 3) + (i - 3) * tau
            m = Series(1)
        z = x**3 / 3 + A * x * y * y + m * y**4 / 4 + h * y**3 + r + u * x + v * y + w * y * y
        result.extend(
            [
                z - target,
                x * x + A * y * y + u,
                2 * A * x * y + m * y**3 + 3 * h * y * y + v + 2 * w * y,
            ]
        )
    return result


def unpack(v, j):
    return [x for z in v for x in z.coefficient(j)]


def lift(eps):
    q = root3 * eps
    W = [Series(-1), Series(), Series(), Series(-1), Series(), q]
    W.extend(
        [
            Series(1),
            Series(),
            Series(-1),
            Series(),
            q,
            root2,
            q,
            -root2,
            Series(2),
            Series(-2),
            Series(2),
            Series(2),
        ]
    )
    G = equations(W)
    assert min(z.order() for z in G) >= 3
    # The equations have no first-order t terms before this variation,
    # so the degree-one part is the Jacobian applied to a rational basis.
    cols = []
    for j in range(18):
        for a in axis:
            trial = W[:]
            trial[j] += a * t
            cols.append(unpack(equations(trial), 1))
    M = fmpq_mat(cols).transpose().inv()
    for j in range(3, N, 3):
        G = equations(W)
        assert min(z.order() for z in G) >= j
        r = (M * fmpq_mat(72, 1, unpack(G, j))).entries()
        for i in range(18):
            W[i] -= Series(*r[4 * i : 4 * i + 4]) * t**j
    assert all(z.order() == N for z in equations(W))
    return W


def scaled(W):
    A, h, c0, c1, c2, c3 = W[:6]
    params = [A, h, c0 * tau**3, c1 * tau**2, c2 * tau**2, c3 * tau]
    X = [W[6 + 2 * j] * (tau if j < 4 else 1) for j in range(6)]
    Y = [W[7 + 2 * j] * (tau if j < 4 else 1) for j in range(6)]
    return params, X, Y


def rows(W):
    _, X, Y = scaled(W)
    return [
        [t ** (4 * i + 3 * j) * x**i * y**j for x, y in zip(X, Y)]
        for i in range(2)
        for j in range(3)
    ]


def check_lattices(P, M):
    assert all((p.conjugate() - m).order() == N for p, m in zip(P, M))
    joint = rows(P) + rows(M)

    @lru_cache(None)
    def minor(I, S):
        if not I:
            return Series(1)
        return sum(
            (-1) ** j * joint[i][S[0]] * minor(I[:j] + I[j + 1 :], S[1:]) for j, i in enumerate(I)
        )

    def delta(S, indices):
        return min(minor(I, S).order() for I in combinations(indices, len(S)))

    for j in range(1, 7):
        for S in combinations(range(6), j):
            d = delta(S, range(6))
            assert d < N and d == delta(S, range(6, 12))
            if j <= 3:
                assert delta(S, range(12)) == d
    assert d == 42
    assert delta((0, 1, 2, 3), range(12)) < delta((0, 1, 2, 3), range(6))
    for base, eps in [(0, 1), (6, -1)]:
        I = (base, base + 1, base + 3)
        den = minor(I, (1, 3, 0))
        num = minor(I, (1, 3, 2))
        assert den.order() == num.order() == 13
        assert (num - den * (1 + eps * root3)).order() > 13
    return minor.cache_info().currsize


def exteriors():
    y = sp.Symbol("y")
    for n, b, d, e in [(6, 0, 1, 0), (7, 1, sp.Rational(1, 4), 0), (8, sp.Rational(1, 100), 3, 1)]:
        S = sp.Poly(y**2 * (d + e * y) ** 2 + (-1 + b * y) * (2 - 3 * b * y) ** 2, y)
        assert S.degree() == n - 4 and S.count_roots(-sp.oo, sp.oo) == n - 4
        assert sp.gcd(S, S.diff()).degree() == 0
        assert sp.gcd(S, sp.Poly(y * (2 - 3 * b * y) * (d + e * y), y)).degree() == 0
        # The squared slopes must avoid zero and the two roots of t^2-4t+1.
        v = 1 - b * y
        assert sp.gcd(S, sp.Poly(v * (v**2 - 4 * v + 1), y)).degree() == 0
        if n == 7:
            assert (16 * S.as_expr() - (9 * y - 8) * (16 * y * y - 23 * y + 8)).expand() == 0
        if n == 8:
            endpoints = (-4, -3, -2, sp.Rational(-3, 2), -1, 0, 1)
            for i in (0, 2, 3, 5):
                assert S.eval(endpoints[i]) * S.eval(endpoints[i + 1]) < 0
            F = sp.Poly(10**6 * S.as_expr(), y, modulus=3)
            assert F.as_expr() == y**4 + y - 1 and F.is_irreducible


def export(file, P, M):
    names = (
        ["A", "h", "c0", "c1", "c2", "c3"]
        + [f"X{i + 1}" for i in range(6)]
        + [f"Y{i + 1}" for i in range(6)]
    )
    with open(file, "w", encoding="utf-8", newline="") as stream:
        out = csv.writer(stream)
        out.writerow(["sign q", "variable", "t exponent", "1", "sqrt(2)", "sqrt(3)", "sqrt(6)"])
        for eps, solution in [(1, P), (-1, M)]:
            params, x, y = scaled(solution)
            for name, v in zip(names, params + x + y):
                for i in range(N):
                    out.writerow([eps, name, i, *map(str, v.coefficient(i))])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--csv", help="export both E6 series modulo t^48")
    args = parser.parse_args()
    exteriors()
    print("All exterior tests in the three ranks verified.", flush=True)
    P, M = lift(1), lift(-1)
    print("Both E6 systems lift through order", N - 1, flush=True)
    print(
        check_lattices(P, M),
        "minors. All ordinary colengths agree, and every integral triple agrees.",
    )
    if args.csv:
        export(args.csv, P, M)
