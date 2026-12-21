"""Exact checks for the cubic inverse and the nested eight-label example.

Use the rational algebra Q[Z]/p for all six internal labels simultaneously.
The Taylor lift is rational in this algebra. The final minor checks specialize
the lift at a prime where p splits, solely as a separate finite test.
"""

import csv
from argparse import ArgumentParser
from functools import cache
from itertools import combinations

import sympy as sp
from flint import fmpq, fmpq_mat, fmpq_poly, nmod_poly

Z = fmpq_poly([0, 1])
Y = 12 * (Z + 3) * (Z - 1) * (Z - 2)
P = 3 * Y**2 + Z - 3
H = 5 * Z**4 - 24 * Z**3 - 14 * Z**2 + 144 * Z - 144
ORDER = 8
PRIME = 499


def rational_mod(r, prime=PRIME):
    return int(r.p) * pow(int(r.q), -1, prime) % prime


def check_roots():
    assert P.degree() == 6 and P.gcd(P.derivative()).degree() == 0
    cuts = [-4, -3, 0, 1, fmpq(3, 2), 2, 3]
    assert all(P(x) * (-1) ** i > 0 for i, x in enumerate(cuts))
    assert (Y**3 - 3 * Z**4 + Y * Z - 3 * Y + 42 * Z**2 - 72 * Z - H) % P == 0
    assert 6 * Y * (84 - 36 * Z**2) - 1 == -P.derivative()
    W = fmpq_mat([[(H**i % P)[j] for j in range(6)] for i in range(6)])
    assert rational_mod(W.det(), 5) == 1
    # Three roots summing to zero would give two depressed cubic factors.
    assert P == 432 * (Z**3 - 7 * Z + 6) ** 2 + Z - 3


class Series:
    """Truncated series in u with polynomial coefficients reduced modulo P."""

    def __init__(self, data):
        if not isinstance(data, list):
            data = [data]
        self.v = [fmpq_poly(x) % P for x in data[:ORDER]]

    def __getitem__(self, i):
        return self.v[i] if i < len(self.v) else fmpq_poly()

    def __add__(self, b):
        if not isinstance(b, Series):
            b = Series(b)
        return Series([self[i] + b[i] for i in range(max(len(self.v), len(b.v)))])

    __radd__ = __add__

    def __neg__(self):
        return Series([-c for c in self.v])

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return b + (-self)

    def __mul__(self, b):
        if not isinstance(b, Series):
            b = Series(b)
        terms = [fmpq_poly() for _ in range(min(ORDER, len(self.v) + len(b.v) - 1))]
        for i, x in enumerate(self.v):
            if x:
                for j, y in enumerate(b.v[: len(terms) - i]):
                    terms[i + j] += x * y
        return Series(terms)

    __rmul__ = __mul__

    def __pow__(self, k):
        if k == 2:
            return self * self
        if k == 3:
            return self * self * self
        raise ValueError(k)


def start():
    # a,b,d,e,g,c,k,l, then (X,Y,Z) at P and (D,Y,W) twice at Q.
    return list(
        map(
            Series,
            [0, 1, -3, 42, -72, 0, 0, 0, -(Z**2), Y, Z, 0, 1, fmpq(71, 12), 0, -1, fmpq(73, 12)],
        )
    )


def residual(A, j):
    u = Series([0, 1])
    a, b, d, e, g, c, k, l, X, T, R = A[:11]
    inner = [
        6 * X + 6 * R**2 + u * (-6 * X**2 + k * T) + 3 * l * u**3 * X**2,
        3 * T**2 + a * R**2 + b * R + d + u * k * X,
        12 * X * R + 2 * a * T * R + b * T + 2 * e * R + g,
        3 * X**2
        + 6 * X * R**2
        + T**3
        + a * T * R**2
        + b * T * R
        + d * T
        + e * R**2
        + g * R
        + c
        + u * (-2 * X**3 + k * X * T)
        + l * u**3 * X**3
        - H,
    ]
    out = [f[j][i] for f in inner for i in range(6)]
    for pos, sign in ((11, 1), (14, -1)):
        D, T, W = A[pos : pos + 3]
        x = 1 + u**2 * D
        outer = [
            -6 * x * D + 6 * u * W**2 + k * T + 3 * l * x**2,
            3 * T**2 + a * u**2 * W**2 + b * u * W + d + k * x,
            12 * x * W + 2 * u * (a * T + e) * W + b * T + g,
            -3 * u**2 * D**2
            - 2 * (u**2) ** 2 * D**3
            + 6 * u * x * W**2
            + T**3
            + a * u**2 * T * W**2
            + b * u * T * W
            + d * T
            + e * u**2 * W**2
            + g * u * W
            + c
            + k * x * T
            + l * x**3
            + 2 * sign,
        ]
        assert all(f[j].degree() <= 0 for f in outer)
        out.extend(f[j][0] for f in outer)
    return out


def correct(A, coeff, j):
    out = []
    i = 0
    for pos, f in enumerate(A):
        m = 6 if 8 <= pos < 11 else 1
        out.append(f + Series([0] * j + [fmpq_poly(coeff[i : i + m])]))
        i += m
    assert i == len(coeff) == 32
    return out


def lift():
    A = start()
    assert not any(residual(A, 0))
    base = residual(A, 1)
    columns = []
    for i in range(32):
        v = [int(i == j) for j in range(32)]
        col = residual(correct(A, v, 1), 1)
        columns.append([x - y for x, y in zip(col, base, strict=True)])
    inverse = fmpq_mat(columns).transpose().inv()
    for j in range(1, ORDER):
        rhs = fmpq_mat(32, 1, residual(A, j))
        A = correct(A, (-inverse * rhs).entries(), j)
    assert not any(any(residual(A, j)) for j in range(ORDER))
    return A


def export(filename, A):
    names = ["a", "b", "d", "e", "g", "c", "k", "l", "X_P", "Y_P", "Z_P", "D_Q+", "Y_Q+", "W_Q+", "D_Q-", "Y_Q-", "W_Q-"]
    with open(filename, "w", encoding="utf-8", newline="") as file:
        rows = csv.writer(file)
        rows.writerow(["function", "u_degree"] + [f"Z^{i}" for i in range(6)])
        for name, f in zip(names, A, strict=True):
            for j in range(ORDER):
                rows.writerow([name, j, *[str(f[j][i]) for i in range(6)]])


def modular_tables(A):
    mod = lambda s: nmod_poly(s, PRIME)
    t = mod([0, 1])
    precision = 6 * ORDER
    p = mod([rational_mod(z) for z in P])
    labels = tuple(range(8))
    subsets = [cols for size in range(9) for cols in combinations(labels, size)]
    roots = sorted(int(x) for x, j in p.roots() if j == 1)
    assert len(roots) == 6
    assert all(sum(B) % PRIME for B in combinations(roots, 3))

    def coordinates(eps):
        def entry(i, r):
            return sum(
                (eps**j * rational_mod(A[i][j](r)) % PRIME) * t ** (6 * j) for j in range(ORDER)
            )

        cols = []
        for r in roots:
            cols.append((eps * t**7 * entry(8, r), t**5 * entry(9, r), t**4 * entry(10, r)))
        for i in (11, 14):
            cols.append(
                (t + t**13 * entry(i, 0), t**5 * entry(i + 1, 0), eps * t**10 * entry(i + 2, 0))
            )
        return list(
            zip(
                *([1 + 0 * x, x, y, z, z * z, x * y, y * z, y * z * z] for x, y, z in cols),
                strict=True,
            )
        )

    def valuation(p):
        return next((i for i, c in enumerate(p) if c), precision)

    def check(eps):
        rows = coordinates(eps)
        other = coordinates(-eps)

        def extend(row, R, S):
            return sum(
                (-1) ** j * row[c] * minor(R, S[:j] + S[j + 1 :]) for j, c in enumerate(S)
            ).truncate(precision)

        @cache
        def minor(R, S):
            if not R:
                return mod([1])
            return extend(rows[R[0]], R[1:], S)

        delta = {
            S: min(valuation(minor(R, S)) for R in combinations(labels, len(S))) for S in subsets
        }
        # Direct small-set costs and duality from the two Hessian orders.
        costs = {
            (0, 0): 0,
            (0, 1): 0,
            (0, 2): 5,
            (1, 0): 0,
            (1, 1): 1,
            (1, 2): 6,
            (2, 0): 4,
            (2, 1): 5,
            (2, 2): 10,
            (3, 0): 9,
            (3, 1): 10,
            (4, 0): 16,
        }
        for S, value in delta.items():
            i, j = sum(q < 6 for q in S), sum(q >= 6 for q in S)
            expected = costs[i, j] if len(S) <= 4 else costs[6 - i, 2 - j] - 46 + 13 * i + 7 * j
            assert value == expected < precision
        # For every four-set, adjoining a coordinate from the other sign
        # preserves the maximal determinantal ideal, in both directions.
        for S in combinations(labels, 4):
            for R in combinations(labels, 3):
                for row in other[1:4]:
                    assert valuation(extend(row, R, S)) >= delta[S]
        # Any ordered triple and fourth internal label, and either exterior one.
        count = 0
        for I in combinations(range(6), 3):
            for r in sorted(set(range(6)) - set(I)):
                for q in (6, 7):
                    sets = [I, I + (r,), I + (q,), I + (r, q)]
                    assert [delta[tuple(sorted(J))] for J in sets] == [9, 16, 10, 18]
                    R = (0, 3, 2, 1)
                    Mi, Mq = minor(R, sets[1]), minor(R, sets[2])
                    assert valuation(Mi) == 16 and valuation(Mq) == 10
                    z = roots[r]
                    assert (
                        int(Mq[10]) * sp.prod(z - roots[i] for i in I)
                        - eps * int(Mi[16]) * sum(roots[i] for i in I)
                    ) % PRIME == 0
                    count += 1
        assert count == 120

        return delta

    plus, minus = check(1), check(-1)
    assert plus == minus
    print(
        "Both signs, 256 colengths each, 70 four-label projections and 120 five-label comparisons mod",
        PRIME,
    )


def charts():
    x, y, z, A, B, a, b, h, L, q, r, s, k, l = sp.symbols("x y z A B a b h L q r s k l")
    # Page 299. For a null direction the first missing coefficient is fifth
    # or sixth, with the third-order graph of z relevant only in the former.
    g = y * z + x * x * z + x * (a * y * y + b * y * z + L * z * z) + q * y**3
    assert g.subs({y: -(x**2), z: 2 * a * x**3}).expand().coeff(x, 5) == a
    assert g.subs({a: 0, y: -(x**2), z: 0}) == -q * x**6

    # Page 303. The two transverse derivatives at the quadratic graph
    # start at order three. Consequently the value error starts at six.
    G = A * (x**2 / 2 - x**3 / 3) + B * (y**2 / 2 - y**3 / 3) + L * x * y * (1 - x - y)
    F = G + q * x * y * z + (a * x + b * y) * z**2
    graph = {x: r * z**2, y: s * z**2, a: -A * r - L * s, b: -L * r - B * s}
    for v in [x, y]:
        assert F.diff(v).subs(graph).expand().coeff(z, 2) == 0
    R = F.subs(graph).expand()
    assert sp.expand(R.coeff(z, 4) + (A * r * r + 2 * L * r * s + B * s * s) / 2) == 0
    assert R.coeff(z, 5) == q * r * s
    assert sp.hessian(F, (x, y, z)).subs({x: 1, y: 0, z: 0}) == sp.Matrix(
        [[-A, -L, 0], [-L, B - 2 * L, q], [0, q, 2 * a]]
    )

    # Page 305. Recover the first two nontrivial coefficients of the
    # transverse critical graphs recursively by the quadratic Hessian.
    def residual(F, x, y, z):
        f = [F.diff(x), F.diff(z)]
        D = sp.hessian(F, (x, z)).subs({x: 0, y: 0, z: 0})
        pos = sp.Matrix([0, 0])
        for m in range(1, 4):
            C = sp.Matrix([v.subs({x: pos[0], z: pos[1]}).expand().coeff(y, m) for v in f])
            pos -= D.inv() * C * y**m
        return F.subs({x: pos[0], z: pos[1]}).expand()

    F = (
        h * (3 * x * x - 2 * x**3)
        + (1 - x) * A * z * z
        + x * B * y * y
        - 2 * A * k * y * y * z
        - 2 * B * l * y * z * z
    )
    P0 = residual(F, x, y, z)
    Q0 = residual(F.subs(x, 1 - x), x, z, y)
    assert sp.cancel(P0.coeff(y, 4) + B**2 / (12 * h) + A * k**2) == 0
    assert sp.cancel(Q0.coeff(z, 4) - A**2 / (12 * h) + B * l**2) == 0
    assert sp.cancel(P0.coeff(y, 5) + 2 * B * l * k**2) == 0
    assert (
        sp.cancel(P0.coeff(y, 6).subs({l: 0, A: -(B**2) / (12 * h * k * k)}) + B**3 / (216 * h**2))
        == 0
    )

    # Pages 306 and 316. Check the value and the sign transfer factor.
    V = 3 * h * x**2 + (q - 2 * h) * x**3
    graph_x = 2 * h / (2 * h - q)
    assert sp.cancel(V.diff(x).subs(x, graph_x)) == 0
    assert sp.cancel(V.diff(x, 2).subs(x, graph_x) + 6 * h) == 0
    assert sp.cancel(V.subs(x, graph_x) - h * graph_x**2) == 0
    assert sp.cancel(sp.diff(h * graph_x**2, q) - graph_x**3) == 0
    print("Local cubic calculations and the exterior value derivative checked symbolically.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--csv", help="export the rational lift in the indicated root basis")
    args = parser.parse_args()
    charts()
    check_roots()
    A = lift()
    print("Rational lift of 32 equations through degree", ORDER - 1, "in u.")
    modular_tables(A)
    if args.csv:
        export(args.csv, A)
