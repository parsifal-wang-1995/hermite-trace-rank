"""Projection matrices for reciprocal scores in rank three.

Rational arithmetic throughout. The degree checks, local Smith exponents
and coefficient identities use a polynomial ring in z. The last variable
r runs along a line in the projection pencil. See the manuscript
"A determinant for reciprocal scores" for the exact hypotheses.
"""

from __future__ import annotations

from collections import Counter
from itertools import combinations
from math import comb, lcm, prod

from five_points import CONFIGS, EXPECTED, HIGH, LOW
from sympy import QQ, Matrix, Poly
from sympy.polys.matrices import DomainMatrix

Z = QQ.poly_ring("z")
z = Z.gens[0]
R = Z.poly_ring("r")
r = R.gens[0]


def polynomial(p):
    return Poly.from_dict(dict(p), *Z.symbols, domain=QQ)


def at(p, point):
    return p.evaluate(0, point)


def determinant(rows, domain):
    n = len(rows)
    assert all(len(row) == n for row in rows)
    return DomainMatrix(rows, (n, n), domain).det()


def gale(forms):
    """Choose a basis adapted to all lines through the pencil center."""
    u = Matrix(forms)
    n = u.rows
    center = [i for i, (_, _, d) in enumerate(forms) if not d]
    order = center + sorted(set(range(n)) - set(center))
    pivots = next(p for p in combinations(order, 3) if u[list(p), :].det())
    inv = u[list(pivots), :].T.inv()
    columns = []
    for j in order:
        if j in pivots:
            continue
        vec = -inv * u[j, :].T
        m = lcm(*(int(x.q) for x in vec))
        v = [0] * n
        v[j] = m
        for i, x in zip(pivots, vec):
            v[i] = int(m * x)
        assert u.T * Matrix(v) == Matrix.zeros(3, 1)
        absorb = j in center
        if absorb:
            assert all(not x or not forms[i][2] for i, x in enumerate(v))
        columns.append((v, absorb))
    return columns


def boundaries(forms):
    """All multiple points, with slopes in the chosen affine chart."""
    seen = {}
    for i, j in combinations(range(len(forms)), 2):
        a, b, c = Matrix(forms[i]).cross(Matrix(forms[j]))
        assert a or b or c
        block = tuple(
            k for k, (x, y, w) in enumerate(forms) if a * x + b * y + c * w == 0
        )
        if len(block) >= 3:
            assert a or not b, "rotate the chart to keep the multiple point finite"
            seen[block] = QQ.convert(b / a) if a else None
    return seen


def project(forms, high, low, d, b):
    """A Bezout matrix over Q[z] with M columns, one per column degree."""
    n, a = len(forms), d - b
    assert n >= 3 and d >= a > 0 and len(high) == len(low) == n
    h = [R.ring.ground_new(x + y * z) + w * r for x, y, w in forms]
    t = [[v * R.one for v in high]]
    degrees = [0]
    for v, absorb in gale(forms):
        t.append([c * g**d for c, g in zip(v, h)])
        degrees.append(0 if absorb else d)
    t.append([v * g**a for v, g in zip(low, h)])
    degrees.append(a)
    size = sum(degrees)
    assert size == (n - max(2, sum(not w for _, _, w in forms)) - 1) * d + a
    # The signed minors form a single left syzygy.
    f = [(-1) ** i * determinant([v[:i] + v[i + 1 :] for v in t], R) for i in range(n)]
    assert all(g.degree() <= size for g in f)
    cols = []
    for v, c in zip(t, degrees):
        assert all(g.degree() <= c for g in v)
        prev = R.zero
        for i in range(c, -1, -1):
            dot = sum((g * x.get((i,), Z.zero) for g, x in zip(f, v)), R.zero)
            prev = r * prev - dot
            if i:
                assert prev.degree() < size
                cols.append([prev.get((k,), Z.zero) for k in range(size)])
        assert not prev
    return DomainMatrix(cols, (size, size), Z).transpose(), f


def valuation(p, point):
    if not p:
        return float("inf")
    k = 0
    while not at(p, point):
        k += 1
        p = p.exquo(z - point)
    return k


def smith_local(matrix, point):
    """Minimum valuation pivots with exact fraction-free elimination."""
    a = matrix.to_list()
    previous = Z.one
    orders = []
    while a:
        n = len(a)
        order, i, j = min(
            (valuation(a[i][j], point), i, j) for i in range(n) for j in range(n)
        )
        assert order < float("inf")
        a[0], a[i] = a[i], a[0]
        for row in a:
            row[0], row[j] = row[j], row[0]
        pivot = a[0][0]
        orders.append(order - valuation(previous, point))
        a = [
            [(pivot * row[j] - row[0] * a[0][j]).exquo(previous) for j in range(1, n)]
            for row in a[1:]
        ]
        previous = pivot
    assert orders == sorted(orders)
    return tuple(i for i in reversed(orders) if i)


def local_prediction(k, d):
    m = (k - 2) * d
    result = tuple(j + 1 + j // (k - 2) for j in reversed(range(m)))
    assert sum(result) == comb(k - 1, 2) * d**2
    return result


def plane_count(forms, d, b):
    n, a = len(forms), d - b
    raw = comb(n - 2, 2) * d**2 + (n - 3) * d * a + a**2
    return raw - sum(comb(len(f) - 1, 2) * d**2 for f in boundaries(forms))


def residual(forms, matrix, d, b, smith=True):
    p = matrix.det()
    assert p
    defects = Counter()
    for f, t in boundaries(forms).items():
        if t is None:
            continue
        defects[t] += comb(len(f) - 1, 2) * d**2
        if smith:
            assert smith_local(matrix, t) == local_prediction(len(f), d)
    for t, k in defects.items():
        assert valuation(p, t) == k
        p = p.exquo((z - t) ** k)
    assert p.degree() == plane_count(forms, d, b)
    assert p.gcd(p.diff(0)) == Z.one
    return p.monic()


def recover(forms, high, low, d, b, matrix, p):
    """Check a rational inverse for every root, including all original scores.

    Return g_i = Q h_i and N/D = Q^(d-b) times the radial power.
    The tests require a separating projection of the open directions.
    """
    adj, raw = matrix.adj_det()
    assert not raw % p and matrix.shape[0] >= 2
    row = next(v for v in adj.to_list() if v[0].gcd(p) == Z.one)
    den, num = row[:2]
    assert all(not (row[i] * den - row[i - 1] * num) % p for i in range(1, len(row)))
    g = [((a + c * z) * den + w * num) % p for a, c, w in forms]
    assert all(h.gcd(p) == Z.one for h in g)
    upper, lower = [], []
    for j in range(3):
        t = u = Z.zero
        for i, h in enumerate(g):
            q = forms[i][j] * prod(other**d for k, other in enumerate(g) if k != i)
            t += high[i] * q
            u += low[i] * h ** (d - b) * q
        upper.append(t % p)
        lower.append(u % p)
    j = next(i for i, v in enumerate(upper) if v.gcd(p) == Z.one)
    numerator, denominator = lower[j], upper[j]
    assert numerator.gcd(p) == Z.one
    assert all(not (u * numerator - v * denominator) % p for u, v in zip(upper, lower))
    return g, numerator, denominator, den


def verify_open(forms, high, low, d, b, matrix, f, p):
    """Check liftability for every root of a squarefree residual polynomial.

    A unit test in a good prime suffices because the univariate polynomial
    has full degree on reduction. We also test the point at infinity in
    every line of the pencil, and the omitted line of the pencil itself.
    """
    from functools import reduce

    from sympy import GF

    size = matrix.shape[0]
    leading = [g.get((size,), Z.zero) for g in f]
    assert reduce(lambda x, y: x.gcd(y), leading).degree() == 0
    special, _ = project([(y, x, v) for x, y, v in forms], high, low, d, b)
    omitted = [[QQ.convert(at(w, QQ.zero)) for w in row] for row in special.to_list()]
    assert determinant(omitted, QQ)
    prime = 65537
    field = GF(prime)
    dom = field.poly_ring("z")
    x = dom.gens[0]

    def red(g):
        assert all(c.denominator == 1 for c in g.values())
        return dom.ring.from_dict({k: field.convert(int(c)) for k, c in g.items()})

    m = DomainMatrix(
        [[red(w) for w in row] for row in matrix.to_list()], matrix.shape, dom
    )
    q = red(p.clear_denoms()[1]).monic()
    assert q.degree() == p.degree() and q.gcd(q.diff(0)) == dom.one
    adj, raw = m.adj_det()
    assert not raw % q and size >= 2
    row = next(a for a in adj.to_list() if a[0].gcd(q) == dom.one)
    den, num = row[0] % q, row[1] % q
    g = [((v + w * x) * den + c * num) % q for v, w, c in forms]
    assert all(h.gcd(q) == dom.one for h in g)
    upper = []
    lower = []
    for j in range(3):
        t = u = dom.zero
        for i, h in enumerate(g):
            k = dom.one * forms[i][j]
            for l, H in enumerate(g):
                if i != l:
                    k = k * H**d % q
            t += high[i] * k
            u += low[i] * h ** (d - b) * k
        upper.append(t % q)
        lower.append(u % q)
    assert reduce(lambda x, y: x.gcd(y), upper, q) == dom.one
    assert reduce(lambda x, y: x.gcd(y), lower, q) == dom.one
    assert all(
        not (upper[i] * lower[j] - upper[j] * lower[i]) % q
        for i, j in combinations(range(3), 2)
    )


def check_case(forms, high, low, d, b, expected, reference=None):
    mat, f = project(forms, high, low, d, b)
    p = residual(forms, mat, d, b)
    verify_open(forms, high, low, d, b, mat, f, p)
    poly = polynomial(p)
    if reference is not None:
        assert poly.monic() == reference.to_field().monic()
    obs = mat.shape[0], p.degree(), len(poly.intervals())
    assert obs == expected, (obs, expected)
    print(
        "forms",
        len(forms),
        "powers",
        (b, d),
        "blocks",
        [(len(a), str(t)) for a, t in boundaries(forms).items()],
        "matrix, complex and real directions",
        obs,
    )
    return p


def marked():
    from critical_certificates import projection_matrix

    for name, points in CONFIGS.items():
        forms = [(1, x, y) for x, y in points]
        for b in range(3):
            n, real, _ = EXPECTED[name][b]
            line = name == "triple"
            matrix, _ = projection_matrix(points, b, line)
            reference = Poly(
                DomainMatrix.from_Matrix(matrix).det().as_expr(), *Z.symbols
            )
            check_case(
                forms,
                HIGH[b],
                LOW[b],
                b + 1,
                b,
                ((2 - int(line)) * (b + 1) + 1, n, real),
                reference,
            )


def more(extended):
    transform = Matrix([[1, 0, 1], [0, 1, 2], [2, 1, 3]])
    four = [(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (2, 5)]
    two = [(0, 0), (1, 0), (2, 0), (0, 1), (0, 2), (3, 4)]
    five = [(k, 0) for k in range(5)] + [(0, 1), (2, 5)]
    high = [5, 11, 7, 19, 13, 23, 31]
    low = [7, 2, 13, 5, 3, 17, 11]
    cases = [
        (four, 2, 1, True, (7, 19, 1)),
        (two, 2, 0, True, (8, 32, 4)),
        (four, 3, 1, False, (5, 49, 15)),
    ]
    if extended:
        cases.extend(
            [
                (four, 3, 1, True, (11, 49, 15)),
                (two, 3, 2, True, (10, 46, 8)),
                (CONFIGS["triple"], 4, 1, True, (11, 65, 1)),
                (five, 3, 2, True, (13, 49, 9)),
            ]
        )
    for pts, d, b, move, expect in cases:
        rows = [(1, x, y) for x, y in pts]
        if move:
            rows = [tuple(map(int, v)) for v in (Matrix(rows) * transform).tolist()]
        n = len(pts)
        check_case(rows, high[:n], low[:n], d, b, expect)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true")
    args = parser.parse_args()
    marked()
    more(args.extended)
