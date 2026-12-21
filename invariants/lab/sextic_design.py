"""Minimal positive designs for complete jets through degree six.

Check the univariate polynomial inequalities in the proof for every k >= 2.
Certify the cancellations and determinants on each support. For the requested
finite dimensions, use numerical proposals only to choose rational nodes.
Solve the full original moment equations over Q, including every odd moment.
"""

from argparse import ArgumentParser
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, prod

import sympy as sp
from flint import fmpq, fmpz, fmpz_mat
from mpmath import mp
from sympy.polys.fields import field


def symmetric_limit():
    """Use z = sqrt(k+2)-2. All constants below lie in Q(z)."""
    K, z = field("z", sp.QQ)
    k = (z + 2) ** 2 - 2
    n = prod(k + i for i in range(1, 7)) / 720
    r, t, s = k * k / 6, k / 6, n / (4 * k)
    R = s * (z + 2)
    i, j = k - 1, k - 2
    u = i * j / 2
    A = (2 * (r + s + R) + 4 * i * (r + t + s) + 8 * u * r) / n
    B = (2 * (r * r + s * s + R * R) + 4 * i * (r * r + t * t + s * s) + 8 * u * r * r) / n
    D = (4 * r * r + 8 * t * s + 8 * j * r * r) / n
    G = A * D / 40 + A**3 / 720
    T = D / 12 + A**2 / 24
    U = A * (B + 6 * D) / 120 + A**3 / 240
    H = G / r**3
    Q = (U - r * T) / (t * s * (t + s - 2 * r))
    P = (T - j * G / r - 2 * t * s * Q) / (r * r)
    assert r**3 * P + t * s * (t + s) * Q + j * G == U
    C = [A / 3, B / 12 + A * A / 8, A * B / 8 + A**3 / 48]
    L = [v - i * (r**a * P + (t**a + s**a) * Q) - u * r**a * H for a, v in enumerate(C, 1)]

    def axis(x, y, w):
        return (L[2] - (y + w) * L[1] + y * w * L[0]) / (x * (x - y) * (x - w))

    a, b, c = axis(r, s, R), axis(s, r, R), axis(R, r, s)
    assert all(r**p * a + s**p * b + R**p * c == y for p, y in enumerate(L, 1))
    o = K(5) / 6 - k * (a + b + c) - k * i * (P + 2 * Q) / 2 - k * u * H / 3
    masses = [
        1 + 6 * n * o,
        1 + 3 * n * a,
        1 + 3 * n * b,
        1 + 3 * n * c,
        1 + 3 * n * P / 2,
        1 + 3 * n * Q / 2,
        1 + 3 * n * H / 4,
    ]
    for val in [s - 2 * r, s - t, R - s, *masses]:
        for poly in (val.numer, val.denom):
            assert len(poly) == poly.degree() + 1 and min(poly.values()) > 0
    assert [(v.numer.degree(), v.denom.degree()) for v in masses] == [
        (101, 89),
        (99, 91),
        (91, 89),
        (87, 87),
        (58, 54),
        (52, 52),
        (42, 42),
    ]
    print("All coefficients strictly positive in the seven mass ratios.", flush=True)


def rot(p):
    a, b, c, *d = p
    return [(a, b, c, *d), (b, c, a, *d), (c, a, b, *d)]


TRIPLE = [row for p in ((-1, 1, 2), (-1, 2, 2), (1, 2, 2), (-2, 1, -1)) for row in rot(p)]
FOUR = [
    row for p in ((-1, 1, 2, -1), (-2, 1, -1, 2), (-1, 1, 1, -1), (-1, 2, 2, 1)) for row in rot(p)
] + [(1, 1, 1, 1), (1, 1, 1, -2), (-2, -2, -2, 1)]
FIVE = [(5, 1, 1, 1, 1)] + [tuple(1 - 2 * (i == j) for j in range(5)) for i in range(5)]
EXTRA = [(1, 1), (2, 1), (1, -3)]


def matrix(q):
    """Nine derivatives for the two odd exponents, in sign coordinates."""
    e = [(i, d - i) for d in range(3) for i in range(d + 1)]

    def row(i, j, b):
        return [
            x**i * y**j * z
            for x, y, w in q
            for z in ((1, w * (2 * i + 1), w * (2 * j + 1)) if b else (0, 2 * i + 1, 2 * j + 1))
        ]

    return [row(i, j, 0) for i, j in e[:3]] + [row(i, j, 1) for i, j in e]


def local_blocks():
    assert sp.Matrix(matrix([(1, 2, 3), (3, 4, 2), (1, 3, 1)])).det() == 262656
    assert sum(x * y for x, y in EXTRA) == 0
    assert sp.Matrix([[1, x * x, y * y] for x, y in EXTRA]).det() == 24
    assert sum(map(prod, FIVE)) == 0
    assert sp.Matrix([[1, *p] for p in FIVE]).det() == -96
    quad = [t for d in range(3) for t in combinations_with_replacement(range(4), d)]
    assert sp.Matrix([[prod(p[i] for i in t) for t in quad] for p in FOUR]).det() == 1920116016
    # Cubics vanishing at the corners after elimination and row scaling.
    lead = sp.Matrix(
        [
            [a * b for a in (1, x * x - y * y, y * y - z * z) for b in (1, x, y, z)]
            for x, y, z in TRIPLE
        ]
    )
    assert lead.det() == -2902376448
    for n, pts, expected in [(3, TRIPLE, 15168), (4, FOUR, 144)]:
        terms = [()] + [(i,) for i in range(n)]
        if n == 3:
            terms += [(i, i) for i in range(n)]

        def moment(p, t):
            return prod(p) * prod(p[i] for i in t)

        assert all(sum(moment(p, t) for p in pts) == 0 for t in terms)
        jac = sp.Matrix(
            [
                [(1 + t.count(j)) * moment(p, t) // p[j] for p in pts for j in range(n)]
                for t in terms
            ]
        )
        assert jac[:, : len(terms)].det() == expected
    print("All local determinants and cancellations verified.", flush=True)


def data(k, z):
    """Break the exchange symmetry on every pair, keeping the four signs."""
    n = comb(k + 6, 6)
    r = mp.mpf(k) ** 2 / 6
    t = mp.mpf(k) / 6
    s = mp.mpf(n) / (4 * k)
    R = s * mp.sqrt(k + 2)
    q = [(r, r), (t, s), (s, t * z)]
    powers = {}
    for a in (1, 2):
        powers[a] = [
            (
                2 * (r**a + s**a + R**a)
                + 4 * sum((k - i - 1) * x**a + i * y**a for x, y in q)
                + 8 * comb(k - 1, 2) * r**a
            )
            / n
            for i in range(k)
        ]
    A, B = powers[1], powers[2]
    D = (4 * sum(x * y for x, y in q) + 8 * (k - 2) * r * r) / n
    M = mp.matrix([[x * y, x * x * y, x * y * y] for x, y in q]).T
    C = {}
    for i, j in combinations(range(k), 2):
        a, b = A[i], A[j]
        H = sum(
            (a + b + c) * D / 120 + a * b * c / 720
            for index, c in enumerate(A)
            if index not in (i, j)
        )
        rhs = [
            D / 12 + a * b / 24 - H / r,
            (b * B[i] + 6 * a * D) / 120 + a * a * b / 240 - H,
            (a * B[j] + 6 * b * D) / 120 + a * b * b / 240 - H,
        ]
        C[i, j] = mp.lu_solve(M, rhs)
    return r, s, R, q, C


def adjust(rows, support, extra):
    n = len(support)
    m = 7 if n == 3 else 5

    def move(delta):
        return [
            tuple(x + (delta[n * i + j] if n * i + j < m else 0) for j, x in enumerate(pt))
            for i, pt in enumerate(rows)
        ]

    def system(*delta):
        pts = move(delta) + extra
        return [sum(prod(p) for p in pts)] + [
            sum(prod(p) * p[i] ** a for p in pts)
            for a in range(1, 3 if n == 3 else 2)
            for i in range(n)
        ]

    return move(mp.findroot(system, (0,) * m))


def propose(k, eps, z):
    """Propose a nearby configuration without solving for all the masses."""
    r, s, R, q, C = data(k, z)
    eta = eps**2
    points = {}

    def tuples(s):
        return combinations(range(k), s)

    def sub(group, scale=1):
        return [
            tuple(p[g.index(i)] / scale for i in group)
            for g, pts in points.items()
            if set(group) < set(g)
            for p in pts
        ]

    for g in tuples(6):
        points[g] = [(eta**4,) * 6]
    for g in tuples(5):
        f = [(5 - (k - 5) * eta**5, 1, 1, 1, 1), *FIVE[1:]]
        points[g] = [tuple(eta**3 * x for x in pt) for pt in f]
    for g in tuples(4):
        f = adjust(FOUR, g, sub(g, eta**2))
        points[g] = [tuple(eta**2 * x for x in pt) for pt in f]
    for g in tuples(3):
        f = adjust(TRIPLE, g, sub(g, eta))
        points[g] = list(product((mp.sqrt(r), -mp.sqrt(r)), repeat=3)) + [
            tuple(eta * x for x in pt) for pt in f
        ]

    def pair(g):
        q0 = [(a, b, c) for (a, b), c in zip(q, C[g])]
        M = mp.matrix(matrix(q0))
        extra = [(eps * x, eps * y) for x, y in EXTRA]
        fixed = sub(g) + extra
        residual = [-sum(x**i * y**j for x, y in fixed) / 4 for i, j in ((1, 1), (1, 3), (3, 1))]
        # Correct the missing odd moments to first order. Only the raw
        # equations are then solved numerically to higher orders.
        shift = mp.lu_solve(M, residual + [0] * 6)

        def move(d):
            pts = []
            for i, (a, b) in enumerate(q):
                p = shift[3 * i + 1] / mp.sqrt(a * b) + d[i]
                h = shift[3 * i + 2] / mp.sqrt(a * b)
                for sign_x, sign_y in product((1, -1), repeat=2):
                    pts.append(
                        (
                            mp.sqrt(a) * (sign_x + sign_y * p) + (d[3] if i == 0 else 0),
                            mp.sqrt(b) * (sign_y + sign_x * h) + (d[4] if i == 0 else 0),
                        )
                    )
            return pts

        def system(*d):
            allp = move(d) + fixed
            return [
                sum(x**i * y**j for x, y in allp)
                for i, j in ((1, 1), (1, 3), (3, 1), (1, 2), (2, 1))
            ]

        return move(mp.findroot(system, (0,) * 5)) + extra

    def axis(g):
        fixed = sub(g)

        def move(u, v):
            return [(sg * mp.sqrt(a) + d,) for a, d in ((r, u), (s, v), (R, 0)) for sg in (1, -1)]

        def system(*d):
            allp = move(*d) + fixed
            return [sum(x**i for (x,) in allp) for i in (1, 3)]

        return move(*mp.findroot(system, (0, 0)))

    for g in tuples(2):
        points[g] = pair(g)
    for g in tuples(1):
        points[g] = axis(g)
    points[()] = [()]
    return points


def rational_design(k, digits=70, step=2):
    if k < 2 or digits < 1 or step < 1:
        raise ValueError("Require k >= 2 and positive precision and step exponents.")
    with mp.workdps(digits + 30):
        points = propose(k, mp.mpf(10) ** (-step), mp.mpf("1.02"))
        points = {
            g: [tuple(int(mp.nint(v * 10**digits)) for v in pt) for pt in pts]
            for g, pts in points.items()
        }
    # All rows are homogeneous, so use the common denominator as a change
    # of coordinate scale. Keep the integer matrix sparse.
    assert all(all(p) for pts in points.values() for p in pts)
    nodes = [
        tuple(fmpz(p[g.index(i)]) if i in g else 0 for i in range(k))
        for g, pts in points.items()
        for p in pts
    ]
    n = comb(k + 6, 6)
    assert len(nodes) == n
    # Compute the coefficients of B(-x) by its logarithmic Euler
    # derivative. There are no assumed empirical cancellations.
    rows = {}
    L = {}
    target = {}
    labels = {g: [] for g in points}

    def multi(a):
        return factorial(sum(a)) // prod(factorial(i) for i in a)

    for r in range(7):
        for t in combinations_with_replacement(range(k), r):
            a = tuple(t.count(i) for i in range(k))
            labels[tuple(sorted(set(t)))].append(a)
            M = {i: prod(nodes[i][j] for j in t) for i in range(n) if all(nodes[i][j] for j in t)}
            rows[a] = M
            L[a] = fmpq(sum(M.values()) * multi(a), n)
            if not r:
                target[a] = fmpq(1)
                continue
            target[a] = (
                sum(
                    L[b] * target[tuple(x - y for x, y in zip(a, b))]
                    for b in product(*(range(i + 1) for i in a))
                    if any(b)
                )
                / r
            )
    assert len(rows) == len(nodes)
    b = {a: v / multi(a) for a, v in target.items()}
    # Descending supports make this block triangular. The local common
    # denominator avoids repeated gcd operations on very large integers.
    w = []
    for g, pts in points.items():
        I = labels[g]
        size = len(pts)
        assert len(I) == size == comb(6, len(g))
        A = fmpz_mat([[rows[a][i] for i in range(len(w), len(w) + size)] for a in I])
        J = [i for i in rows[I[0]] if i < len(w)]
        den = fmpz(1)
        for v in [b[a] for a in I] + [w[i] for i in J]:
            den = den.lcm(v.q)
        z = {i: w[i].p * (den // w[i].q) for i in J}
        rhs = fmpz_mat([[b[a].p * (den // b[a].q) - sum(rows[a][i] * z[i] for i in J)] for a in I])
        c = [v / den for v in A.solve(rhs).entries()]
        w += c
    # Check every moment again using the complete rows, before rounding
    # the single minimum mass displayed in the transcript.
    den = fmpz(1)
    for v in w:
        den = den.lcm(v.q)
    z = [v.p * (den // v.q) for v in w]
    assert all(
        b[a].q * sum(z[i] * v for i, v in row.items()) == b[a].p * den for a, row in rows.items()
    )
    wmin = min(w)
    assert wmin > 0 and sum(z) == den
    print(f"k={k}, {n} rational nodes, minimum mass {float(wmin):.8g}", flush=True)
    return [tuple(fmpq(x, 10**digits) for x in v) for v in nodes], w


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("dimensions", nargs="*", type=int)
    args = parser.parse_args()
    symmetric_limit()
    local_blocks()
    for dimension in args.dimensions or range(2, 7):
        rational_design(dimension)
